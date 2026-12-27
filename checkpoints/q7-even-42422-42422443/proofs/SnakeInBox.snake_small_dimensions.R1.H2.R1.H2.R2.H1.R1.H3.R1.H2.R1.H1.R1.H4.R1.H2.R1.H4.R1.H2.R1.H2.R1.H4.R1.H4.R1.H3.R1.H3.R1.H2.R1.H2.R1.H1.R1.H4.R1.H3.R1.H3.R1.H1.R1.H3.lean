import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s31163 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 8117540274411494113342) (lf 90117)) (node (lf 10847144904496058220550) (lf 1144037459110920236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920481182758518798) (lf 972867687720615972) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958119) (lf 720658409120333846) (lf 1958119) (lf 1958119))) (node (node (lf 10403045515) (lf 119855693643820) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 8855419042361449857082) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 17181925564) (lf 135804653068439) (lf 135804653068439)) (node (lf 1040503) (lf 1153040262198132762) (lf 1040503) (lf 1040503))) (node (node (lf 118207768879251) (lf 1008919575289135182) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 9372081016405773746266) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 855787292689154060) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 6789194542823244169252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990879889287708812) (lf 1135032459483644004) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217821732469624815622) (lf 124809469132820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 1153042460416114702) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457325) (lf 972874282441506864) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 990900775847329862) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 8486340042399976734772) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434513) (lf 1044959919260631078) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 846777895082197014) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892722831) (lf 138546786959365) (lf 13892722831) (lf 13892722831)) (node (lf 3959840803) (lf 8265105228598277226574) (lf 3959840803) (lf 3959840803)) (node (lf 14564384921) (lf 124809469542470) (lf 14564384921) (lf 14564384921)) (node (lf 17248985305) (lf 7305703374689027883040) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805780631) (lf 1008923973335646294) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 9372081021903331885156) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345441441) (lf 5534689832924518449166) (lf 141302345441441) (lf 141302345441441)) (node (lf 3514795) (lf 8117423166527531106340) (lf 3514795) (lf 3514795))) (node (node (lf 12819062935) (lf 1144046255673950320) (lf 12819062935) (lf 12819062935)) (node (lf 5436416071) (lf 1022438071759241238) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 6789122476433113088020) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 140750106329144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3252619) (lf 140753058463824) (lf 1368199)) (node (lf 3959775243) (lf 9298140896832749518900) (lf 3959775243) (lf 3959775243)) (node (lf 981902380672499858) (lf 140754334122032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 1153030366324899862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 1035926879268028468) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741415444) (lf 9298239990318203011150) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224362949183415074970) (lf 138003609223256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 122058408460320) (lf 1040507) (lf 1040507))) (node (node (lf 1269907) (lf 1080983766262743130) (lf 1269907) (lf 1269907)) (node (lf 8523341883) (lf 124803965648908) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 1153009475066789902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 855775194034716710) (lf 3260687) (lf 3260687))) (node (node (lf 6509830169) (lf 927843783054671916) (lf 6509830169) (lf 6509830169)) (node (lf 5302214723) (lf 140752723329050) (lf 5302214723) (lf 5302214723)) (node (lf 1859787) (lf 792714903646765076) (lf 1859787) (lf 1859787)) (node (lf 3211591) (lf 8560280143281303289912) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 3506559) (lf 1384581) (lf 1384581)) (node (lf 11879637135) (lf 8043708259921224646714) (lf 11879637135) (lf 11879637135)) (node (lf 65426780905495) (lf 124807724630084) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056518695862450) (lf 7231916395095520575514) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1035930177802911802) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9372026971011221946454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195735) (lf 5903624713299868942348) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 972865486348484640) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684845205) (lf 1135030259721961477) (lf 12684845205) (lf 12684845205)) (node (lf 97322144410151951708749891) (lf 1022435872199081998) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608413863) (lf 140750105985038) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277083) (lf 7231979457584931782704) (lf 3277083) (lf 3277083))) (node (node (lf 12013887651) (lf 1008923970718318636) (lf 12013887651) (lf 12013887651)) (node (lf 14832722061) (lf 1130522264463933472) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 882786896194338836) (lf 16980484325) (lf 16980484325)) (node (lf 3359063) (lf 990910677894529112) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 8560280146579838173246) (lf 548899)) (node (lf 1035920284480454790) (lf 1144039658134208556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606491847) (lf 140754334023716) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 999889287296352278) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 123154362794028) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 8855446063959214129210) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571222) (lf 140754334236734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 1153049058291286042) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 466969) (lf 9371972933313251541088) (lf 466969) (lf 466969)) (node (lf 53332555800657) (lf 7231979437793722482700) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304359002353) (lf 8560081973902582349860) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 990895282853150860) (lf 1080990361923141639) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 127008023060679) (lf 140754333892628) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 5682272796012252938260) (lf 16175145189) (lf 16175145189)) (node (lf 3375413) (lf 140749300170800) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3375473) (lf 999920076843614278) (lf 565253)) (node (lf 11879653541) (lf 8043708256622689763380) (lf 11879653541) (lf 11879653541)) (node (lf 12396716465226540187664) (lf 103365904982064) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153054011731804336) (lf 855787293360242710) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1695887) (lf 139646432804869) (lf 1695887) (lf 1695887)) (node (lf 12148170899) (lf 8265123242996786741326) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 140754334302278) (lf 1794139) (lf 1794139)) (node (lf 17248887001) (lf 999895885037305888) (lf 17248887001) (lf 17248887001))) (node (node (lf 12416393365) (lf 1135024762163740677) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 9372081028500401651824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909216) (lf 8117234003248553295886) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 1044925280483409956) (lf 3211529) (lf 3211529))) (node (node (lf 14966841499) (lf 1144052852743716988) (lf 14966841499) (lf 14966841499)) (node (lf 5973286981) (lf 140754333909014) (lf 5973286981) (lf 5973286981)) (node (lf 1007659) (lf 720657309608706068) (lf 1007659) (lf 1007659)) (node (lf 3408193) (lf 1153025970560024632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 335877) (lf 3375485) (lf 140752388292696) (lf 335877)) (node (lf 12550758563) (lf 8855446060660679245876) (lf 12550758563) (lf 12550758563)) (node (lf 7852499033) (lf 1022421581366280248) (lf 7852499033) (lf 7852499033)) (node (lf 2007251) (lf 999920073622388758) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995749) (lf 8855419057754612645974) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725987057755) (lf 140754334449752) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 855771895499833376) (lf 2089211) (lf 2089211))) (node (node (lf 12550627475) (lf 1135026961187028999) (lf 12550627475) (lf 12550627475)) (node (lf 2089151) (lf 140752723214348) (lf 2089151) (lf 2089151)) (node (lf 107598678058756990325784612) (lf 999890386271125518) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227925) (lf 122056931409958) (lf 3227925) (lf 3227925))) (node (node (lf 1319057) (lf 1026922976333217836) (lf 1319057) (lf 1319057)) (node (lf 6107521035) (lf 1130494776672829472) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 7231952420594004721684) (lf 1663147) (lf 1663147)) (node (lf 3440975) (lf 104466221760574) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646737) (lf 131950321729543) (lf 1646737) (lf 1646737)) (node (lf 12819194023) (lf 9298086856935755857978) (lf 12819194023) (lf 12819194023)) (node (lf 12618104419007622332438) (lf 15235252304) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 1153018271965249562) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 3825623063) (lf 8855446081551400173658) (lf 3825623063) (lf 3825623063)) (node (lf 123710025162959) (lf 999881590043754508) (lf 123710025162959) (lf 123710025162959)) (node (lf 9335178535360133824700) (lf 140748226428960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832607387) (lf 1144037459110920197) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1153025967741452302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244321) (lf 8560145030894435418160) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 1135024762163740716) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906611341) (lf 1044959918857977888) (lf 15906611341) (lf 15906611341)) (node (lf 7584211047) (lf 1044916484390387732) (lf 7584211047) (lf 7584211047)) (node (lf 3490135) (lf 140752253845596) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 891820483728162884) (lf 1204359)) (node (lf 3825541159) (lf 1135039055815114796) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 138001327112230) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312605488510795824) (lf 999890386807996438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155211) (lf 125353386082348) (lf 1155211) (lf 1155211)) (node (lf 16174686353) (lf 9298185936127558189114) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1130522266879852612) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 6494001599448057430048) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1135020364721520718) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 9298240000213807661152) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401323098192) (lf 1153025967607234572) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249050865) (lf 7305739405685070168100) (lf 17249050865) (lf 17249050865))) (node (node (lf 14966595739) (lf 1135033558995271782) (lf 14966595739) (lf 14966595739)) (node (lf 127008023109831) (lf 1022408384944848918) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145129) (lf 8117243013746342936596) (lf 16175145129) (lf 16175145129)) (node (lf 3506485) (lf 999920075367219248) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1613957) (lf 3482023) (lf 990910671452045392) (lf 1613957)) (node (lf 15637815465) (lf 9298086853637220974644) (lf 15637815465) (lf 15637815465)) (node (lf 712787) (lf 96763667677232) (lf 712787) (lf 712787)) (node (lf 958547) (lf 855766397941694486) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 927840488210939956) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 8412724217184495861838) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 15235530832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153056760913527000) (lf 828750297735561248) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14564139161) (lf 1144031962022789206) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1022398488668962828) (lf 139100906021045) (lf 139100906021045)) (node (lf 811075) (lf 999881590177972238) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217))) (node (node (lf 14966841487) (lf 927840484519739436) (lf 14966841487) (lf 14966841487)) (node (lf 7047159881) (lf 103364428587034) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 1153009475469443092) (lf 1941731) (lf 1941731)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3473789) (lf 140753059430504) (lf 598057)) (node (lf 11068532859376786292772) (lf 9371972909123995729972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6241689621) (lf 1022438074040942648) (lf 6241689621) (lf 6241689621)) (node (lf 2023635) (lf 6493974574551758274586) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 927843786880041018) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 8855446079352376918102) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305051) (lf 127558584352872) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347548) (lf 7305793446681575456800) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111123) (lf 1144034161180262490) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 1130491476929937422) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 999895883829346318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 8117396151526836600880) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 963883575726948396) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 124807187529760) (lf 1663115) (lf 1663115)) (node (lf 8389533805) (lf 103364025778196) (lf 8389533805) (lf 8389533805)) (node (lf 3211601) (lf 107764756643908) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7379454317793767374980) (lf 102263507337260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040386703) (lf 8412679170193105797178) (lf 16040386703) (lf 16040386703)) (node (lf 122610110881991) (lf 124809335242844) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 8117423161029972967450) (lf 2072821) (lf 2072821))) (node (node (lf 10182836929063844724740) (lf 1144016568860000314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825524759) (lf 8855464095949909688410) (lf 3825524759) (lf 3825524759)) (node (lf 15101321423) (lf 720652911562194956) (lf 15101321423) (lf 15101321423)) (node (lf 1720444884832141374) (lf 999920074293477408) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12684894349) (lf 1035953265466703877) (lf 12684894349) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 1022405086275698708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 8560181040999756775438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227941) (lf 8117450194722365145136) (lf 3227941) (lf 3227941))) (node (node (lf 125906229436579) (lf 1035947767908483116) (lf 125906229436579) (lf 125906229436579)) (node (lf 129757137682572) (lf 1022408385884373028) (lf 129757137682572) (lf 129757137682572)) (node (lf 7449927759) (lf 8560280123490093989908) (lf 7449927759) (lf 7449927759)) (node (lf 3359067) (lf 999906882167013438) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1044942872669454404) (lf 1597579)) (node (lf 7046766629) (lf 7896044232040197341236) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092016033906830) (lf 137999850012710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419363505) (lf 792716003158392854) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593089371192508422) (lf 126452897726508) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 9371981919621785370682) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 140754334285892) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001657) (lf 6789194540624220913696) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825475609) (lf 1144027563506122759) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 9298194966416557129828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 1153040261258608652) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162371) (lf 103365099520036) (lf 3162371) (lf 3162371))) (node (node (lf 12819112079) (lf 1135039055815114757) (lf 12819112079) (lf 12819112079)) (node (lf 8486466157489772093574) (lf 138001326981142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 6493947549655459119124) (lf 1007725) (lf 1007725)) (node (lf 3359035) (lf 1153049059767681072) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3424627) (lf 122060555386960) (lf 319495)) (node (lf 3020251171) (lf 9371909858729212428340) (lf 3020251171) (lf 3020251171)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 999906879482658838) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1026919680013271092) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 9298185947122674466894) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610245066907) (lf 17181728848) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153056760108089528) (lf 855787294031331360) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1270046982567772170) (lf 1026940570734198874) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564735) (lf 1022418279878557708) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 846764700405596174) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 8117396146029278461990) (lf 3326221) (lf 3326221))) (node (node (lf 999903581619568782) (lf 1026919677798285356) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14564270277) (lf 1022435873004388378) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 7969732111551181389844) (lf 1958115) (lf 1958115)) (node (lf 3227973) (lf 122058139369528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384583) (lf 3383707) (lf 1384583) (lf 1384583)) (node (lf 11879669927) (lf 9298239976024551850036) (lf 11879669927) (lf 11879669927)) (node (lf 12544308436063285182484) (lf 140754334187576) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056371) (lf 8117288053041151606810) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1008908577555300357) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9371972927815693402198) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980386013) (lf 140753059471464) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 891800692518862880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805797005) (lf 1035951066443415559) (lf 10805797005) (lf 10805797005)) (node (lf 1441185969377509408) (lf 124807187382286) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 1153022669206519822) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 855787295105073200) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1080977167783411756) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1022425977802244128) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 8117423157731438084116) (lf 8389500973) (lf 8389500973)) (node (lf 3375445) (lf 120958896275536) (lf 3375445) (lf 3375445)))) (node (node (node (lf 5033271307) (lf 113258757996588) (lf 5033271307) (lf 5033271307)) (node (lf 1071953479747289230) (lf 9371909862027747311674) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 135804250415255) (lf 127558584074344) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 990876586591518746) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 963883579015348302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579666500304918) (lf 9298194960918998990938) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 140202699612367) (lf 7969786150348663422988) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358887647) (lf 140752387833888) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832279693) (lf 1080989263955099748) (lf 14832279693) (lf 14832279693)) (node (lf 1630279) (lf 124807187431444) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 140747018469390) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309863) (lf 8117459201921619902512) (lf 3309863) (lf 3309863))) (node (node (lf 8412526037914533249156) (lf 1026943867054456876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 138001327095844) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 6789122477532624715798) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 972881979022901310) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 8560262132181328658494) (lf 90119)) (node (lf 11342766243) (lf 1035953265466703916) (lf 11342766243) (lf 11342766243)) (node (lf 12322920480632667160590) (lf 1022438072698765348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 999887088273063958) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 119855827861548) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 9298140900131284402234) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 122058542178366) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 999920073890824218) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 1026933973664432206) (lf 14429659287) (lf 14429659287)) (node (lf 466997) (lf 8486529217773582450784) (lf 466997) (lf 466997)) (node (lf 17114587343) (lf 103363488907276) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099197104318) (lf 846773497975144484) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282853200020) (lf 1144039658604183652) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 118210990497987) (lf 138003608666132) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257893) (lf 1044957168870948878) (lf 15638257893) (lf 15638257893)) (node (lf 3506477) (lf 990888681219424304) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106501) (lf 3441003) (lf 122059078893638) (lf 106501)) (node (lf 11879653543) (lf 8855274923874838855732) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192777) (lf 140752723427366) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014896) (lf 828744800177422358) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13892722831) (lf 138547391594540) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 8855401038958056620110) (lf 3959840787) (lf 3959840787)) (node (lf 15101272265) (lf 138003609075782) (lf 15101272265) (lf 15101272265)) (node (lf 17248985273) (lf 792721500716531744) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 1026938371845161046) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 9298240003512342544486) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564942040) (lf 5903624714399380570126) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 1153025969217847332) (lf 3547567) (lf 3547567))) (node (node (lf 14966546583) (lf 1144046255204073479) (lf 14966546583) (lf 14966546583)) (node (lf 5973286983) (lf 124809469149206) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 846764700808249364) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 855785089639366712) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3449251) (lf 999920078051573848) (lf 1630343)) (node (lf 1400995) (lf 9371927873127721943092) (lf 1400995) (lf 1400995)) (node (lf 5973368901) (lf 103366441852984) (lf 5973368901) (lf 5973368901)) (node (lf 2023669) (lf 990874387568263190) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 1080962875541815348) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 9372026966613175435342) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956382669815962) (lf 1044959922616074328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 1044938478381236256) (lf 1007707) (lf 1007707))) (node (node (lf 1269899) (lf 1080983766396960858) (lf 1269899) (lf 1269899)) (node (lf 1564859) (lf 1022435872064864268) (lf 1564859) (lf 1564859)) (node (lf 107598678076773038304280644) (lf 8117306060842591354894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 1153025969352065062) (lf 3326223) (lf 3326223))) (node (node (lf 6509830161) (lf 963872580610506796) (lf 6509830161) (lf 6509830161)) (node (lf 6107553867) (lf 140754333941786) (lf 6107553867) (lf 6107553867)) (node (lf 1859755) (lf 8117360107336654782484) (lf 1859755) (lf 1859755)) (node (lf 3227975) (lf 1153042463234687032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 3539327) (lf 1646725) (lf 1646725)) (node (lf 12819243151) (lf 8265069188806141919290) (lf 12819243151) (lf 12819243151)) (node (lf 12618104419557713788998) (lf 108864268427334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007157) (lf 792718202181648410) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1080966172666970119) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9372081014206750490710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195727) (lf 6051198665889813790732) (lf 123710025195727) (lf 123710025195727)) (node (lf 9445872513900345131196) (lf 990879885126402080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832328853) (lf 1135030260326170720) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 1130522263255973902) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 855761999895183374) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293467) (lf 855780691592855600) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 1026938369496236076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906611397) (lf 1022438072430329888) (lf 15906611397) (lf 15906611397)) (node (lf 1941733) (lf 8117450179329202356244) (lf 1941733) (lf 1941733)) (node (lf 3408215) (lf 122060287737944) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 1153042463637340222) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1080990361923141676) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 1022413883576811558) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 846767999477399574) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652990688889487364) (lf 125351036813317) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703057) (lf 9298167921729048674362) (lf 7583703057) (lf 7583703057)) (node (lf 9076770979996205891734) (lf 124807723745348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 6125057710773940551712) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 1080977167783411719) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 8855473106447699329120) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800609) (lf 855760900383555596) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249067249) (lf 1153018272636338212) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805797015) (lf 1080990363466727526) (lf 10805797015) (lf 10805797015)) (node (lf 118211393151171) (lf 1022405086409916438) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 5903633724897170210836) (lf 15638241481) (lf 15638241481)) (node (lf 3391797) (lf 8117540266714912718896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1153042464174211142) (lf 1155205)) (node (lf 12416524453) (lf 8265069185507607035956) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298454544) (lf 124807187660848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011597586608) (lf 122058408378390) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1187857) (lf 139646903238700) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 8412697195586731589710) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388745191374922) (lf 124809065988176) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17248886969) (lf 8560081971703559094304) (lf 17248886969) (lf 17248886969))) (node (node (lf 14563877013) (lf 1135024762768031830) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 16845865059) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214430691488) (lf 1153002877996924942) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3227913) (lf 8117540260117842952228) (lf 3227913) (lf 3227913))) (node (node (lf 12819030159) (lf 1144052852273938439) (lf 12819030159) (lf 12819030159)) (node (lf 7047028805) (lf 1022405086678351898) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 8117288049742616723476) (lf 614443) (lf 614443)) (node (lf 3440961) (lf 882806687403638840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 204817) (lf 3391869) (lf 1044957174105440348) (lf 204817)) (node (lf 12550758539) (lf 9298167918430513791028) (lf 12550758539) (lf 12550758539)) (node (lf 6241853461) (lf 1022424879901212728) (lf 6241853461) (lf 6241853461)) (node (lf 2007219) (lf 1153042460952985622) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 1144013269854748677) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 9298140915524447191126) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389369947) (lf 138003609256028) (lf 8389369947) (lf 8389369947)) (node (lf 2056411) (lf 8117423164328507850784) (lf 2056411) (lf 2056411))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 140754333827084) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1153012773601722382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 999920074696130598) (lf 3277077) (lf 3277077))) (node (node (lf 1843361) (lf 1035930175722176556) (lf 1843361) (lf 1843361)) (node (lf 1695947) (lf 1022413883174158368) (lf 1695947) (lf 1695947)) (node (lf 9224444023323630321834) (lf 7305739396888977145876) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457359) (lf 972881985733853246) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384601) (lf 138547525812229) (lf 1384601) (lf 1384601)) (node (lf 11476983951) (lf 9371873833230728282170) (lf 11476983951) (lf 11476983951)) (node (lf 122610110882003) (lf 118759873077336) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 828746999200677914) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 1135009369000722439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228325415) (lf 9298167939321234718810) (lf 4228325415) (lf 4228325415)) (node (lf 140202833862871) (lf 1153003977374351372) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 999917875270189088) (lf 2089087) (lf 2089087))) (node (node (lf 10805747853) (lf 1144037459580928096) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 140752723230734) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 882783597659455502) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 1153025970023153712) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 1144031961552699436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129757137682628) (lf 1130531060557086752) (lf 129757137682628) (lf 129757137682628)) (node (lf 8523751535) (lf 140747421122580) (lf 8523751535) (lf 8523751535)) (node (lf 3178841) (lf 17181687996) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 8560181070686570725444) (lf 1335431)) (node (lf 7046766631) (lf 1144046255204073516) (lf 7046766631) (lf 7046766631)) (node (lf 1071970524325265550) (lf 1022424878693253158) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488242360368) (lf 6789194535126662774806) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1187981) (lf 126450682658821) (lf 1187981) (lf 1187981)) (node (lf 131953274978448) (lf 9371972912422530613306) (lf 131953274978448) (lf 131953274978448)) (node (lf 6510288983) (lf 1022438074846249028) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 6789149504627947126816) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1135020364117164039) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9372026976508780085344) (lf 1531963) (lf 1531963)) (node (lf 1585320401323098144) (lf 8117450174931155845132) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 17249050849) (lf 8117396144929766834212) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805764239) (lf 1144040757645852677) (lf 10805764239) (lf 10805764239)) (node (lf 7896134315035445444742) (lf 1022418280549646358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 999881590580625428) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522869) (lf 8560280138883256778800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3539313) (lf 122060286918736) (lf 1105927)) (node (lf 15637881001) (lf 9371873829932193398836) (lf 15637881001) (lf 15637881001)) (node (lf 745555) (lf 124806381568048) (lf 745555) (lf 745555)) (node (lf 958515) (lf 7969849206241004863510) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 927840488345157684) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579221) (lf 8855446074954330406990) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388194831515674) (lf 16846143568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913526968) (lf 8117396142730743578656) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7969822190145161576596) (lf 1144031962157006934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 1022405085738827788) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 1153003977508569102) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 1153018272770555942) (lf 3178765) (lf 3178765))) (node (node (lf 855771900466610318) (lf 963869282075574316) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13490512069) (lf 124807187480602) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 846766899831537684) (lf 2056429) (lf 2056429)) (node (lf 3457347) (lf 8117459206319666413624) (lf 3457347) (lf 3457347)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786292748) (lf 8855473082258443518004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7852302357) (lf 138003608961080) (lf 7852302357) (lf 7852302357)) (node (lf 2023603) (lf 7231844337501482516506) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 963872583899070522) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 9298167937122211463254) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 138004280361064) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 882793493264105504) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698111115) (lf 1026943869269082208) (lf 14698111115) (lf 14698111115)) (node (lf 175926021652528) (lf 1022407284896333838) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 1153018271159943182) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 999900284157624368) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 981897974504865836) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 1022421579755667488) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 972880883537870868) (lf 7584194605) (lf 7584194605)) (node (lf 3244369) (lf 990899682778251332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1006739467) (lf 102263641554988) (lf 1006739467) (lf 1006739467)) (node (lf 16040583311) (lf 8486466146488078221370) (lf 16040583311) (lf 16040583311)) (node (lf 135804653084887) (lf 14899708003) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007269) (lf 1153025968546758682) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 1144016568389681159) (lf 99516071190675) (lf 99516071190675)) (node (lf 3422871575) (lf 9298185953719744233562) (lf 3422871575) (lf 3422871575)) (node (lf 17114603743) (lf 1153009474932572172) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884832075838) (lf 8560280130087163756576) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14832377997) (lf 1035953267547095140) (lf 14832377997) (lf 14832377997)) (node (lf 15369543875) (lf 1022407285298987028) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243913) (lf 1153030365788028942) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 8560172052492199690288) (lf 3309861) (lf 3309861))) (node (node (lf 125906229469349) (lf 1080983764853276716) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970471896088716) (lf 1022418281489170468) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8523735119) (lf 1153042460818767892) (lf 8523735119) (lf 8523735119)) (node (lf 3391835) (lf 1153029269497610302) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335443) (lf 3228009) (lf 8560262135479863541828) (lf 1335443)) (node (lf 3825606697) (lf 8043618184630142189620) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434569) (lf 1022435873809694758) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856689) (lf 7969786155846221561878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1216014781417381894) (lf 131950321729580) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 3557187619) (lf 9298239979323086733370) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210438467608) (lf 124807857963078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 846773497706709024) (lf 16577798361) (lf 16577798361))) (node (node (lf 5972959257) (lf 1144027564110495822) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 9371981942711529554020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345490649) (lf 1153042460281896972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195139) (lf 140750106165284) (lf 3195139) (lf 3195139))) (node (node (lf 14966595727) (lf 1135039056419192944) (lf 14966595727) (lf 14966595727)) (node (lf 8486466157489704943750) (lf 124804636737558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 6789095454835348815892) (lf 893003) (lf 893003)) (node (lf 3391803) (lf 855787295641944120) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3473779) (lf 140752253059152) (lf 581639)) (node (lf 3959791659) (lf 8265123228703135580212) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 140749300326448) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8117459187627968741398) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1026919677798285319) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741530132) (lf 8855473096552094679118) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675210) (lf 17181925456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153055660596461752) (lf 103364831084576) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1270064574753816586) (lf 1026940570868416602) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 516155) (lf 103363489062924) (lf 516155) (lf 516155)) (node (lf 1859747) (lf 7010483402019495477262) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 999903581619536014) (lf 1035926877187244076) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 15638012101) (lf 1130522264061280282) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 6789194534027151147028) (lf 2056431) (lf 2056431)) (node (lf 3293509) (lf 1044936275599687736) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646727) (lf 3408255) (lf 1646727) (lf 1646727)) (node (lf 12819243179) (lf 9372026952319524274228) (lf 12819243179) (lf 12819243179)) (node (lf 12544308438262308438036) (lf 104466221916222) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1859795) (lf 8560009910810986151962) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 8855473100950141190230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843421) (lf 5903597691702104670220) (lf 1843421) (lf 1843421)) (node (lf 141304224719037) (lf 7969885240535582031904) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894363) (lf 1035951068658057312) (lf 12684894363) (lf 12684894363)) (node (lf 175925618933792) (lf 1022425976594284558) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273252903) (lf 103363623125006) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 103365904826416) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 1135020364117164076) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 124805307826208) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 999903580813508628) (lf 16175177957) (lf 16175177957)) (node (lf 3424597) (lf 14899707984) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812062219) (lf 117656670355500) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731369614) (lf 8265123232001670463546) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609976631447) (lf 17181409379) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 122056126103578) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 981897977390645326) (lf 1237015) (lf 1237015)) (node (lf 11437512784544570687526) (lf 9371981937213971415130) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 14967070927) (lf 1153018271025725452) (lf 14967070927) (lf 14967070927)) (node (lf 141304358756543) (lf 1153049058693939232) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832607381) (lf 1135032458745249797) (lf 14832607381) (lf 14832607381)) (node (lf 56630687948871) (lf 1022425976996937748) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 999917874062229518) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375405) (lf 999907980739133488) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682161262724) (lf 1035951066443415596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435743043599) (lf 1022425978070679588) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974511) (lf 846764700942467094) (lf 1974511) (lf 1974511)) (node (lf 3539291) (lf 990896377800818750) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 1153040264614051902) (lf 155659)) (node (lf 15503532199) (lf 1080989262411497516) (lf 15503532199) (lf 15503532199)) (node (lf 122609439695047) (lf 1044959919126413348) (lf 122609439695047) (lf 122609439695047)) (node (lf 2089199) (lf 8560009908611962896406) (lf 2089199) (lf 2089199))) (node (node (lf 13624270987) (lf 123151745122309) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 9371927876426256826426) (lf 3288702993) (lf 3288702993)) (node (lf 9076798002144061571270) (lf 1044959920871243838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974951) (lf 8560280126788628873242) (lf 974951) (lf 974951))) (node (node (lf 14429642899) (lf 1026933973798649934) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 8855464099248444571744) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 972880883000999948) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 7969786163542802956324) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282853200012) (lf 1144039658738401380) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 118211393167559) (lf 1044959918052671508) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175145191) (lf 140752387686414) (lf 16175145191) (lf 16175145191)) (node (lf 3522861) (lf 122057602498608) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3457387) (lf 1044943972181082182) (lf 172037)) (node (lf 12416524455) (lf 9297996781644673400884) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 140754334040102) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587504) (lf 8117396137233185439766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1171595) (lf 138546786959367) (lf 1171595) (lf 1171595)) (node (lf 12550840499) (lf 9298122896727891165262) (lf 12550840499) (lf 12550840499)) (node (lf 15101272217) (lf 1044959921408114758) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 7969786161343779700768) (lf 16443580633) (lf 16443580633))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 9372026979807314968678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 6789068429939049660430) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 7969876235535350530084) (lf 3383707) (lf 3383707))) (node (node (lf 12819062927) (lf 1144046255808168048) (lf 12819062927) (lf 12819062927)) (node (lf 7047028807) (lf 138003608682518) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 7010483405318030360596) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 8117423177522647384120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 3187075) (lf 8560280160873489334360) (lf 204807)) (node (lf 1532075) (lf 8412724202890844700724) (lf 1532075) (lf 1532075)) (node (lf 5570600981) (lf 124807187726392) (lf 5570600981) (lf 5570600981)) (node (lf 2056437) (lf 122055857668118) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 1080962875676033076) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 9372081009808703979598) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 1130531064315183192) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 140750106132512) (lf 1007675) (lf 1007675))) (node (node (lf 1532059) (lf 1135026961187028997) (lf 1532059) (lf 1532059)) (node (lf 17114325179) (lf 138003608600588) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 1153011674090078222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 999907980068044838) (lf 3178773) (lf 3178773))) (node (node (lf 1297089471455625232) (lf 981886979388424236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5302214667) (lf 1022407286104293408) (lf 5302214667) (lf 5302214667)) (node (lf 2056395) (lf 1153018271562596372) (lf 2056395) (lf 2056395)) (node (lf 3260743) (lf 1044957171689521208) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 1253521) (lf 1253521)) (node (lf 16040583345) (lf 8486430117691059191866) (lf 16040583345) (lf 16040583345)) (node (lf 12618104419557713788950) (lf 124807858847814) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566565) (lf 7969786158045244817434) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1080966174210916410) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 8412724223781565628506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202833862875) (lf 6493920523659648335884) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345000124) (lf 122056528756768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684845197) (lf 1135030259721961479) (lf 12684845197) (lf 12684845197)) (node (lf 13624713411) (lf 124809469083662) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 7969849201842958352398) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 7969849220534656024624) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 1035945568885194796) (lf 1351717) (lf 1351717)) (node (lf 14832672909) (lf 124809469231136) (lf 14832672909) (lf 14832672909)) (node (lf 2072813) (lf 990873288056635412) (lf 2072813) (lf 2072813)) (node (lf 3424599) (lf 140751985410136) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 140752388079678) (lf 1335429)) (node (lf 2751782949) (lf 1135033558256893996) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 103365233893414) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 7305658333195195957270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1206973497100812292) (lf 125353251864620) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914660876304) (lf 9371954898024021098554) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 138001863278660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 846766900636844064) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 1080977169327194190) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 9298194964217533874272) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 7969849200743446724620) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249067233) (lf 846777896021721124) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805797007) (lf 1135033558256893957) (lf 10805797007) (lf 10805797007)) (node (lf 127007486173379) (lf 1130491477466808342) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 6789077440436839301140) (lf 15638241449) (lf 15638241449)) (node (lf 3424565) (lf 8560262124484747264048) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3441009) (lf 1044957172629045318) (lf 1220741)) (node (lf 15637749925) (lf 8486430114392524308532) (lf 15637749925) (lf 15637749925)) (node (lf 12396716473473078722576) (lf 1022424879364341808) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974965) (lf 140750106050582) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 139646432804871) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 8855419053356566134862) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374874) (lf 138003205521488) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17248755897) (lf 1153018272367902752) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416458905) (lf 1135024762163740679) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 15235252347) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 846759202847375374) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 1153042461892509732) (lf 3260681) (lf 3260681))) (node (node (lf 14966513807) (lf 1144052852877934716) (lf 14966513807) (lf 14966513807)) (node (lf 5973352521) (lf 1022407285701640218) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 999887088138846228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473729) (lf 8117450199120411656248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335889) (lf 3416479) (lf 140752388325468) (lf 335889)) (node (lf 26941055082509) (lf 9371954894725486215220) (lf 26941055082509) (lf 26941055082509)) (node (lf 7852466245) (lf 124806918438968) (lf 7852466245) (lf 7852466245)) (node (lf 2056439) (lf 1044957169407819798) (lf 2056439) (lf 2056439))) (node (node (lf 792721505079378060) (lf 1144013270325116980) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 99517816152213) (lf 9371927891819419615318) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 1044959922884509788) (lf 8389402717) (lf 8389402717)) (node (lf 2056379) (lf 8560145022098342395936) (lf 2056379) (lf 2056379))) (node (node (lf 14698373275) (lf 1144034160575987717) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 1022398488803180558) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 792711605111881742) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 846777896827027504) (lf 3293461) (lf 3293461))) (node (node (lf 15100813465) (lf 1135009369000722476) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 1022418281220735008) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 828743700665794580) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 990896384243367998) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646745) (lf 98964972404780) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 8043744288718243676218) (lf 12819193999) (lf 12819193999)) (node (lf 119311441748167) (lf 124809066807384) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 140750106083354) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 1220629) (lf 1220629)) (node (lf 4228325399) (lf 9371954915616207143002) (lf 4228325399) (lf 4228325399)) (node (lf 15101321431) (lf 6493974566855176880140) (lf 15101321431) (lf 15101321431)) (node (lf 1720444884832141422) (lf 8560262115688654241824) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894357) (lf 1144037459110920199) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 140754333843470) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1153029266276384782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326241) (lf 882802289357127728) (lf 3326241) (lf 3326241))) (node (node (lf 88255274378863047984037892) (lf 1008926169741606956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120959836651660) (lf 140752723378208) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211023) (lf 1153040261795479572) (lf 7584211023) (lf 7584211023)) (node (lf 3227993) (lf 140753059151976) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 972885277557784644) (lf 1597575)) (node (lf 3288670245) (lf 1144052852273938476) (lf 3288670245) (lf 3288670245)) (node (lf 1071978770998050958) (lf 1022425978204897318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312604388730732592) (lf 846773497035620374) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171471) (lf 126452763508780) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8855473085556978401338) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 1044959921273897028) (lf 5973401625) (lf 5973401625)) (node (lf 17249001705) (lf 747685504442744864) (lf 17249001705) (lf 17249001705))) (node (node (lf 3825410069) (lf 1135020364855738446) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 9372081019704308629600) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401323032608) (lf 122055186579468) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 17248952545) (lf 8560118002699601379364) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819112087) (lf 1144040758115811430) (lf 12819112087) (lf 12819112087)) (node (lf 8486430125394151096454) (lf 103364160151574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 1153003977911222292) (lf 909421) (lf 909421)) (node (lf 3408183) (lf 1153042462697816112) (lf 3408183) (lf 3408183)))) (node (node (node (lf 122887) (lf 3359091) (lf 1044953867785797712) (lf 122887)) (node (lf 8560118009301034123428) (lf 8855401024664405458996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107619411) (lf 1022435874480783408) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 999903580947726358) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1008905279020367877) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 9298167932724164952142) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350227) (lf 127558583386192) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153056760913395896) (lf 8560118000500578123808) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1269787) (lf 1008926172224684122) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1022407284762116108) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 8117261024846317568014) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 846777896155938854) (lf 3195149) (lf 3195149))) (node (node (lf 999887088542466190) (lf 981883680853491756) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564270279) (lf 1022425977399590938) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 7010501419716539875348) (lf 1941707) (lf 1941707)) (node (lf 3178821) (lf 999907981276004408) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 9298194940028278063156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262711205956) (lf 1044959920468590648) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2056419) (lf 720660608143589402) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 981886979388424197) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 9371954913417183887446) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810651) (lf 17181728990) (lf 1810651) (lf 1810651)) (node (lf 1711436586065756252) (lf 999906880153747488) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14698373275) (lf 1026943867054456839) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652512) (lf 1022413881966198798) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003056068993060733092) (lf 828740402130911246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 8560118009296671146032) (lf 3277079) (lf 3277079))) (node (node (lf 3422871587) (lf 1008919572671741996) (lf 3422871587) (lf 3422871587)) (node (lf 14698537163) (lf 1022424878290599968) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 140750106034196) (lf 8389501029) (lf 8389501029)) (node (lf 3260753) (lf 140750643232836) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1812045835) (lf 113254932512773) (lf 1812045835) (lf 1812045835)) (node (lf 855780697633505422) (lf 8855401027962940342330) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122610110881943) (lf 16846143676) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 882790194729222170) (lf 2007221) (lf 2007221))) (node (node (lf 12147925139) (lf 1144016568994218042) (lf 12147925139) (lf 12147925139)) (node (lf 4228177943) (lf 9371972930014716657754) (lf 4228177943) (lf 4228177943)) (node (lf 140202699612375) (lf 7231916387398939181068) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 1153042461624074272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832607393) (lf 1035953267681312868) (lf 14832607393) (lf 14832607393)) (node (lf 15369576645) (lf 1022413882368851988) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243881) (lf 990869989521752078) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162407) (lf 1153029268558086192) (lf 3162407) (lf 3162407))) (node (node (lf 810740302977712260) (lf 1135026961187029036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 129757137633420) (lf 103365099675684) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194343) (lf 1153006177068728342) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 8117459209618201296958) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 999920076709396548) (lf 1597587)) (node (lf 7046832169) (lf 8264979113515059462196) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192783) (lf 1130522264866586662) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 999895884366217238) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1216014781350232070) (lf 131948911886343) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 483379) (lf 9372026955618059157562) (lf 483379) (lf 483379)) (node (lf 15101272279) (lf 1022435875957178438) (lf 15101272279) (lf 15101272279)) (node (lf 16577798329) (lf 7010555469509138186272) (lf 16577798329) (lf 16577798329))) (node (node (lf 5973155865) (lf 981902375437156438) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 9298240002412830916708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179297) (lf 140752387670028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260675) (lf 7231979450987862016036) (lf 3260675) (lf 3260675))) (node (node (lf 14966841505) (lf 1135039056553410672) (lf 14966841505) (lf 14966841505)) (node (lf 1646665) (lf 1022435872735952918) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1153006176934510612) (lf 892971) (lf 892971)) (node (lf 3440955) (lf 103366441697336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1171591) (lf 3506547) (lf 127558247841872) (lf 1171591)) (node (lf 3020251147) (lf 8486484157588052852788) (lf 3020251147) (lf 3020251147)) (node (lf 14698569923) (lf 140752723509296) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 999907978994302998) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1026919680147488820) (lf 5436088337) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 9298194954321929224270) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 1022438076188426328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 972880884343177248) (lf 2056315) (lf 2056315))) (node (node (lf 1270064576834265106) (lf 1035947767908483077) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523341883) (lf 124807187365900) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 720654011073822734) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 855787294433984550) (lf 3211535) (lf 3211535))) (node (node (lf 999903581216882830) (lf 1135006070465789996) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 15638143177) (lf 138003608715290) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 846773496901402644) (lf 1958091) (lf 1958091)) (node (lf 3342661) (lf 140749837041720) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3441023) (lf 1187973) (lf 1187973)) (node (lf 11879669903) (lf 9372080995515052818484) (lf 11879669903) (lf 11879669903)) (node (lf 1761367) (lf 124807321976894) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1153009475872096282) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9298194958719975735382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 639588118269378572) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 8560181050895361425440) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832378011) (lf 1080987064797626464) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 124804099866638) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 972880883135217678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195163) (lf 972880885416919088) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 1144027563506122796) (lf 11476983971) (lf 11476983971)) (node (lf 14832722117) (lf 137999447359520) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 8560145015501272629268) (lf 16980517101) (lf 16980517101)) (node (lf 3473749) (lf 127555966140496) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2885902347) (lf 117656804573228) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176731336846) (lf 8412697184591615311930) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 118211661586583) (lf 17181728956) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 1044919782925271066) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 981897977524863054) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512784544570687510) (lf 9298239996915272777818) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 17114587355) (lf 846777894411108364) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 6789149506826970382372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832607373) (lf 1135032459349426276) (lf 14832607373) (lf 14832607373)) (node (lf 98530627489893313900199942) (lf 124804502519828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960348811304) (lf 1153040261392826382) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391789) (lf 8560181059691454447664) (lf 3391789) (lf 3391789))) (node (node (lf 1026919682362613892) (lf 1080987063388209196) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12322920481182758551622) (lf 124805576261668) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 7231844335302459260950) (lf 17114718439) (lf 17114718439)) (node (lf 3318163) (lf 1044939574134571070) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548875) (lf 3375461) (lf 999920076306743358) (lf 548875)) (node (lf 15503515811) (lf 1135032458745249836) (lf 15503515811) (lf 15503515811)) (node (lf 113813078204559) (lf 140752723410980) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 1153009475603660822) (lf 1958095) (lf 1958095))) (node (node (lf 7453250302387237781643) (lf 123154228576300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 8486511182484352008250) (lf 7583703085) (lf 7583703085)) (node (lf 8191327264458147414166) (lf 140750239850558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974935) (lf 1153042461221421082) (lf 974935) (lf 974935))) (node (node (lf 963853893275631750) (lf 1035941173053407310) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 466985) (lf 9298185957018279116896) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 140750105968652) (lf 1843297) (lf 1843297)) (node (lf 17249067261) (lf 8117360116132747804708) (lf 17249067261) (lf 17249067261))) (node (node (lf 990895282450497676) (lf 1080990361923141637) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127007486189767) (lf 140752723279892) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257833) (lf 1153049057485979662) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 1044931877553176624) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3285391) (lf 999917877820325958) (lf 303109)) (node (lf 15637749927) (lf 9371783757939645825076) (lf 15637749927) (lf 15637749927)) (node (lf 12396644407632502259728) (lf 1022418282294476848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153054011731837104) (lf 8560117995003019984918) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13892706443) (lf 138547525812268) (lf 13892706443) (lf 13892706443)) (node (lf 12148170915) (lf 9371909873022863589454) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905540248) (lf 140752723689542) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443449529) (lf 8117360113933724549152) (lf 16443449529) (lf 16443449529))) (node (node (lf 10805780629) (lf 1080981567373705302) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029082) (lf 9372081023002843512934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 666610815545278478) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 990882084149657636) (lf 3178761) (lf 3178761))) (node (node (lf 14966546575) (lf 1144052852273938437) (lf 14966546575) (lf 14966546575)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 7305631310497920057364) (lf 811051) (lf 811051)) (node (lf 3375425) (lf 8560145035292481929272) (lf 3375425) (lf 3375425)))) (node (node (node (lf 204805) (lf 3219847) (lf 1153042465382170712) (lf 204805)) (node (lf 1400971) (lf 8486511179185817124916) (lf 1400971) (lf 1400971)) (node (lf 6241853509) (lf 138001327259704) (lf 6241853509) (lf 6241853509)) (node (lf 2007267) (lf 140747555340310) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1135006070465789957) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 8265123247394833252438) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321755) (lf 140752723837016) (lf 6510321755) (lf 6510321755)) (node (lf 2072827) (lf 7231979448788838760480) (lf 2072827) (lf 2072827))) (node (node (lf 1794203) (lf 1135026961791287386) (lf 1794203) (lf 1794203)) (node (lf 17114325179) (lf 1044959917515800588) (lf 17114325179) (lf 17114325179)) (node (lf 107598382910851810972958756) (lf 7305658328797149446158) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 990883183661285414) (lf 3195157) (lf 3195157))) (node (node (lf 1319065) (lf 1008908577555300396) (lf 1319065) (lf 1319065)) (node (lf 6107521091) (lf 1022408385615937568) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 7010591491709087449108) (lf 2056363) (lf 2056363)) (node (lf 3342663) (lf 140752388030520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384593) (lf 131950455947269) (lf 1384593) (lf 1384593)) (node (lf 16040468623) (lf 8855364999165921312826) (lf 16040468623) (lf 16040468623)) (node (lf 103367511405016791359471638) (lf 12617277520) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024117) (lf 8117360110635189665818) (lf 1024117) (lf 1024117))) (node (node (lf 12013756563) (lf 1135009369000722437) (lf 12013756563) (lf 12013756563)) (node (lf 3825623079) (lf 8486511200076538052698) (lf 3825623079) (lf 3825623079)) (node (lf 15101321435) (lf 1153002877862707212) (lf 15101321435) (lf 15101321435)) (node (lf 9445872513899808129212) (lf 1044923081460154400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832328845) (lf 1135030260460388448) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 138003608616974) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 8117423154432903200782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 8117423173124600873008) (lf 3211553) (lf 3211553))) (node (node (lf 29140078370853) (lf 1080981565829988396) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906414733) (lf 138003608764448) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 122055723450388) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 122060556173404) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1153049060707205182) (lf 1138823)) (node (lf 3288670247) (lf 1144040757645852716) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770998051014) (lf 124807187578918) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312605488510992432) (lf 747680006884605974) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206988890464952324) (lf 125351036813319) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 16174686377) (lf 8486529196882861523002) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1022435875822960708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8560027928508030550048) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1135020364117164037) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 9371981940512506298464) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 8560145011103226118156) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358904033) (lf 7231952429390097743908) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12819112091) (lf 1135033558861054054) (lf 12819112091) (lf 12819112091)) (node (lf 127008023044291) (lf 1022407285433204758) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145161) (lf 675621313334919188) (lf 16175145161) (lf 16175145161)) (node (lf 3473717) (lf 1153040263674527792) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3457393) (lf 140752388145222) (lf 1351813)) (node (lf 12416589993) (lf 8855364995867386429492) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7231979443291280621590) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 139647037456428) (lf 2214731791) (lf 2214731791)) (node (lf 837768498751226002) (lf 9298140911126400680014) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696388745191309338) (lf 124809334456400) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 15638143161) (lf 846777895753285664) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1022395190134030348) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 7305586271203111387150) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))) (node (node (lf 14966841495) (lf 837768490630152236) (lf 14966841495) (lf 14966841495)) (node (lf 7047094345) (lf 1022413882771505178) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 8560009907512451268628) (lf 1958125) (lf 1958125)) (node (lf 3522881) (lf 999906881764360248) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598033) (lf 3441021) (lf 1153049062720471132) (lf 598033)) (node (lf 11068262641749675245580) (lf 9298185932829023305780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973254165) (lf 1022435875017654328) (lf 5973254165) (lf 5973254165)) (node (lf 2023651) (lf 1153049058022850582) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1144013269854748679) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 8486511197877514797142) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 140754334482524) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 1153025968949411872) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 1144034161046044762) (lf 12550627475) (lf 12550627475)) (node (lf 4228259873) (lf 1022405085873045518) (lf 4228259873) (lf 4228259873)) (node (lf 134705543946405) (lf 8117360104038119899150) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 828759093828583472) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 1144016568389681196) (lf 15100813457) (lf 15100813457)) (node (lf 1794251) (lf 103364831240224) (lf 1794251) (lf 1794251)) (node (lf 7584194661) (lf 999900282278576148) (lf 7584194661) (lf 7584194661)) (node (lf 3178833) (lf 140750240579646) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646761) (lf 98965106622508) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 8265105217603160948794) (lf 12819161231) (lf 12819161231)) (node (lf 119311441748119) (lf 120958896332892) (lf 119311441748119) (lf 119311441748119)) (node (lf 958517) (lf 7231979445490303877146) (lf 958517) (lf 958517))) (node (node (lf 3556974613) (lf 1144016568389681157) (lf 3556974613) (lf 3556974613)) (node (lf 7986470969) (lf 8486529214475047567450) (lf 7986470969) (lf 7986470969)) (node (lf 140202833862863) (lf 846764700271378444) (lf 140202833862863) (lf 140202833862863)) (node (lf 14093884496544902529086) (lf 1153040262600785952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378005) (lf 1144037459715145824) (lf 14832378005) (lf 14832378005)) (node (lf 6778593349) (lf 1022401787740766228) (lf 6778593349) (lf 6778593349)) (node (lf 1908841) (lf 8117459183229922230286) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 7969876242132420296752) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 1026940568519524396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129755929673868) (lf 140754333990944) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523735143) (lf 999920073488171028) (lf 8523735143) (lf 8523735143)) (node (lf 3342681) (lf 882809985938522174) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 990899676335702084) (lf 1204363)) (node (lf 3825541157) (lf 7600896326860307644468) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770998018190) (lf 124805710479398) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192074417) (lf 7010555464011580047382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1215980696489771014) (lf 126450682658823) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 434227) (lf 9298194943326812946490) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 140752723673156) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001689) (lf 8560036935707285307424) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972893717) (lf 1144027563976278094) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 8855473108646722584676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025212121) (lf 140746884251660) (lf 123710025212121) (lf 123710025212121)) (node (lf 1157564759124345056) (lf 1153022670682914852) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14966595735) (lf 1144040758250029158) (lf 14966595735) (lf 14966595735)) (node (lf 8486466154191170060422) (lf 124807187447830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 5903651739295679725588) (lf 893027) (lf 893027)) (node (lf 3424567) (lf 140752387964976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3391859) (lf 140751984590928) (lf 188423)) (node (lf 1400875) (lf 9298122882434240004148) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1022438073504071728) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 1153025968278323222) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1026919677798285317) (lf 3288473613) (lf 3288473613)) (node (lf 11363446580124630417428) (lf 9371954909019137376334) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610245066955) (lf 138004279394384) (lf 122610245066955) (lf 122610245066955)) (node (lf 1108019664322756792) (lf 1153022670414479392) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 50031738707979) (lf 1008926172358901850) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198964) (lf 1022413881831981068) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 6493974567954688507918) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 828753596270444582) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619568790) (lf 1008905279020367916) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15638012103) (lf 124804905173018) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 7231862348601457147924) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 990893079265935416) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3359103) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786243596) (lf 9371981916323250487348) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262711205908) (lf 140752723574840) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2056403) (lf 7969714100451206758426) (lf 2056403) (lf 2056403))) (node (node (lf 3422773267) (lf 981886982408585274) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 9298185951520720978006) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353243) (lf 17181925598) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065690716) (lf 8560172043696106668064) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10805797013) (lf 1035951066443415557) (lf 10805797013) (lf 10805797013)) (node (lf 175926021586976) (lf 103363623280654) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 8117396132835138928654) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 1153022671488221232) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1026933971449659436) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 1130511269347491872) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7231979442191768993812) (lf 7315693613) (lf 7315693613)) (node (lf 3342673) (lf 140750777450566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885787659) (lf 113258623778860) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369638) (lf 9298122885732774887482) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441649815) (lf 127555966140515) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 8117459189826991996954) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147957909) (lf 963883578881130574) (lf 12147957909) (lf 12147957909)) (node (lf 7986274327) (lf 8855473103149164445786) (lf 7986274327) (lf 7986274327)) (node (lf 14967070935) (lf 792710505600253964) (lf 14967070935) (lf 14967070935)) (node (lf 141304358953183) (lf 1044957170078908448) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12684796045) (lf 1080989263820882020) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 103364025933844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 122055320797198) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227943) (lf 891809488611885104) (lf 3227943) (lf 3227943))) (node (node (lf 1026913085091496068) (lf 1144034160575987756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 124807187562532) (lf 1695823) (lf 1695823)) (node (lf 17114734831) (lf 6493974572352735019030) (lf 17114734831) (lf 17114734831)) (node (lf 3473755) (lf 1153030369009254462) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 8560280149878373056580) (lf 1597603)) (node (lf 7046897705) (lf 8412553066105004310580) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412305) (lf 138003608813606) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314353) (lf 1153018271696814102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187983) (lf 131950455947308) (lf 1187983) (lf 1187983)) (node (lf 417827) (lf 9372080998813587701818) (lf 417827) (lf 417827)) (node (lf 14564384969) (lf 1022438074980466758) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 7231916398394055458848) (lf 16577667257) (lf 16577667257))) (node (node (lf 10268893333) (lf 981902375571374166) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 9372026978707803340900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345490593) (lf 1153049057351761932) (lf 141302345490593) (lf 141302345490593)) (node (lf 3416479) (lf 855774094523088932) (lf 3416479) (lf 3416479))) (node (node (lf 10403111055) (lf 1144046255204073477) (lf 10403111055) (lf 10403111055)) (node (lf 4899528773) (lf 1130522263792844822) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 6493974571253223391252) (lf 909411) (lf 909411)) (node (lf 3473723) (lf 972880885953790008) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3539315) (lf 17181687888) (lf 1237127)) (node (lf 3959775267) (lf 8855419039062914973748) (lf 3959775267) (lf 3959775267)) (node (lf 14698569875) (lf 140749300523056) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 8560181045397803286550) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1035926877187244037) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 9371981930616901648462) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 124809469689944) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 990895282852692000) (lf 1024123) (lf 1024123))) (node (node (lf 1270064576834265098) (lf 1035947770123173978) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1040447) (lf 1022425976460066828) (lf 1040447) (lf 1040447)) (node (lf 64328477483045) (lf 8117288046444081840142) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244303) (lf 140750106181670) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1144013269854748716) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1044959918455324698) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 7010555462912068419604) (lf 1958059) (lf 1958059)) (node (lf 3162439) (lf 999920075904090168) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3473791) (lf 1253509) (lf 1253509)) (node (lf 12819243175) (lf 7896134307331279798330) (lf 12819243175) (lf 12819243175)) (node (lf 48934106488855) (lf 107764756799556) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 846773497304055834) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 9298239994716249522262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072797) (lf 999877191997177868) (lf 2072797) (lf 2072797)) (node (lf 141304224522429) (lf 1153030366995988512) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094669) (lf 1080987064931844192) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 137998239399950) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 990895281644732430) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 140750106263600) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 981902372551442476) (lf 12013854883) (lf 12013854883)) (node (lf 13624713357) (lf 1022435873407041568) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 1153025968144105492) (lf 1974509) (lf 1974509)) (node (lf 3490133) (lf 17181409360) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9597722763) (lf 119852807585797) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176328683662) (lf 8486484160886587736122) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609976533143) (lf 17181409403) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 140747823775770) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893331) (lf 1008919575154917454) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544167936022) (lf 9372026973210245202010) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 14967038159) (lf 1153022669072302092) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099734106302) (lf 747687703466000420) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846764701211852940) (lf 1135032458745249799) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217785703672605851654) (lf 1022435872601735188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960214593576) (lf 999920073085517838) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440941) (lf 1153030368069730352) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 1135030259721961516) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551566) (lf 1022435873675477028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 7305631311597431685142) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 140750239694910) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p31163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x454632e85caa29f213440050dd8a5e43728a6c67d0bde1bb28a5c5c10cb613028a4c37b0ab9451e1e583eaa28b0eec03851098d9a4164195905b05560ab4884475b908a1d6a396c72d00a5416636685c90492092c82c4465886a1192392c7250ef5450e2ef8620a28317ac376513f8bf6189a89ec8250b5944ee2fb86fca2731a4437e51358d7e19fc37851078d9a197c15582ad220e130a25ec6cd226a12f289bc6cd09a2053425f84bd0b9244d632f832c8e3f1c7c42551338e4a21243695131848a172a897c0a9082944b642c87f0a2571b0437951298be61bca893c357224b212c42687a8a14f1a0437848038d7e215c42d87250e3e21243f990a68e431c84401512389261192890c6cd068e1c12246c6cd06860cb2243c48d0ca2121a88fc3d707a6008288ed0e122371b0433e91198bde1bba2afc52f0abd445e29b85ff07221a4c2b65115868a1bfa889c2270442154a40fc725103e16b2294c4ed0a51444639087f8a1e31b3487846d18d824434368910f90921c943f88857212944361e185f30d8218b431886ed20d612aa885c84d0fe544261ed910787b20082882c3d1079a0082835d06b0fe5440e143860ea203437c42e50ff8a7214ec01050fd883a3ffa87dc43709ee130a87cc67f0dd943de36e85caa1eb212c426882aa1e7418c41450f186661ba2877c5eb21db1b0437750eb850e1842874c6cd0686091486b50e78a6a19dc2f08552a1cb02a4122834304f5438e122827aa1c3434c42b50df90862052410c8210b5943761bd855e8fcf205c41887e6a1b720c441250d98862118a376c6c10dd9435e0a2832ca1ab1fc4869c859109143463008208a19f036407c472d904e1cb2866c36307290b96017822103ae07e216dc2db0c960b92865c8470ecd04fe21b84bc827b04fc002813c81bf037c06e8660a1930a9419250c78ca6197c24250c59f6a08447a24edb88d611cc3304ed99db23b6c1d08ee0a18703a425c84409db30e8c1d68ed8a18300b40948070a17f15841db90b0a17b075c0fb50bb8cea0b7a85cc04306d20f2c1c94ee7a1723b5c1d38ee69da33b4476e839f1dad3b461d283ab1da142e61d783ab1da5101620290b9072e0d8c1f550b987660faa202c40520a942de2ff90b58796172a745c21304323a2a858c041216142ce020822500e142c6104801f072d42be02183b700e13bee77d860b1dd142b60b5817105c51dbe423876e8007010400150ab844201040eb82088007082400680708003001c001800100a60df439387bf908a1efa854c6bf0f321e84392872110921fe4853c4ad095e18c4852c59b0db1428e36385e10cee1b8a850d09d0db2427e42487250f3220d418b85a70c8142762cb859d0c820c5c84bc83910861e72849c065094d42361bc81538862124c231415182a2054c010508590b21e62839d0850a2141c642c87fea0d71c7c42d5057a0ae130a82fc52d0cda175c838505d86060d5256dc2a505c5294e36384df0dd1282e0db8263036912de50590931646417c39287d920e6417457b84d7028e1b1c84b84f715b641ac36384d7212e10bc25b84930bca42341f5833506da294c3378454a137124c288505d9416424c59184df20b9421e29a8550a0bb2c945059093164641cc84386c720ba2a540a2909b06720c9c194864b0b6e1ba284dcb2521262c8c839908720eb0d0c7e6505d964a282c8498b2320e6417442d871f0f361b0411d90750672426614e8316a1131d4c420873ea0eb2c94505833d164a424c5919073210e3f3282eca0b210e1b1c3608fe721121fe439087a120ea2a5482e814506860c9a83ac23b067a41d2847c1e505020942844c6c12111421e3608333066a2a54529823b067a0a6418b879b0f421c7c390885b0ff21bc43798637210d41ce8498b23164a41cc2638af6a0e7131436386c1028e4264847885b0e3e1e6c839908ca133131484bc3cf097d424e2ec8b2520be1c9442486c10cce1b4a835c3cf0981417e2838b250fe2215c8498b23212e417c38b8feaa0bf2c9459190970a0e1b0482f8abb0be61bcc37683390c6e426438b833d19ae2a5482e906aa0bf1a0482f5099826a051c57b84c90959417e84b86c10de20ce4054905f15ee1b2c0a383d5037205d425f505f8d821bb42d084c920bd425e360908f15ee1324844d095157613fc56d867f086a422284ac6c10be60f0c37686370955423e36084f709f62b6c55d867f211d41d63609075062d424e3cc8b250d824244839c333066a2a54529823b067a41ca848c4df2115423e2f986eca11b1b1c2f283cf0dd21924260508b8d8e179433886e8a1131bb4843c5a109551ebe43183570e471c8c3d75085a0c61ffa841c6d70b3a0c5a840c373004141fe33485d90da541f6360907ca0ef1b0483b8725109241bc3cd871f10b641f637886f30c5a1654369506f863218cc837507b90b641e6426879aa0ef1b043cc8857063241d631c86f0a0e70a6418b507183d2152a837c31b0b3a1b4a836c6c10fe21fcc392871f1092216c36885950dd941ae122832c9043213441050698d8610cc26584aaa0cf0d8c1d9867306ed41963d3906390b2215a830c5d90dad417e21984aaa0bb1a04155898b0de21bb419c85e70be62aec12280a904fe09ec1118208a0b7130432f832aa0b3130482bc43d087e008282ac3690735414e032806b0525) (ReplayFast.packedGroup 6 0x32a401d845f1752048c03880c9018a2d2c5b6807301311fae322864d124645f42c885bb0c4e195c8cd85850c120fdc65d8bef017a468435a8cc9075a046c28791850732467465480c5007601c4860812317121fac5d45185997633241d6845d230a126a8d1c12300e146868d084a100e203148ce847119ad46861fb86cb0d920e648ce80c500e2335c2528504a33f11c423b81ba8fc31f8424d519ba30204b435a47eb81a2117c24d80fd0fd61d3e422874ea2f312940384c25a2c21fda096c12d22f1195e2dd85c5007a010c2098c250d5e466c8ce8656906f213441b8640a33b32ec65483f916d9195e32b803f0086193424588f91992117c654519b807e2ea2612c03f175230941788c58984b0104612519989921b428cbc45f11f11e6e0e2879b0ea51d1e4238746a327132c5765175a2f61ca28b9c0d101f915762dd855d0c4d432e8658734991300f402082788f2f210c3cb4bf98cda2f0e42188390c811e2e426878a94ab21043f648178eca1fce422873a8fc31fb43cdc8410ed115768be85850b2215bc37989230c9a19143f086b517862fe41878123067e14f40fe879b1912098c2ae479b8d9a0cdc50687f314a9157629686bd0cae19342e285bb0d9a15748b9879b102d157633e85ef0aba122a8b9c67d0bde104c2aec3790dea44042ae48178d9a0cdc51b87f313d11e6e33e85ef0dea217c42d8831109a205c3cd914914d2276c857c23b21312fe62c885850c9a191435a8bc30ade14b435e86570b8a16ec148917300e242bc19c8263007e264424584130bde19f48ba892e97871b244d686cd0a7a0a440388a15061e0cdc0fe8a5d0fe707a45fc47e1a2fa16443f989230d9226b45e18cd70b0a124414086f3052201c425087e08fcf1a0c23187e70ab91f863648b2715c61a0c3658505160210cc4d686cd153e17142dd80a908260de41cb836308c60fbc3f0808910b228543bd823b0bae094a5e1c92322fa164436487f3135a12948c980708fe745f42c285910ade1bcc29689230b8a1fcc252849d1786465c33f86bd0b8a16ec366803d008623b44c8833d082617bc8bac6f522ea24528cbc0710192335c28b83f0a31f1f448bdc8470e692f0e497917a8fe71b2c3f9894b17851fce8be85850b221bcc29689230d7a1b343f98a8b161a17bc33e918f09422b4c21a866b067a1bd442e9195908620e414e8640a31f259c8bd5189a31e32023f9d17d0b0a1b342dd85c50d7a1fcc5e1c9230de614f48be8cd70b221abc2c286cb0d9219643668645231214145e18397003e45ec09581f705c2462e19b8c80a31312848bd5181825e45e60658070978717142dd8ad78152104a3f9c03d008623b44c884130bde19f448a834107861bd442d884d0fe645e24bac5890c41248e2dd89058b1e1882379cc810c9a19148c086b50de624140978bee920b1bcc322864d23021acc2c7859115ae2fbc2e285bb0c4e32ec8bf80cb00e242bc01e8ca908262db41fc89048de7191432691810d6616142c785910d6a2b5c37986cb0b76316408c91890c4e32ec05e8923093a462c5e14923a2fe17142dd84a7232601c4857803d12ea248c654841306f624128c9c0c92322145c66b51918b8a0fc28c7ccbb017a316408c86450c9a1acc2c786b50a0e14345e1cccf19ae129c0be817b02d2117423a8b4b17122f0c5d4802300ea034c01b808d01fa463639a88470ea14626322864d23021acc2c786b515ae1bcc304805f094a12840958b89004a1b2c3648cbb017a462c667918907ee141466b518b8a1a132c5725189997617140b4817d17862d2c1f7807506ee02341b187351952211c1d087d1085124ee49d893900e146068be858f15ae1b348c09189188245fc19b830f059e30241068c25052242ca8c4c20f042a309460482cf05c946062dd862722fa1abc664918102fa05dc667844b1711460656b917d22fe1abc6648cbb075a0a042c783010de61af42e286091696008c05c918107e2131433383770daa0d8c4258ca9109a00ec3d4835b0236143c8c3c053085a460e8c1872aa30b10b43f6918390821f4a8c0c5c507dd45fe2e2803100560fba8bec5bb0c4145ce2e385bb216601c48b7c03d04fd1dc6420877095af1b348b783368de71b2459086cd15220cf43658af30d7a193432286f30d661ad42b78585163214bc2f7867d22e62ae41e186f510be216c418884d102e1fcc8a48ad7093a2c1c8bcc433098e12aa8b9d1730b76193432286f30d6a1acc2c8858f0b0a189c4c0897d22f245ee1488070a2f326043658af30b8a16ec25284a1160e131c66b8ccf036205f420983ef06c60e5a379c5bb0c4e0a0418086c916421b34548833d0d962bcc2dd86210b0a2c642f786f322ef41941a9517590be45848a451738d922c843668a91067a32228b8c13100e11fe633f8435095a1fe440287a110c20c6c2d186f4a2df195432686750b121acc1678552a14b41a433390a4a2db0ab41559104a22b1b243029114a2d71e8c3d887faa2d31b2434785fd0dfd459e3628341214d41c683887f0a2cb08ec11f81ea8de71b0c37947e590861f923e6c8050f99458e3d887a2a2c320c440b50db8b5a436c3cf50998d8a0d0484c46f3867a1bca8afc3910ac9457642b87990ddf1b043778639062d456e4008512a2b3421442451578d8a0cec84c5155886a12aa8a9c37b194d)) (q (ReplayFast.packedGroup 6 0x12fe36584be865b1b3419644c38d96130a25dc6cb0975130636584c08dcb1b1c37241e38a76078a1b5c53906d515b629b856c820f00fc08340f9805a03e22a9c5350aa5155629a85548ad714dc2b545698a6e15a22b3c5370acd159629b856483eb00bc0fa41fd805e07f20fcc02f03f107ee01781fa86ef00c41bb43258d9a0c92193c6cd064d0ca6366832886571b34195507f8d7e41fa2abc5350aad1ba636386e88dcf1b1c37346e38d8e1b8a370c6c70dc1457e35f915ea23b1afc88e45518bb615428a5c6cb2295419e01890668e331c6400546bd817e1af28d9c51d094d1af61d086bc810b02142e551b180a603c43a38728a35f198407591a8a35b170c12582490cc210ee21c843b004146ae7628fdf0a1e3f928d4c5c30b82021c87f4f119d8a3e841a88f5e9dfb0c0c37a81e91e22156c77e517d86d20e528bcc6470c9e1ac28afc6c30d8a2a0a78bc6730a6a154c359822b1e2d453e33985890d6144ce2eb81e904a1447636186c11601435e34685f90a6e16148af50d38086121a7f9c52d0a5e2c6256ecfc706a23be235dc67d0cfe2b7235cc6b90c861aea251c52b094645e278bc6b10d6604c41884da78bf2348e1e58414924736a469183f91b4d23862fc86269097453c42547998d7e434a392c7250f31215e33285d50da71afc369480d8a6e45f23d1c6891751000e2fd80310aa2203442b800311ba223411d833d21321e8c3d88863223625cc460c5850c41000e0018857101a175433288e1067e1afc2ea86650da6212442c8799005e00c486d8f23118216147f948e18d7e1b4c42488590f320ce486d88c10a6e1a2c89948c1912a45d44704857800620342ae89230d7e00c42a888f1130622ac2ea8665223a45d2406d18900063c5c8d3880d0062154445c85d50cca215c345917f1181215e001855d1e2e469c40682450d7e00c42a888b90cca1754369884910b2215c8d490d700be01843258311067e1acc88d8585118146a619c911b118214dc89951a78d12445278bc2b100be018478b83370622469a8d0c78f0f0320c43c04f178aba09141a18f170ca6435a8aec33f22b93c5e02f82b100c20c440188551222a3c5c4c18303067e3ea278bd11500be0ac40308311048a000c2ae91a11e2e1acc32590d69e2f161419f8f16a343017c158806106224682899c5fb0b0a159c12f91329e2f19a42ea90db005e3c5c44a51a7805a00bc8d2cf1b1baa0ad47d051a1805e22ac78bc30303d23c5a8cec3c320d1466e016802f23172de45fb82b5188946261978adb805a00bc33a8ada901b00b401788cd0cea20328c2d06506a9460e3ad8138a2ff0cfc86d46d58d7e1b528bec5850d162d2a8aec5d921b544ce2c285f50c45434e369900fa1a645727f9d00f0a823fca3e5c8310f9544768998798a23321543918352a1b71afc88e86d2907311b433040038006197432387eb0b0a263c2b780310aa225f4016802f11461a1437a88c905c60b843578839065e23a241cc66b0bae14b43629175053a1e643ce88591086201c41c85430c8211142218b7e8deb07a437a4825855e1982001c0310aa225f445187eb0ade00bc2ae80030dea2324412917d11d20cec7914825806215444be87eb0ade228c00185d70a5a0d0c47491750f322164403866b0a892036152832f05c51bd62eb852d0cda0a5c18185450d3b0ae440688310f1d000e45185fb0fd616144c780310aa225f402f805d005a00bc03080630aba07a446486750006209434e82e10ca60a948bf88e922ea1e8c3d8886321b61bfc37a50db86921bd688d89a88d3b228c0f488c90cea1a142b786af0d3a45fc86d82770dfe09144d488e90d8217bc37a50db8d0a228c0f488c90bae00b41a188e90d8a0a748ba87990f3a21644218807107214b433585430c8210bc22284430cc20b0c6e948258fd616144c780310aa225f445181e9119219d434285d70bf614b4016802f0aba436c1708653054a45fc47486c522ea1e8c3d88863104a1bfc88c89a8904b228c47491750f3e20c4412823b0d8a17ec12d85cb077e16b42f883cb1221436e4c7869d21b645fe19c833f0dfe26a286dc1e911921a142eb852d21b61bfc4d486c10bde45f447486f5a2ea1e8c3d888630de945f6122832f2191436e12d83430692172c47489a9077e1b1411d91750bde436a8bac23b22ad425e1288cc99016210c3bf4cbb852e0c0c17d4ca98b7e189a64cd0970c8131661068c20981345d4029408f80a645d40474bef8bf218825d4c5f70dfd2d2e2fa856692471a242fb83490dfd205684287a68fe31fc442c87ff0a211fb6346849d0d611fae2fd86208aa314d42a8476d902a210c3e445518ce616242a8455da2fe157239dc83110191cd66208c09049a2d2a04dc03501351cae420872b00a51bce3eb81c50f4a1db235ec42b0caf460c029455d8fd61914326892322fa16442dd86270de6157432b919b0b0a15bc35e86590c122fbc39a86af0e7601c409587ed0cca175429682e103ca15143698b899016210c42747ed8d9a462a39dcc59023232ec05e8065019203145a58b6d00e600d404c873b108a1d948c481c48e6b32ec322864d23362fbc05e86b519920eb408d850f08561f4c3e787d11082211442387ed0e761cd424d845d17520e5c1b18c990052113c2238b89199e43040bc80c516962db4039808c9753) (ReplayFast.packedGroup 6 0xd4059807b013200a41d38213021a48b25a8cb5107520ec41d6901896a32d7c9418b8d17922f5c5a88beb006e04441098029016648b404d4b5f97ba30645af8c8d196e046c01c8213015e026c014922c97ab0fdc0d7819d191e2f545ed8c1719162ff465a8b5d023600e410980290a8202bc9424bd5a5062f1c5ea8be91d162f145c58b4f007200a42a0811101664a1639487fd0afd4a0e05e811b0a1e1bcc2144c8f96c232ac6478c1b19862e745ef8035016600a4109810d0cad4a062ec927f8cce1b4a93ecea71f16143c7c1527b89b61492244c43b0911415e1d99056a4f3096c2e541eb83a607aa93bc263082949d629c865b072e13fc20a81ab0911454636682450c0e454419552738862115a938c7470ea149be2ff85caa4db1e3415d526b852e48ca934c2452485499e10c872ca4cb0914196526394922c140f489fca4c319fc378525f8c6e1684255525d86060a5c17e4325848a0c9292dc86110a644ac37885950c5a1b6292cc5ff0d260e442b2525783d219b42a252558d1a1ac2929c297178549462d5831ea49f199c36a524d8ce6155a925c1e9057149262ea85d91409491e21984aca48b0cbc1529218a4870cbc8644327865e0c9a920c6930cc148fe2f1923d8cf6421a91dc5a5095548e633491cc864b0cb40b48324a46f1a2c2b65235852e19a4919c52f0d0a2f0a193c2a5064d48c633486d4a45f1cbc424522d8e561cfa891c43122450c6614e83188f271e4c320522b8ade154a914ce4908be40a2913c6910e09423633f908ca44b178c1bb52238b361b62884c14d221148860a6921c863708ec18d521f8c0e172a90ec3cf09aa130290dc66709261b544258512a433091419546578cae10a290bc85b0e3e1b6290ac5d50cca1b62903c433240d45961e79164a4071a2c901520b8cce19fc249920b0a25484e334906ca4231764369520f8cde2f0a903c667099641b68e4906d0956216c903520d8f621f4a905c8010ffe1c7c83186d90b2a1bb2904d0630956481e2d086eca407160c9015205a1c21b4a901c6010ac948060ed81f4a3ff1f7c42951fd83ea15528fdc363072546de8db8852a3f3456418c44d989b247028fbc5fd0d1e0ed41de8564a3eb137437051f39dd247c676f83f91a8147be88584aaa3db178433b86e0a3d70ed41db86b0a3d33bbc76f845f1c0d0dd62f18375210d479e41b885aa3cb091413f51e3a2221eca8e2c5e1238947863389172a3bf1324249915ba392456a8eec32f0655476e82991d9845e0c428ebc27b04fa090c10451d588c61f943fa51d385320c628e8cadd1f2d473e86a86d8a39b176436c51cb89b614aa8e4d10b0e3e21128e3c71b0e79471633b9086a3870ccc26e86e4a383179437051bf8796103a37ec6050d121bf2838d0710a25203e3ef880ea37b17948ddc4d30dc146e686a86d48dcf179437351b78e42144284dc4cd213545ce2f284df0dc113be30184ef0df9459626884baa2ab08a40fe51498ce21aca89ec2310b25430e21990a7878612aa852c45521431f6c3fa509d909244b4834508389c241be21b84baa0c31a2430186fc8f931f2482dc7e508c510462de8410a0af0d8c1cb4859a22212aa35ec03b0d79023e011808e909b1afc85048478d7e420a3f3c52f0fcd1fe636287f8908b1afc85248438d96415a2ccc5992139210635f906e907f1a0c8a444058086101241ec6cd20b520ee01b9172825b08bc0964835804e4592418c6c322a920be35f9060904f048c18848238d82429a40dc46b21852046064829286371b1418d45438a5a150a078c02501e107b601381ec83df009c0f741eb804e07aa1b8c02906e1022e011808a811b008c04640fd806e03f204bc035012d026601a8098813b00d404e4201807208021bfc03b06fd0e0601d838086fb00ec1be46f18d821bc23bec84d0ef9202642688088e5f2164397480590b22042005c82700151d0641387408fab209c3ea47c5904e1f123e1c84110351ee642087b88eef21043bb475390821d4a3a4c8410e911ec642087c28f271ec43c947858f621e123f4c8050fd11f7e40287de903b20c489e436190620d82405c831105d1e36421878c8fb7210c3ed47bd9086202a3d2c7a50f791fbe3d287ee8faf1e943eb47c78f4a1f1a3fec7fd10391e1e3fe87868ef31ff43bc47738ffa1dca38dc8470e351ede42387b68ebb211c3ae4719908a1c623bac8450ee9190641f86408f6720f4320473190761902397c8350c8116b641185ac86c31ecc1b040538e62014a394c72f00a51c9e39480528e3b1c9c029400b8e3a002a38dc71b001544a63609128862f1b1418b431f8d8a0c7a18cc6c506310c76362831c8db31afc36c46d78d7e1b5a257c6c3095d12ce36184b289571b0c25544ad8d8612b2258c6c30961151629685448a9314b42a445478a5a151a2a5c52d0a9545f6021917c8f471b243d14ba98d922ea25a5c537169523862ef88e08abb1b1c2ae513b8d9244ea89cc6c92271434602090d0a22714d488950cf805a433a866c0432199439630390e4a36b17cc87c50fb8d9643ea09fc6cb027d432636690c8a17b088485e50bf844e42fa104c04104110e5e02183968737010c1cd439580860e521c9c04307250e660218398a0ab010c82a47018d921c0237fc6c90dfd1c0e36487028dfb1b2437e47058d921c120fbc02f03ed))) (q (q (ReplayFast.packedGroup 6 0xb5e07c82c705ae19829b3c36320ae0e4c9b2c5ff0acd4a0e1dd928284430884985536387f20262063c02b018e01c29b0c6030e094d7e303840e8ddf0cf411d86eea6bb1a0419f830322ee43b2206c5db17dd101e203840d0b954d6e12e82670b954d6622f80fc84af034c15a80f0849f093c2ce8256a6af0edc2b0917ca12701a484953558766102c8fd4d0180f6025a67eccfd069a34029a9c34d18b94d4622f8ba6985730ac1a88c44a69f020487f534d9772143c5db52f188664bc29a5c14321fd4d260578b5ca68f182c5ed53458e6e0704395533990161fda62cd33918b230129a1c11b02262dfa9a0c0750115322e29a853b19154cfe05f80b116b94cf60cd827ea67731a42878c6ca67308641098bf0a66f02d405e8b4083f30b4c0fc5335996a143c6615323876a4c8a5f2cbe5197f32c42878cbea667182c61b5331a19607120fcc5350a7607e2997d0850f114cb608680fc98a32f342858c50a657028420a5329a652143c2868cbca65332bc2858caa998f325c2278cc6895b10d425653278a6a14e41bb53258ffa1ca2991c5370a7211c41cb5321998e32e42878beca63f14d429b805b00b2164a98ecc5506a230e298dcbf30a82312a8f5c64f0c8e47aa0fcc22b03f14c66336854105714c4e5f68c5706a230f2988c5350a6e01b403585929adb19dc3744815867645d440a835681c700dc0718d329a8b16bc2db827a96db049423b810681c700ec6b980e308fe36125b5c675219d120e1b1837681c7120c6be803b1ae600e46a590bf01c64c4c08340e381c60364695803b1ae6419c2278d6c890700ec6b980391a9642fc6c380e3024a041c06c867520ce1a9c3398d2b1ada35641728d45056a150445d40e38072352c01d8d7316da2dac071812508ee0ed4083801d0e86158c1cb412188fa041a071c4831a8200e46a5803b1ae64c3401c8d4b007635cc5b68b6b0242007400d80e3041211f403783968243048401c8d4b007635cc5b68b6b020e11f40ca81df1ad2082411182251aa60d2c6ac4483807635cc5b68b6b263211f4988803b1ae600e49868d4a88fb11f42418660a63300e46a59319007635cc0ef930d04114c661118225262f354c1a88d58a62b1d9c3a380f0a62300e46a5803b1ae642fc988931382461ae2988c107217e006c35c930f844a0822986c5610ac61ac2867c11f219d4c2e0eb81f4845b155c1169086a613178c1b98556a60f03241f753058d321a8c3305107807e00f40de4843a20e210a267c3cf099e12fa421c15510860cb2883c65f220d210e2e482490496210a981c3cf097523062fa88c0a6031d043b052ff8ade1bd297ec67f086a18aa97dd2050dd920fe0f487928c57132483646298c5616bc31444b98a5e20fa25ac65f096a12e482c832ca5f3132497bc6d925eb435485352f38c06140c89052f18fe2429a977d21121ea440a976c2970d0e1cba975c28718794ba6338870723794b9e7518ec906963ac2883c4c307b6441a85bc537216d4b9626586d0a5c7458c43190eca5c315c42f49102a2cb13848b252dfa1da168c18b52dd850e094296dc6930ac9440e2e99102862b169c18a8836a27317dc89c479398360a5c3c952d9845a07f296bc5eb067a32b296ac33d0476323a969c37b236a217c3e583fca5a31324967d0a72222214c36b52cd902a0d4a965c28706a54b2611d8316a58f202441552c5a0c643b216fc2a901ea0b7a961c5710a854b0687986eca57f053421b921ca57b133436b4b0b896e2c2a95dd2bb098e13344fa40038b22000c03852bb93da132c4ff40e581c60394080c6a50d36198200bc01b002e0404244526f872e0e4c85c926ea573048c353869f256f041c3a1c0e501c619821fac7c70e850fb61fa85b507d90f861f483e10b951bce05e86f3084d4ad62ad8200a56702f4958c769038942d61bb85e321694abe01180b90e394ab62db85c907e1105e16980f88823104420b52ab807600dc71e52a98bfa1c12953c50f20914a96037806b094d4a8e39b808ca54316bc2de83f0a53f1e9c1aa50518c16414294ec3a50e554a6e82e91252533174494bc6690da54a5633c86e8a527085c0138037021e1cb2948c471094d4a3e303841481cf039c330528d83b607e2945c5e3251319cc2a9528788ba129a941c54d06ed49e693a808a8ee70014046474d8ee61d3293bc36320ae160c1bb4e8b80e63a2a93ad17b0e7949c6078927101f945161b1848e9d170264662873c9b6f035409d80fd0ea61d7a662d17b01191bbe83190850ddd32de3d487a720f2418c3774cad8d8a324440e879f10be1bba648c6350c7a323e8768c8da0f60c5a645c22903f1307611581f698370a5c18182b89833199c26686d496bf00c48a24b518bf2177c5a88b5e97d713342658ae697c311043304bdd8b2a43b25cfcb890a8518e631c831696a317e41e592770bbe17e4355862504c617e42ef86ab0c4a2e7c3048bdd17c2097c1e5841309fe415c5a84be1879649e25eec25f10192f5e05880af1d452f5603d8098979302f40598d369777009401480271b6d2e7e35585df0bf2189413185f90bbe189412f822f0a6a14ec0fb83cb0bf2104c29b864f24ea0ecc1ce84150c122f525c6c3ad19692d8e64e8c1b0ab6330a5afc6ab0c492d461e583f7082a06bc0d4819d16a22d8c5dd8cad192230745cf8be1198a) (ReplayFast.packedGroup 6 0x78aa09c7a906a550461e583f081d31c54074540f868649a2074c70d01d14eb61a293ac908719ec4215407865a16fc2e487050ca2130a1efc3df07ce172a932c34524c947f6397880683cf0f2c89741038a82440a074c0e90e262ca408191fd164228540f39406a81b1a2ca05c6010ad947f63898a15165203a4590810303ce0cbc52e41e7850e19ac0f481e69f5f16bc2de83ea83cf0c0c60d81e706a5373e1dc837689a33efc7d784511b9d03a608180e923fa134459454098b06420634585669087178c84390810aa5134650a8287135a26a4268911d160210cc4219407a1922972421c66f108543261a190c881d30cbc074539f80a61f5c213484386060a5c1a987ab0f1a48cc60d8b2703ca1e2e3398583273d079e3c587a881d314f408183331356269c4d489ad1652285452e82870ba605140e5866f06060a5c1a987ad0f560d0c9fc880b0f1a04845628c1b0576447458085ed03ce03bc21986110c1e48cc21083af01d1040e19c81031085501609580f8871f010c1c7802082071c3408154038b7a130aa00d0bd04ee09fc9ffc22903b94ff62b88b2682070ccc5948103065e28549fe8a5ca58f173c2b892e1258e495a9fecb2103d20a1c33586f5183615bc2b8878f164e1e0434586010aca093c241808927f7136c1f653a784620a4a9b5c601040e078c96c856682074dac08153a3807e00f40dd44bd897a172425f536b866647f626e8d6ca18f01048b7410382060ce4421c2450f67051419443878ba6094a1c1c6c3086620da0eec0c50525040e19c870d135226b4081812182aa139c42141038e1a2ca4339853506721b3488e8b01048a040c2f385e90bda2c9c562858324061a2c2b3812124b24e8c1c6838703ba081415291fc8207091421986730a6a0ce4366832f14ba05140e5866f052e0cb432993f9158a040c2768ae307062c9c2c192030c02159c9d182210aa90e0e343852f06f64dac3d982f50fd211a2081c245065a0ab4155865f0ca60c0c5948a15050e26b44d486730d9a06e40db809f014a00849fd849d218e040c9d3838f07062c9c038852f0d0a16343c981e50aa94fee083812320a63d4a9fcc4f1015206e2840c1f121010486246814f048a1b3427890e501524ed482982230526032c0dd8121082108b62ab822d03e93dc67c58dc3089e3dc2897c607225d4fde19f93e0891b091424651efa1f210d48f7885aa7eb440c9f9c81f1051432612290c88143028420853f18d02418c84290ed0b46455a2a2c5d50cca15129f7c5cf27d21c9496453ed8bd60a1c9ae53eb8e1a1a2437f53e983d208ec96e53e78da62124842833d0d02455c2d19204a2130edc1c944d189a244228b2c43722c94f963c28854a40b481487652c985324b229b5c52f26d5000e2c78002a7c7174490b53d58ba24f529d1c3b327450b5e09482d6a2b7131c8ad52b98a6e4ae290dc4cd243546b636691aca5c71a0497153bb87624eea9d7c5d1275d1e6e06a879aa5a704340e2401780be005a2d4c5f325a50c562d483149923167c64853e18bd644aa12bc11504ad4e4e0599392a6c702cc9b1536787664d9a9acc11126b14f7e0568e8aa56b084c95a5277877649da8e4c4cb23910d862988360a7bb03249e6414b866a052a9bdc22726f507ae10681ea882f04a420b44b98be212e29edc22903ed2f5e0598bd6979302fc5e452498ba2492241dc10b1075206e1b3881aa7b308bc40844d98e261362071c03501c5120e1d98482a7af0ee499352a98d1e4aa28fdc3b323f515762d9855ca19b0ecc86650bd805e42f29dac607015209fa971c34125c6426290bd21722550aa615493b4a7ab4814895513b8d1244ea9e9c1c9038e01c29e8c3cf09aa12fa9e7c4df23d9323e2ca859d191d45c61179170a79b08a414953cb845207d217dc8370f2a0bea9e4d39f06ed4f1e349856aa78b00dc088872aa47b07d491e81f6a78701bc03485fb05254f063458564800f0df40038098810b091c1388084a77f127424353bd8c0e104a9ddc21f023a1caa9dcc01506ed4ede346848ea76b0a9c01041dd8a6a07740eb90b50aa92ea63488ba8a2771c2c89d53b38c0a0d2437f53b1854e0aa488f414b89be4a520a4c14b029243fa9d7c287242243d687a861089b319c426c427d8c92194435a427584fa16fc13a53ad848a0ca29d5c4f30a022a826b6c5e11ad94ea642d90790631489691283f0a74f43fc83383630cc20aac01052c38e76152a813c5cf258535ee6bd903307f2409a837c4f720dd4e962089057217217fc20a53a3a3f60d8c85a53a1a2f64db2992c73f1a0103a6992857a81cf03a4073537580e64dd29cfc5e30aa54e761d791b0a73700a41d3872ca7330fdc5ea5397876a01c29cac50f03894e4e03d9362a72301d401180bd021a00dc662ccc50e4d4e3e34f86a701bd4e36998808ca7171f1c0294f599eb20bb47a65389a45a2f529c3c037270b1cb49c1c76b03891d0e35086970e854e0628681c4a3670ed4097847123654dfe94e92a2a6fb02e46049370818f04bc063537b8ac2082298ad31503894de61dd8376a6ef01cc04b5375815a02329b9c3b9094d4dc605c808ca6df02e49b6c07501191e6e086879b01f91e8e03980ad01311c0e38587a28c07180c381529d80764a7216ac1db055d0b1616a82c50cc14dae41b88130abd4da6346868b072d)) (q (ReplayFast.packedGroup 6 0x32443208bc322c6217496f4c918b4e3242a52c38310b5528e2fd9130a9433f947ea844f1ba9527e2ec920487770eec993549d9dea3f0c1a88f94a93714bc1e1881ea933111c7ea54978d9218148985495829a0c9a380c5010e01524e8f68376a923053482c540789fa0d1c0aa9406a91f50f441b51218d221404890548d89fa522e0a393d0a9130f3c26a9441a43a452c21e843f2882172a9d5c5032755521e1e583eea90b14347c05483a0020d3c7c5548183661bec0da5071898e41c4a3a547f869251f62819360a8f74ab413d5479a8d6277aa3bc7f728eb131c86154738bfa1592a38c5010e09489e3028349244d51be018802f0aad51b61a39268a8d71a4428094698c0a519e1a4870481d31c540745461879e0fc2a2cc12901f1427e0a69244a11f176c312908f0aa503a6a1180e88b331afc19d829d0d0e166484f86d2a5370a74333929a899f055496640e9899e03a4386866715fe132c36a8849225a42748ce8ac2a8af1a3433a82a5235a41d2267d423099d427627881e6899f03a433385d1099e1b4c4249085213a16ac8ab509d899e03a438686670ba21b4c424908522ae08ec4fb80e90cce174484e86d2a8a30aa4330544d8cce1afc218941ea87b169c31e8316a53710c4a284aa78e321cca267d423154e1c342678a84a31f0ebc8c744cf81d2199c2e884cb0db221248968aa7099e0ce438681cb159a04d49fc919d14d52a9e55384cea4a750dc7a852198a820dc2553c339154e139c89b4aa781d21c345539218959b132c9234aa78672174433386bf028a13b427883270da6213c424878d225a123414a9253154e4a6c5218acd057207a4218941f03ca2bd43c58afa954f199c35f843320d246742d2943d154d494e4fb919d13b9486619c8145039606dc24682ad2432136c9295421875e4e12929c1cb0a494866252849d020d477626584aea31f02e48c7808c923319cc11644cf8e1a246447788f3099e03a433389cf050e484489288550e460d5c8ee84e7150947763339211109244b442885d12431246626784e7099e147c28c80e90ba21c3433386bf0a0e515c265843323921b643d4882b10a2213c42487810fb644b4a1c90c3248e41a409a85ab0b4216941e48245123213a483a91dd24a60a1c1299103275e02d404683af231d494e4f589bf0d0e494a8eec35506ae3afc143830328c141d615291dc923317444ee8919050e449483a83568bcf0ebc39544cf8e1a179c26794211509133e2f380e90cce1c342679456a5370c0c5215219a0d241d608c828710161e042d5825325ba02d410b944c86530d0c19445e781d2199c2e894590db22154391885110161c3494d907511e6136c1a9835706060c2418389cf28ce179c3085075a53603a433385d128b21b6442a87230e1a0d4c18186670ba21b6442a872306a60d5c08c8433109244b4428880b0f02141c90c9075065e233c26d830728ce18442d185a104a64e342585467837e199c2e886d9109e1f6c2199439109244b4428880b0f02141c05e8525289a1244258931508ad41d626d9074a8cb28242b88a0ea53703a433385d128b21b643868287139e10cc424884f0f1a199c35f921909b6306c94d829703ca06fc9198a0f0f162824296872f0d0e27ac24e8524a43351840a29219054a26faa31c34327f1518619789bea8bf192c32986b6a8b303a4386866709965162a2ec56f2515516e1a98357075e087c05e811927095166a109458899f05342675459950a515e4fb912506065156a078a42a8a7456490854518d0e213215dc3030575513e02080430ad950662199418a89b0a1c2d585a107920e1c8818611011a0ebc6045437a86e3d9a8c7d18f084d13962728345226d4b2e3028704a24b484489292caa8970264a24c81703894e3603a80b52719511e1a583511d9551162f19086a887034c078531581a6044c98a5439804a00a422d50838fa61ee41b84825854a4992074c71501d21c34a1c8713104a297484184db288628542e9823b22ea1e7c3c0880b27d209441c38b2103ca0224a2354438e1a1c4ca219082a86314bc341872e904b1c3484184db0e2603a4a1c867528865114580916515c610c450a85d3047645d43cf879d210a1e048b087a704a20e1c0f28089104a2c843359430904b1c4c2f192890b16160ca08856f0d2a1aa44128b26a88b1c3484187132886136c0749439142a174c11d91750f3e1e044058251070e079404494450cd62c84a23c5e3251250442b78ac50bda183aa22c43322ea1e7c84287a70f3a19d426d94318476174c3c0825103ca1b1414e833b24660d4c59383010d161e2c590852d28762b8c24e86b70ade50c2a21c2871429507e297941ea1071c4c5944825958a12e4571843709c2420c8be84848fbf007400f88248f231f7c3c85441848e090c010543f87aa44baa1ec687178550ee362829d22ea1a1c64c46998d320b5aa1cc713153d50de1a68ea6a863175c39d87812862094ca1ac36d01120fb2a19c09f019950c62eb854286330cec18c481f8be2207aa17c01f06e608b2a16c5ab063950ae1bb83ec829717940a5542986a23b0aa13c0bd1f05509605e879aa847139ca10c147099d4b3627393d09a474b3496445e78bce17b453584f10152348aa0fc683178550762fe868f0acd506e39592b2a8330f0c2585417850e0d5aa0ac243040e) (ReplayFast.packedGroup 6 0x28861e18a20951f17dc4ba4a879f2a45547964a7f876a0e5a539c68d0d6d25d62ed897494cb032c149429b951e0a6c26c8a86944317cc8f749cb8bba1c4433891ba8a47140c830429b939644b45108a950a4629cc83194cf15322a3c2f286710e0e4ba437086fd14fe1314281829a9443272c831912d151e17942918a730ce21c4437091bd098a29fc861883114ca168487c8a990a0644ea14dd0c314c9035e06b829b078e0f24aa049cb90522a3c2f28a21098a131c53f8147291a487425f8a990c9229944e586e10be61c4454a841d21d528862918a73092610c43ff87d9151e1794510845506da137c54b8a7f0a220fac1df83cb10622994888841d10c22a548da8a990ce21c2254bca8f09be17941e783ea94432a3c337814b14412a3e54b8a8f229e2124ab34a8f951e1334543514fa29e2a642918a730cfe44b483191b50dda29942d08831287e29fa967c41d0ba2144442586d8a29f2a5c9678a952276453c2ec89caa59f17448a792cb86921a24965514f951e2a1c2918a730a0613f45328a7f099210d49674a8f951e03a4547951715312a3e2918a730cfe508c9038a7e8a4747d4547954f150e1a3424e852327c61c548a751f58a46553c5438a972aae1754a358a992ac61b44aaa45238ce25544aa78a8723ea17742915551aa9e1c4c543554faac651ac54c954f2aa229fca3a911110c25562aa8d551294a2a5aaa8d56328d62a64aa89569109244b4831909514fe52f621b84f729795546aa984c92aa155a626695678cce47344e55565852e19bc41b556394ca558627f81e6aabf44ac8e4885aaabb04bc03883b50821556e0f290e6aab31a043764523a7c613b426e8713093a148a9f1ca972aae199ca358a99152a553c19f93e2aaaf132caaad16514fd554e26284c9027e29faaa7d54f152a17aca358a98aaa3051c53f554fa8d62a642f98a652a9b02a427f8da6aa971a2438255498ce21b82aa3c3b9006200f40629170aa8b1a9c2378660902f02bc96988171a01550e7c78dc5089e3dd27d4c34f1f51524641e84d729215506005876102710ca61228145065154fe2ef848d0cba45b4a5154eda47207a4a76884eaa7b17e48a1521f848a487aa9dc1e5049d54e621a90a6a937526c42445458a8a2e2490a5537833209e2a9ac5df0c4d514ea299174aa6710d42cc5531a1ce08842b3552fa0f21c7c8ab859d0da552ee32e94baa9371b0ca4d54a38d9a528a90cc3ab243150be2f1942e802f015c00b552d8cfe5402920c6cb2481157e33e855e8e031a4438055218bbe521aa1fc4fb287d495e2eb9256907b135c199814d0656192ca90883c8d3b175c92b81e90d3916b691985ac978711541b691c48b2f10cc265923b0db2165c2cd8bc30fea41a2a39c68f28e554ae1f883ed25420f349bc9142aa5317ec8a15527a21620c2233c03b006e119aa92c5e128dd548e3928316aa4316d4374551f901654762f6841d0c19546e03d8db689d71c3c2755519a25a51d2938c10b24e144e60a381b489d713ac89c527181a249c2a8bc4f30df947e68fc86d4946b052c51a55038d26540a372d07922161b9299ec19d267954562fc8412aa27107430855118bd61832210c42107f9494601c803705fd1b9692884b28cf319e4372550f8d8a08ec2e9881ca9ab0a7436284c708665352a86c4f10a4d4b7e96f9500aa1700fc01e81b4aa0b181ca82550987621caaa83d16310c61e84888843521da16842595505815209e2a81c391091d53f611d94fcaa0317cc87654ff853a4f9e1a093e6a9fb17ac97154fb8d2618042b354f98bea15a2a7bc4db0a4d0a7e299829f0e5d53d60488143030919ee2f1867b210e0dcc2a981f1108610ec15480f50282041407554f381220f441f845c78b8e09eaa78c5e3220a53c4010411f823e041aa78c37307d54b1621992c4a48314dc92052db8c024b6a2c0c5f50d2616042b254e78022539aa77c31722b21b62962c4cb17bb2f742cb859f258a1b629eac5eb27a953b63c682b8a9d7271c83f8a1ca9d3174436c54e780ae03e2529c5e514a548be296922f242953961c5836aa9c717ac2f98ab2a9c300fc01e81b2a4db49b44275241886e4902a6fc23b25c553762198431158d48ee4278849178644b491d54db84ea089c8eb54d9828e12faa6bc123020d53568b394a910ba167c5e154d384764a048ac83168f67091419987b2a94b0f3c269906e990f321ca524bdd8d7e20dc5e1885b109e2f72a68d06b21f1533e2f590f8a9531b0c376885d2952216aa66ccc92265532e14c82bea993120c1f554ab8bca52aa997c299047607a418e932f057d4a5619a9294a98f2f0c3fa84aaa143428425554c58b9209eaa61d085100d53062fd86cb0bbe5222a5fc0a90375416e82d885ca97b13549814bdd97ba1b6240fc52f103d157e2f7855ea447442c38f922323b92b3686a8acca977191c29a90bd05b952e60a3813ea0ef0cf483b54b78d221982a5ac6ef0ef512fe1ea84be8e13177438486e0897f13ec25f413f89ee04faa1ec5f3293d208638491ec85930b2433044c3a0f250f441044bb897605a426154b3805e00b417154b1a10a4b22a57c15b037552b60aa848ca957134c37454a99786442c91d54a78bf21892320c6c10c814f9e64793e6a1d7174c875548f8d8a41e4a4753d1829a4f42962d2c510914b7e83590a68c83)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc10485b90b864c8499e8cd4a987495ca6192c8ab630cd463c55af8b7216c431286ab0c4d56b62e085b107dd331e6638b86ab572ccc5e5824d178956a645788ab0291569e30f8c56ab4b1974323833702da0b82ad1c0eb235e024487f55a1865a0cdaacfcc2717e6093459c4c138a6e14e423b839697e32fc42a08c12a233446442b4325864a0cda160c84f0f1a214439d81e917fe152c22782c0ab3b0524195559b8b7216c431055998b7216c431253fda7fa2c82acbc1e91429054629d853902a12afe2f485ed157d30b614c82b896eb2dd42278c2ca6674ccc666559580c6016c327865b0cba1954323816f02ba46ba5a4cc07187a09345a4418f8c9e196c32e86550c8e06540c791ae8b2714d429b806900ce164aac9c5c12b2316c41f5558f8bd24bba8a5c069052505460a8914aa8cb14d429b9464ab1b0934047531da63a2fa2ac5c60b18795626327864723ea1acaa91c6b30d6e127438b4c2b98562f42a8fc5350a764f6a9a3cbe9268e2f2aa7cc1e91425503611d829906a20d34a919132a807193c32386b2a76f03a49a7ca530e2d4c0e14c866d047607a489991a10571324e601854119254af62e085b107e144f635a83bd227949b6070934ea3eb03a438b46d18ba21b422afd14d2202157a86ad0d5183146ee33e92dea08f19f48354ef59dea411c287903aa12b42547ca50a3898e3c1a84ad00b069e3bd2830c6a71db540de286850b206d40be93686d89e970b44188468f8b1e164403845118d1e144426c88da8d1f144446d849d007a010c347841111a223b44698f4b11ae40bc46f5041a07235fc1fc9028a05f144446d870d29fe23d27a5c5112846236a46fd03f205e0fe46c245118a0e015c02d84a70d1e144447688df09be1a3c020803f209a3d2c72486ad05e23efa46fc4c511be131c46b48df886e4c0a400c043007e237a288c68f008600fc28888d71002237e21b93b69003141c40945818d2210dcac145118d1e010c01e851108222342288c4c90d1e010c24883c31002144420e88e5227623d42f991ef0da2234c2ea88df0b024102400c3c3008600fc40087ff2216418c8538831212a10bc46988f50d22123a820c29b144319f4903481380b6015c25348098bf2010c01e87098796104a347c70911a21a3c02b805b09fe129a384c70911da199c40447098d8e1c2433985350d1e236c02b805b0922129c2398edb102628842888801221651d427b88d694431784339801300b2131437086e90d520cd40fa90e6902719cc009841d11ca162438890e70d6618a485182c3279520263478809099a236a404c4910d1e236c384853d00ae010c020805b0daa212442990630e42144c28880bd083a23942c494f9094e0a6c830914d11ae13d447a470991be1c244768a210082203414d90410e16199434788db2806177c2b78809102612e446984f52ae2235a404c5d50cca202438f8543242a0db426284c907d60f3c46b50418baa1a3c46d88f5229a216c38f92bc9443237c38488ed0d1e236c021804111ca288447a9041281a0a6a820c5d5229a15c4a8f885e94431a3c46d88e50e1223b446f85d50bfa0a6c2b8951d10561c7c42b470991be1a3c46d805900b6288447a85fd05361c1c38488e50b2610742b890408e1319c426f87089443237c8f0868f1442236c021804109ee235c354906b278e19f48fa4a2191b6010c02088d3236a1aa4388869710be15ac472880b0536173c8dd468f8d1e139c46b468f9442146c28b95888bfb17f4347944eab13132c47691c18ce24702510ca2109e22342510c4f309da139c47a88d31442235aac3c58527815616340833f1975560e01f8043091d501e486890900412f7614b8bdc8133471c04c470582aa501c329865f0e09512e039944aab030d3c7e7539780864e5a612c3c310623094abf550790b641e43d9c33d25910bee14b866f06060bea372c3430f650c7e21a95070dca0c7c42d85a321d94a3e1e5928e8da718cc369557f8d064372a28c6750d9617041ed9450a7eb05bc171520f886219fc3204c8da59241eca9644198866483a1ebc3d7014e1062426c5d327e918f631d862f0c6a18f4426479984760cf43cc957f0c663232abfd0ed0c5a1e62abec34127c155ee2e886d2aaf321843d08638aaab444443087fb22c65552124c2ab04920cb286ec5f121b948ae36e922b0c1d1db633f92fa8c7f1e3460d46378abe1db420146318c7e18dc31893e6aaef19d4017802d05c141d60a29074a80717dc8a14705a8061c12abac36d2add55ce2ea8b9f2ad155beab783eaaae317549f1556f82fa0fbaab6c5c907d555ae7ba85411e1555a62659214aacf0cf4902543d867e50f2a64c5df079602a4a6493bca41344b4904506ba8ea41ac37655638716103aaabc33f1045555619e8638a4e7124c9395553867e446c14d525b899641a4888925a8c7344ac37885a30c71554627e9468aa8310c4aa0521d828e4872aa7d16310c644a2aa0c49308a93266360829d19324262a6ac68129a953fe33f9206a7c710cc26592f6a137107495e884b21354be614e9232a4472b3495e51bd88664be28ddc5712a39460e34094fea29f174495e461b8c36172a841c4cb24454186219884f10921f6c8968455214e41a41d38429078e420a796d1830e892a662ef94a2952f0cf48768a95a1c23062376c5f30dd9) (ReplayFast.packedGroup 6 0x6940cc80a5035606c4989931d004203ac07487170d521a3c5f280f3149914fe14f8537215614fcad2931c98930a7cac44c3d96ea170c2dc8c890cba0a7c5f98c04984f16e419585b10ade309c07486250e2d308e9168d00980b19746024bf3aaee23325cbc0a521fd2dd6195829f0a6a14ec1588b75164207ec5b18a1496eb2dd43278c23053e191c5f986b7052e0c0c6248b9710ae213c3c6931927ae312a5cbc535172d309e14f9402984715bc5bacc0f06862dd260bc02d0a7614e404080db0041303e2dc85c304ee14fc6424bf386262dd6158832b066e0522311c23b29dd0cae0a4833502920a7c1958c490c462dd45f987110b62191c370817526252fce29a8a090a6e283c14f853b03f62fcc2dc85c3264215c462a853f04f2315c14f86df0d521c4c6278a01033231425bac535141214dc507829f0a7607ec5f98b75264215c42c98c5496eb0a7cad3829f0c9e1c448a446238a6a0a7c29d81fb06562dd4624814916c6305c61186230502303a311c5b90b621c443114c238a6a26144c1853b03f60a7c2dc865b0b86197429c853f1846567c13c807f02ee059401081ab01d5308e14f95a6982f14d414f853b03f62fcc990829f18920a1c29a8c0f9a462e5e1a18a9296eb0cac14f8b750e22315a5bac535053e29444df853714ae296c2b8828718aa309c2c9c593274d0cae0a4853709be0cac1818a56865716c432386e10a6a0c0c199832a8a7f14dc29d845b844e08220a4cb7518ba14fc0a48c170c8e16c4371829f0b72170c32e853506560b74a5d951f2a6e30aa195ca27137e29448ba87110f3e296c40592e082930a7c622845b02920c0c195453f853e311422d853f172e466c9754b97853e0524622845b0657233497541498cba170c1958c4508b655dc0a4453f982e14fc5cb829f0a6a06840ca81ab176630ac5e88b5900f6097c0578c0f012e1cfc3b88c2314a229745138c8b0cca2fdca2981ea98471974610c5350a76191c9ed82dc8a7f305c14f8c450cba14d429b853b0c8e0bc460782092156089c16e8bf718f226fc5288a5d144e14fca294c17853e0c0c622445b807e010422d4bfb89b61c5a5bac537053e197429a853b0c8e311462e830314ae0b748558c0f05e22e5c0ca93db18552d8e18181e917e5116e5cb82f1181d0a7e663829f08b6193c32393d70d61116e074845a965b01b4037831088b7116c5ba848580da01bc0a5831088b7331c221853708b62c9c14f8b7507662e3459693d716c60e743048b151356307462c864f0cb6124c571848b090a305c0cb8b84971b2fec64d4b85970a2f625bad327053d2cb6594871716ea336222dc29f27ae331c8bc829f0a6a120c22d457f8afe0ec41d78caa8aff2e34661445b8e2e116c5968281045e0a7c1808c210afe0c42610c5370a6a2c6c2e1911906720cec921829a965b331cacc445b8e2e110c6638b63165a116c5fd83a3007618242218cc7183a316414f85b90b8219742d886470c4a08bc993806d06220fc460b90ad1709305e08d850f017a25a48c3445b8b7216c46638717053e189411784430c122fec993806d0622135426283a30076307462c836d0cba14d4323845b170a05d49fa445b8a1e02f44b4845a97f732d42ad8c16970b2f1c2ad8be8965b1c5c3048b2d053e00c464d8b8509aa0a7c9938c9b0a6a00c45968b8507ca2cfc05c84c5183a2fec0138443182a00e46638ca5076231641b6845b0a1e2f6465081970336565222dc66716122bb4216921508661f4c427872b0fb6045c22d4b85993e14240a89192965b0a7c40cc05b264d15fe0369326889b14ec29a81f6888714dc29d930e853f0a7c1cac5c10b6255ba14fccc70c9e191c61086b1184607e41ca871118422e1430485350a6e31841d58b2d17ee31b410c8541088611342238b1b164215fc36a86851032213c424876f24660a7c14b81ee98473084ace4c1d8a6a14ec60e4c218d5a0e54663959a970b331c66c86ad170a308a602c14909192e166638c79198e32546618b85044a308401c822f187208ac602820b07520b44867816d02ee2e9c5f48b47022202ecac64c23998e308c0948f4b18f1308e6638c22872b14ec29a8c1d07292dd629a853727f90e563238395276e0e545ba86df23e9308e64a8cc3170b113c5c24b75872a331c3568b75192a330c2238ccc96eb0e543568c230b8216c4a32828707e64f640bb8b7498470e54663853518461c5c61e8c052b624c8261ecc23162614d458f89a5134230f464984c702a22bfa61ec39518461c5c32386df14a5308e0748395987a14dc29d822f0412331c2e085350a72336464b8c07184615048bc8b1b0ab6329c8f58395264644ba61eccc70a6a336464b8c07187a150458f82871411331e11986af0d5633548a9931f2622164c5af8311198e0b4cad6865d0c8e05e4856852aab3b31b463094f9889e2de25bacb751869331e8a9931f0b2608cc9888b5f0d5e1aac6635321963e53e452d52eb8b861974ace51538d561abc975864f0b72170432d8537007e00f402189970826122c48d915312654bae97585350d561abc29c9379198d4bae975858f04660a4486052eb8d5616e4a9a4cd58d5615bc29a8cd512d625bc58492eb26421a3c1878a4d0dea2802990c5b90b620a4431352eb99aa164c1198b130d56280414992ea99ab1aac35785370a76)) (q (ReplayFast.packedGroup 6 0x149629a8caf18064ccc93142e38a6e2fac5678ba1193d0b0632785b928cd03ce04581bf0a4a0b0427980f2858330f43e99327011631848bc8713265214dc17182c10e2a2c8c8a585350a6e2c644c68a0d050e30e461a8c33185e15e408d8819817a4a7495942c1987a45e401e932705c61c54034803102a21f4c29a853705260b045778a03162e0a1c2658c368583199461e803d264e01a43e98c9518c245e41718715052614d4924803102a20c0422685370d7a27c457b9211224a0ce419e82c1053649a451e46bd8cca022c9949571099655cc6578cbd193e300c61b93330236009c10c86bc85c745e48a6885b0e3e0b8c38a8535249249fa171c08b037e149464a8c3d22f2453442f880b0e761f4c01e8713006211342e0865b0cba16c429d85390c8e20641f894f30042227407a82e302ca06b4075489d8e2a227452c92e113792276336905f204e284240cd14d10be202c2f78c3d0fa64c9c389806918c21c5429a8b1d140e0a4c8818287185e156c2218c0a8fa701bc9934655807631845ad45c3804e008c59a448b811607aea248d00831f02f49a44117804a009c5b9408f977e32d45d3942519864d44652408b987a022c0478117031e05ac95e418f8062313495e4117811630f4047816f007a00c429d8539171a0294010408f8116063c61e8a2d103200c4327865b0cba19543238bfd16b205c48d7819716c9022e0c78c3d0a6a14e45a7937917d230745e28219004e00f401885370a762f6c1d7808f27ae2f7c08b8bcb268e314405f808b0ee24f145c580d921fe01fcad5930f178e07ac15890ce811702fc60b8bab0e6e1f4c045848b17c5022e1f2808b1665122e9eb8bdf0a1210b208bd3d70c9e191c35b808f007a14e429d803117b6045c05c8b3300fe008406c8b8b27ae2f7c1f28be30a1209840628c170c9e196c2e1865d0a6e08bc86083b317b22e14245845f159e149427981b101e62f4c196833d0535045e60e8261178e023c60b803d006214ec29c8117166601fc01080d91139045e5e3803917562fa45ed83af178a08640138075198a4f5c5ef811d02222f345c590cf05a22f42047cbe917b60ebc5b88c71166602e40478c65022a045c5e6954717bd319660e8bc504c22f1c01c8be90432009c018872722f631949b68baa98cb09845e3803d24da22765c582f504c62f4a047cbdb18e22ccc05c8b7117d20ebc60e8bc50432009c01e80310b7216c49a386252b562274632926d1716042c0474c65913a2ccc5b88bab26821cdc395811718c931c61f293d717c62dc42258bde98cb4f5c5ef4c518c9e191c24886b6983b307464b4c4d8a7614e401e807f0042196c32e8193031a03aa5c6c03d0cb619745fe819301d5063e61e818f171a30f4993853707ee4334628805b012a30f451680310c9e196c32e86550c8e2ff40cb95a297ff32d41fc8ca4971b14dc1fb90cd17b20fe45ed418f987a14d40c78b8d09062f625fec14126952e3661e85350a724de46308b8d02e231925c6cc61194a2aac1d780b318e12aae29a84831935063e61e8aab17b6063c516c16b02de4af20c7c3bb196a0e941bc85b9012a170c0c78a2d0b2609fa516c0950b72170c13d418f96fa17042dc80950826197429b8647194e097c5c6818f189a547c5fe82e1056a28b20c7c537120e2df4018812d077232ac2258bff031d329e0128cb5006a0254619933f043a4f5c65581170e561cdc2258caf07ca4dd45a04c97a7ae325632786470d6d2aae61e8aab192a2f8c05983e51d162cca64acaab192a30f25d0ccbd08be2e8264ac3a101662ffc638d2bd02ba05d40b793d70a6a14e4993937900de31c49ef8b3098e3009401a85350a7607dc5d98b3d18da31e45fb807b011a045c10c8c0897ff05cc0b88c70955730f42628aab17fe4af40ac816b16de4c9c1dc844b17712ffe5d58bff098a4af25ffc16517a12aae64a84cd192a1424262865b0b8204d426083790b72025420985350a76325c5558aaf0296274c51481fb03d24f5c5ff4c97898e32561d080b3084e1f3c3f993929927175433290da990b3364ac58cb898c314d42414c5d8bde4bea62ad0891075314665883f91941304e1da8c12989f17042d883f298974cc49ba4beb97d62c342638af8982f00f460b4c49815e3402045c24d00ea02dc0454c3d872a31825cbc0d3172d002695a855b00120e02613c45d1075303e0569376980b02f40e24bf38072084c3934be581a246c25cbc11301e12d8e3368669140d1ebe3d7911a853f4d4c62240f396c603cc19c85b90b8614dc14f90ab18090a7e14f865d0c8e0b84abb80f3067216e42e18be50082164c5cb827a97cb0a7c32e864705c255dc07983390b72170c13f803d172f03d45cb4b6397ca0a7c32e8b6317e60cac5134b638a7614d40fd8be5181e170c32e80f306720cb414f8c2716c656a2613c53513060caa607c29f0a6a2a4c5b189ce980b547c13b4be5867603ca0a4c64f0c8e1acc35a812b0d1d03ce0798149053e193c29a85390c8e1acc9bc839496eb193c29a85370c8e44f435945938a6e14ec11182088657301402085b90b860d0c8b78c0481e703cc1958b750b2631225bac715029203cc195829f0c9e191c38b861f0d6e4f5c1ca453f8cca514a079c32b02920a7c2dc865b0b86197429d853919122dd45f98c27181e30f429f8279013e) (ReplayFast.packedGroup 6 0xc42a8883c90d317ac881483d805a0cfc2ec907f0cd2213c86d879712e656140ff880c903300c44be855113351fc6018888d0aa2226a006c00d006216dc122891911b91f4e2f591030f8f43cc9fb47799136203444a46bd8bca00ac01883cf09a60fca2a2c1e90a8913ce2968bf88913174436b402d89121a24a358349276651fca3484f32aa21c0c383802d126a23fc4ae89630207199c2e893e2805b00b401580310d7a23ec48888f7121210cc26391c90cce453c2e8849323be20ac428884f1092488c0df87810fb644b409a8455095605fc2d583bf0b4255bc2f188771206040c96e46bd805e00c435e89411336199cab891bd12ee173492646bd883a1af44a3892b098e51d424987f08d7b199c2e893e32136247231bc5d121351226244837d130618dc46686bd129e22ac0f487791156017401780610e261c44149896b1342137c14390a28ef30df44c188cd00ba00bc03081e90e9a268414982871e151d362ee84df0a6d1af62448637119a00b401584d70d7a051c0c046bd86fa260c26b88ab03d2017c016802f0062018c0e5896b294a24c425384931b723c942288f2a8cab091441e44898c6e23344d48655130612244a7802b006213541f644899156176435f866f005600c421984cb0db22144424873b225a495c2b786bd12d651d448b95210912496449882970d0e48ba35ec02b00624fea32ac8cd115619bc01780310aa219cc2aa89a10ade160cac789948c6f052c4d486671156514c8c488f086630cc456d46238cce54ca2e1ce57089e365a2bfc37b21b1158e46e837d11d115862ec86228abf01cc056927926ed14de38895488a4b056c9a74489934215c44ca4485a99a495a226c6730bc6155a1c7c5e3071d110e1498274871f19cca37437d8cee54921b4c041007a17242de827e84e30d7c02987c7250e0df2042c0391c2209c48558e09006a34c41308e1d010a0da41268ce91c560f9c0be81771c7239242288d9286d309c401a8d310072384413780850b5e225c1b4954b11590da601c803b0abd09c604285df255600e470885611c9a00d4698826f255238d41308e1d08860cfc4d14085806a34c404f80351a6200e470892ab174a2e8c135826104de09c404284071c3a38d42e593571c9a110c31292ab06d20efc019886912160e3c2269055040e4aa401089a30682238c0a7c14f055a1232226c035007200ec1c4946b1312268c2f88636871f21a41b4803322fa0e4c2b18205040e4aa40388489071e268c0978341036e053c47144438c1639121ddc74d04ad0c7e2e0800106da5642160c00106da15045f8931b05e22e3a0fcc00106da56b2026c04f009a1ff42bd418f8d020a7418f41178ef24ad2047c35f06f9022e1d0872c80d30e943964001987a4f5c61e83bb0002082c64a85350a7607dc2218c58800330f4047857f011600046558cc3017a045c0c783e5264e2d0c0b1806900de2ee49b687390fae10b4304860b052630d20c7c00103f2327408b808b195602f4661934316fe009494e8536822f30f429a8483192a0c04226811700022d0c0458cab017a15fc292818f17724d149b6418f811e022c0b4933a8003022c00081c30116000464a857f03f21494242811b05820094393917b187a023c045850f197e046c1f28b41031e4dd40d38b5c8583022c000850f192a30f4047857f03f2149408d830107ca0b0408b8b4109174e843934001987a023c045848b011e30f42bf8c95090a07e400085250116046c18086550d7a045c2e1872700a645ec3eb936d0fa62dec0b18bb48fa71f4c99382c102c601a4037842d0c12182c1498bae8fa72df45b783f9169a069c5c045c38a4a022c08d8301022e014c3eb85c28d7b0f9461e46558afe32540fc85250116046c012872b0a6f1da429b45c396822cfc21683f90c12182c5978b37018a08bc1494537838a022a000c5250116046c1808c3d00624c9c02d83e5266e045c393805322f61f5c2138c9b16824db45db808d26ea00045ae845f24da2e6a08bc025004e008c08b8b308a4b110c079448b87ca4cda242cc3d0a6a120c0458cb5017a4cd408d857f194a00ec2268b4700464e12226cc3d07ca023a171c60905250b065be8163176d07e66308c3c831f022c61e80b5269a2aac03a802326fd05461198b5e822f2cd40fc8b38811f30f429a853926f2022c61e93290afe1f4c226808f031e0b0408b8b6116a6195408d80270432014c3eb8b5d0fa64c9c03483b3085a109c304829302a1045e0458c3d006216c429d8539022e046c9a1810d173a036401f94f30041045e160808b187a1f4c226808f031e15fc99480310916045c62c821900822ff45d64117987a1f4c2268117006a022c9949384822f009c08b85c302be2eb2160c08b011e063c61e932916d2330c08d81c50eca1fcc993809b07662ffa0a8c60b16aa0fe4617408f987a00c401e808f21fe01fc95e40f3807600e460a408f987a318499380f3011e05040459329192a45e43e9844d02a256bc1308c59058203649a18117035a32c4650881919a10b0632d865d01d603d45964151890a1c5a047cc3d18c24af4160803d0a7214ec018807f0042022c8bc932901e61c2c383932700d205443e9844d0cb6197429a81ad17fa140404780eb01ea0a4c17185250a6e15c457284cb160d14de04593290a6a2c1457486bd1621))) (q (q (ReplayFast.packedGroup 6 0x22fc14c8027004a10cc33794390f220afa5c6c0230052009468981771bc52e2601380290cda152a5c2cb7b131a0ccc0148893170222fc219866f28721f7439d905f12e219dc5294b8196f6052c4c64b7f886650e25bec2bf234209525bdcb7b117e224c2ec8023004e4a04428878104aa08dc11d907505352dee3338893004e009483f884f0f1a0a5c15f4b739712009c01486650a952dc606a81388f931d2c49841498d060dec2f883c3086a1f241fe400d801a05225b7c00d17f90cae006832a8d1f00343474b69801a51425b2c00d27a52d86006939696bf0034a9f4b5d801a55725acc00d292119ee006867a96ab0034a784b53801a51025a7c00d29812d36006948896930034a2b4843801a210a090c00d02412d1e00693b0855300341544b43801a45c225ac00d096910ee006843a968300348d64b3f801a46a2251c00d09452ce60069180825b00340964b37801a416259ac00d223d2cce00691049663003487f4b2f801a42ca010c00d004101c60068070963342ac13c4b178e2a54a2138c39f04e10936683824d1e352bbe36494b695b716742d19216959f1a34aa245978d7e165a045c03b011510663618418955719acab84a2d8cd253b24f8c66727c526a633391bc9343175c9f447c580761f12446d3d711190f5e27f83d693371b3490f49958cd230b24c7c3412af126261e5932a9307199c8414931821624c2047c39f011d13be1da84ee8e0b0d1c38245818872539216fc67505bd0b7633a82dc810b00dc04244f589ea1602321c6450c8e192432182d692fb177ca9549778cce4b124b9c6c3247525ae121936a92c74c9c85a44218bda10824aec66d265d254e2e992dc929f02eca134947a88e50da4a0c33f27e124e6266920a8e1f1c3ca8b4935801a0ef4118918092630344078492b86ce4de2045c0bd01152476762834d1f41245e38f907905324a5c2ce8316922319fc9f3490b8bca42da484c67121e11ba633886e892071a4ca2748ff808600f447848fb866635b247bc4c7099a252a478c3cb277923a62a889a491c716bc2da841291bb13344b748cd85263222464d1ed0d524712461c45f1af5230671e83f91c8922e62848ee485c319d417048b18be610d41e192df08c614241fe48ab8bbe2302451c3cb26b51f161d288188917008c24541eb815e07aa003c7410f8a001a44dc22502520b1c1884897874e00a405e81190e4d225609580f90cea105c1dc86af0d3e4f241b382d6911b04ac1dc84a70d4e1a7c357938f05ae105c21c93c8910f04bc28e84a70d3e4e3c23582d6910302a4303834323c90f5e00686070d260e442b6935f07ae081c88f843b020a123a43dcff51ace0fe47fd4877816a4db2438c3a7075e404a34ec02500463382242c66d0476121434e834b29851966006865922da44c2436c83d1d9e0d2c75b483d86a23ea240cc02724cd1fc608880fc8fc3166c36b4779848a09da35ec00d00e245c411886b28beb1804a0482210f1517262ed85892511158e006803f234514de05983f9013513be23b8b6d003a0e5a26ec6670996473c8ee444d8b920fba1f9c6890e1a13ba1c7c66d24950df63f081c48663177433887110dc5017e2fa958680630a5c279402da2824384a74402b90be202ca88400d8056003401680310cd6199c02f856306620a9440c95770602018a02fc02d067e537c9f885eb0be617bc4148819107a1794481897712e61c442c28bee806300ac006837d052a0a94018805f005a23a419f94df241e17ac2f985ef1256266c48890d7131d0df6015805f001a19d401694b30d020cfc8c4833511d208ec64894df053a32642f7920f0866263c4959241128d018e19f828722ee4fda02fd2111092418caab802c805f1a04903402b805a0cfc01588a30cce4f543f8889b005e324c2fd8881112a55c4a7f958710ee0e4443d402f801a00b401588a30cce460c84f8870805700b400686810d9e0df4198888d10e214b4335829d0056017c44d93f710b60e0c35e8880805700341988871071e0df4446866b005a535426e8886801b00b4360800d0a5a19ac017802b00c621b44518681067e0a5c26b888108660e0c17d885b03fe4fdc88d8778871f135c4404063801a00bc01584c5242a213c3cb884920c6018c01693f71135018e016860910da0cfcac28c9303fe1de2030c5eb0c1d017e451805d8bba14da017c02f001a07a4335802d067e306c41190630f1100be01788c90063137c015c02b00620fb2017c00d0bae19ac016802b006200bc4618681067e48142f99521116100be33592111092418c9fb802c801b00b40178031001a22e41be85510ce6155446488c30ade21b433385eb25dd0036006838f11190036016844d001a0df49f68818801b00b402e882b20f21ecc226897d0ce2237400689530e26470a006c44d12fa00b402e882b20f21ecc46e800d0caa24e2006c44d12fa0174415910b112e237400685e507e50176226802d00be01740308063107a25f42f286c70d7a136449d8953112e237400683f3222221848a68973216e240c44ec68120d50fce02f806300c2017435e893b09b2254c26384330d8e00ac017803128ea491c2558903026a0efc303952122a20fcc2e582930dbe2d2244bc02d0cde535241ec02d005e00c41be86730aaa20642b78868889b00bc018844d107a00b49f68976907b) (ReplayFast.packedGroup 6 0xa9c0fb440188321fd2090c401140a275c4dc8a03140e2d8c27c8a09230627244eb89b9067e2d644f7812113f22a544114b59852e13e45048891867e1a044bb412191220482501c4010e9a28124ebd26909f228244e4874d140e260e33391828803100450384f914121a0419f90ef10b61c7c94c89b913ae2724a4a832713de04d44c149d78cce54ba200c4d909f22824340833f21de218c391885b20f221743cb85eb13f210044e489d713720ffc463830324ba42641aa8241021a20846db49d793f227244eb814b140d275e27c8a090d0217ac54b440193f213e45048681067e43bc42d871f0802052c8a78a06880313e45048681067e43bc42e879713725614181840103fe27e427c8a09067e2da44eb841d1f45100627c8a090d020cfc877885d0f2e26e4ac281ff13f2217c3e585eb0c122d64355824516d2275c20e8ffd23b607fc13a8277012a1804200855b14052d6627c8a090d020cfc877885d0f2e26e4ac281ff16b22da612293b496b327e427c8a09067e43f44eb44f98a8e13e44fc86eb01d113e62a392cb0e0e1c2c5038a0528d6278c5ac89ef09f218dc4eb4b59a8d6278c2a38707140e1c2c92492cb086a4b4428189d6911f10cc17d488b952a555a25fc71f18310ffe33f86f110c61c8c42d907910be2d6414c91d3122e27bc6478317140e168c2d5874d140a12fc1ab835506160a2c445888f07fe50fc4eb44bf826a202c445888f0382070c26b84bf13ae107430883ff90161f2c20e951d05120ffc1fe83a518452d6619e867f0de2216c38f90792216131c41885ab0b361b5c503814b13722d2e14c831696930f645b4484b8a2a212c36b4a8fa75255f24cdc01f003611024ccc0650621121614c8484932715c492b498d867e261e340829d1282323c42486d692f719bc14c920e92e30a4405188e30c4d25360f282e0927b06e40de81c7020d24a6340833f17b9243e2f784ea91ab0a6427948c7867a43b483d91d2859f0b3c0fa48b1867e4614aab48a98b42167ca63487f81aa04ea43ac5350ce61982435c80f0de244ac888925e90cb04ac9b94861815a312a423c4c7248d1f3640787e90f9a0dec45848218d02203c88886c1098e10cc25585a10b4a43b4ab2885a901f218441148058d16160c3f6c6730d651faeaba80008f4708ec2f58287296a0e1a376d0890f45198e11882231695177633681e9281a4c0c616834f29621e222a5c09116a915261e6836a89cb1a5c3c8424b8bc61b342e5824b285e0082179c6690bb9073e0e784e5056e28842a582f307e615222a5c3c30cce132c21990a116fd0bce17988748a930bcc45444eb867a43b442d90790e3e1b54319884689cb073c15b94230cce139446a84eb22ba21fa275c94d01d2469a272c66710fe008c01385d9047648449f2825488b317545b9921485e7199c2658b7f23fe20ba15ec029171a3f4a0e7c4d9039e0af44cc871511420bcc4bd85db0b121faa179c027005219ac2eb854b101e116215ec49d0922228449482b70d060af4487837b081a0bcc3bf440d850e008c013824e85e71f9486c42bd850e008c01382bd10be1e0412741cf856e073c01482bd10be216c39d82f3133210344bd83cb0bc641e40148001114245d44cd88e6881b19ac81342f3804e00a438a840d0bf225ec33585490ade450a15ec3f3229a269a0e7c2b7121e21940e784eb12520bcc4bd857113321c54331878f10be0af48da88c7134e19d427246638cd6009c014873b0a96175c45042f38ce60bcc8da89a701d2139634486b085e710c41bd868310be217442d91610f1a1f94885907921ba0af446388a122ea239c152846908c60bcc2728449295a54e44a245478d124eca272c4310d0614bca0f83830d82251427289a6857b009c0128303052e19bc15e44eb90ca0adc487854713321c5427586b90fda269c18086630cea19f44638027004a0cfc14b82bd0f12418ca80454790ca0adc48785f110d614bc2b8897b0ce61fb438689a70d8219f4376885f10b6442c8b2894508660f0c25981352aca231c5a488a12a1e239a0e7c865121e0adc0138029039e2664410897b0b9e20142a34821856e243c43281cf133217c4339893d0e1a269c33e88210dd924f60e789990fda1ac449486890972269c86f885d27ed073e38a81cf12f619cc54787ed134e22fc49441cf900a073a432c86512f615bc48782b7127a20164039063100a12e4494868528d61bb44d3493d8ade073e01380290cd615220e6c1cd039e01c2432c56f0b1221944cc48bf897244048da486590ca269c449c70d2a2d219615b890f0be24fdc410c85f1016440c450479181be5012206c589081919e63f28431289a0bcc234445980520094248849d08b210c449445dd804e0094a6542b790ca1e4449e8b7b131a2d6414d84d7004e19e44c982b7117e4a542ee8893130e08ec4a985eb296919e633c88bf056f0c0c15b467996f626343c8893d09ae20843838678856f2dec4c68791127a135c4108d6d12e221945ac829b004e00a40128299056e1e3c39d905f112520864328791127a2dec4c68b590536135c0138029004a0cd445f8893053208ec4ab899306060adc3c7873b0f02417c4a989711042261a4abc23b0532008c01380250f660cf43cf879d0f021e3412a82bf0c5a323a3c8cb7b131a1e4426384d912ad1e465c2829b1702)) (q (ReplayFast.packedGroup 6 0x362611881dc957f17ac55f4d799e063d3415a8dbc9acf18148eb4c2f985e38626a3c1fb05aa21d269ecf591c2934be7108f9b05ea3cd2696cf191fba15047e84b5d80de016c5ae819926c1348666e92e69a270eac1d2901099bb33747ce4cdb99b6494a668c34b19a133de08981191b9933c69738cf11865336e3058cda99e30d441a78fa298eb31d46d14ced9f3a374415a8f1899d33eec79482b51bd1308e15a8fb6982f308c60b4ce3807600e401a8d469957322c11492010cc130de0fa928d195502de61b80b699c340941cf901899bb0d347e44ba580762e925e5cbcb1b16043c6d04c1f983e336e1a783511f4d1f7e66d87de941332945044cdb821a0464709860b1c4d30de05d8c36816f30dc05f80b719e1336601280270046338a669ccd32079335e1a88fb899ab077c1574cd38a1a412a668cecd0c163b22438c3a110e133366d48ed308a23b8a665cccb1f4638c41788f409997332c71182eb1c1d332e17682f51e6d331e17682f51d25331601280291bc12cc62db956c8fbf043408c8e2281d703ac59845398a721f7a661c2871379330605e8037021a4e6c9c14cbf9bee182c7024cbd9d4e182c7794cb58c1650a464f4cb383be0082658c0bd038a1da43b5872b011621c264cc03719312f2605d8bc886d702f41b54ca1994236a2058c0b1179132be60e8351069e3e6a611c351069e371a5c1cc23170530560898c14816302fc0584ca5843a085410d8ca71e29312e6528c4a994733d42458e609413329c65141fb941207ec655c53b0cc1329e105930b041d32961d383af1ee5328e10b821f1e1132866cf860b1b5d327e74c860b1d6932761d28bee99373ec410c8f0e993300ec01c8e0c992f085c10f8e8e992b0104111807099133b9c1d783a126ce3b7263aceaf056a3a32638c5b7048648f2632c21904263bfa630cfbd069a3ffa5ebc0bd17ad2f2e08a8113021637e25e3cbcb178d2e0601e8b8098a702ac61a803d00e131467348c4d90ee33ea625cf8707563db261ec7170d1251f261ccd5327be33ea61bcc37016a02f467b4c3799da02e47514c35986a30dc05c80b319b530de67880ad1a7930d605a80bd015e337260bcc171b7530ce7a7834d1ec530be7a782ed1ec500261d28008985b37d47238d3327263902613c5e70e7d308e6c7850d1b21307e7aa834d1ed13076709834d1c2d305e1a68dbe90c304344304c15823204346c64c0b9f22300e2868f8497ff00f4060807097af02bc6bc4bc997ae2f246a64bfd97fa52147c54bfd8a1e142c7c14615845208bc17046138c2a16543094bf98a1a3e225f8cf571d5a0d347b54b9f8992212a42bc8570cca2e7a5f3c601289d02c60588d3c97bf388c1a88e00977f010c1d98070977b39f498a8de8974b00d46974b83977e07ac6c44b45802601c244bc743020d01a601d806881c3038408347298e8e225a2e2c5df228d15f63399086810b2e942e2857d19ae141c6598b83017a143c2868cc119960ed409581630e5205e45de84a7168a1aa4356847719a6314c43b80850232179c39b4ba58b8a335c5d28cb30a1e1ab46604ba598a62e942e28113004a15f466b8507196602f4287850d1982332c1da8c7502fa05a45a28bbd26de1cdc25386a9024a334c04285e6974b17142be845d1966143c2868cc1199611dc5d28c7501a2044c0be8169168a2f7c5de45c58b8a2f9a5f7c037004a1c743a78c27094d15f65f785c519ae1b24363850717ce32cc651850d017a332c5f186ad18a604643548cd3043e1ca42be8b678c121c5a394c02500462e0c0bc8b448afb0e8401d87290cae1ff41fc857d16ce156c1308c1e97df17145f38cb30a1e33025f4c12f26e517162e285b317d231d40b883f097d305d463a4be38d9216ec2d986c70e2e1aa43124be18b6646425efc0fd17bb1d448bd936e97b70cec5424bd9876a129a047c3f927260fd40474bd38cea0b34330420f97a62f6410e820f1e752f665e98f2f04263d525e9c211043e086c7984bcb8426087c7494bc79d2e084475a4bc5824a2d822f3c21f0bcd2efe69681771a412ee67a98fb90c163f12116c01f04592ede6a983f91efd2ed626f870723812ebe10b821b1e1509361268f5e975b42bc83d91668e4b08ec8ba872512a522a645494a886d702bc6ad407f807a01fc599836b00412eae21a91d52a712e9e24e85288da708ec2ec86d3062d196632e8658859319d41644ba383b207d23bac3f927260fd41bf40098eea1efc0044ba18a9a42f2488c12f094d22fe14c8669122116a62d4860b117d246630094088aaf14d42ab89190036076c5f04b9d892641cca674b9b9e423e9415a8dd895af181c56b4b598c0e2d6241bc37b106e1f8c86c420983be08225c7cffd1e3e15047f74b8d836606dc0548504970b143c73f4b81818a01c25bfc54d25b1030e88381bd036e030c0384b7b8ffe144a5b9c67d083127262ff89c896d30a5c34094a896c70104113807096b302a48eb4a0983b607ea503c66b0cde2942502d2a7207d280e7348e7f0c163a224fccd79181e345a4f7c19f02fd278e2db85af218d272634585832a6126e66ee85411bad13e600e801f055d0ffe14b8a2682430ffc4e4834302410ffe50183ff029626e21ffca0513f213e45048a0302420ce41ff866f13c65294a6a89ee940b1364501ca070cce13e48c18a0893af) (q (ReplayFast.packedGroup 6 0x353c6e18f831f2600d45ea8025184d377681f90511f2d34766c293df1a39371e30394c5277915ee6e084511ed90f7ea628b5284e70ebc2bd426d86da0004139826d07bd018687790f300c136566ca8e789b7b3bdc754860b1dc936ee7288e5b0c16395264fcc9f1d6136a608c810d1c493656733860b1d0935e61148ca29967010c9b2838d1965359e5848a01161e3bf45264d1fa58218425a2c5cf0ba6048216ac2d5055e08d45a24ca385b607f23a1c7431946501400e83769a2f09349a04cfd8c4623e2674c0b3017e354a1b3c1410286210c0a2833685930b241b387ec957b2af41e18af899c3174487a957a8fdb373c94187ec98cb044c0868d94977b2ef46328cf719692ef66748bbc99b304c425346ff8d12181437f4caf830e328c6574cb599624e146dd8ce0995f0fb40c283770e860074a024ca38ce6178c94480df082e1aca644d1691acd30de6a393c898674f5c1ef4be997d23e62617cdc51f2a3ab4734850d2629165e333859698470cdc0c14c0b9c9e387c3058e4697d33ccc2ad8f7e9793024c0e4818481632f240584bb98d66037c16b4ba38eba04ea5c7cd8127be346a0f0ccd5055e078413c4b5d80b21af24cdc0c90d79258e1159200912f33ec68f860b1a2d206e28693848fbf18149f547438cea0b44359469d8c1638fa2a5c54b2075196e33883350f21152e7ca860b209d14866e284511ee91136ab58f9881cf1a2407393b2881f3c9c6118de487d3031435e43dd9df63ab21ccc60b19e1039e1a483dd01ce0e646c88503297d0f7607380a90732140c36481b51b7a1044609874287a30fb495683cb0772258c1b1840e87331484281891121261a5c5ae435d85961982166c5e30aa651145d183de854f19d419b42099772302a0c4ce431f6e0bc47a34187a7ae564a073c0e70d2e51a200cc3ed00320f4491240e78a360624073886502c6057c1f640e78312146c35686a910264a94073818702d20b6c16f81431085061e28d80e70d5a4a94409820905b60b7c85d8187054e152a104c51b2126182495282930312069c37d86f902ca51ea0fbc50d2841039e28d81890df61bdc37c86a1028a424c0d38609254a0a4c40986c901ce059c5b78141089a0f7440d83e30cc207dc2e540e78a361c1c0c486a1028a0cdc84981a70c124a9414981870df21bec6ee86f90dee1b249eb881b07be039c33081f783c20aba0c4c51b0d421ab435486f90dee1bec36481890256219425391f704d6139406f81070256129c1ba90930c124a9414981f706ba05bc67841f78c12424c432826b0256129c1ba839d254a2d84149835d02f205bc0bd84d5016e07dc16e8209041e326465a860b0cb61f7c67e848b1cbd07de06f82cd03ee198400f844086bb21948498609254a0a4c1f68b3102ee09dca008c8884d7564c0bc95ac8313146c8498609254a0a4c37d86f90d5a2fa46178189035a049425383b90d9211340be8c2b112d062628d8c2f0df61bdc37c86a90d5a1a843838be9212618249528293290209ac1ae818919e10d761f2817d247e0b6a0c4c2b1179613548498609254a0a4c05b817f031233646258c17183e182c1d78c1d006e24c43a5872d10320c1c78041898d92062491f95ad03ee266c61b4189816e0ac45e586c927ae47ec164947306ce371c220820f1932033c0c48c17183e00949ce4189816e1a740c4426b97d2424c952881304d60d740be8d8c86bb1824149817f066e09240fa92e7029e0cac599824b292e0f8c6198287069e2e3c090426b9796182414986c906ba05fc04883e507d203ac84383e103fa09ac5dd8a09283a0e644388c99196a312c3058c17017a32bc6bc8be486bb2f2c304829302fa0cdc05b824903ea3364052814f06562ccc010949706ba0f8c5048c4b182e307c30583af183a00dc029872719461e943a3921912620c0c7804c4b993e33446f14c2f8a361bec37c86a90d5a1c1c5f48183030202448498609254a0a4c40986c9291a3784a4080eb1bd2312c6178ca519370a1c95d4c4b979618246d48b31247e50045dd8ca525760a1c6258de3183a305c05e850d006e326c9c24da99796022436491fb07be51cc11b826b194a2fac95d85e90ba60a1c1c387851066183c1d78df7182e02f428680251b524aca6fbccbf193e0bc47484de98d920cdc124824503ea0f7c5048de9194a4b9c95d8287186537a65dd8bcb194a4aec1438c4b1bc602f428693871839378e65f8c9f05da3a726f0c125094e0ee4ac9889697d3424c30492a505262fa40cd8ddd02e6113613d8d450899021e1e880869bbb2cc413d4dbd9b7a06d26ebcb6304de03326e3d0ab04120b826dfd009069a3f0260ac0371c75275e1a58e9a85b70b6c85d465b982a3b0a16dc9d705b503ae32e865b01d5348615490ba823f036408f4cb59a42307c65a8eaa9b7b04940834c8984120b720c4cc89194232fc01b8be4830f06240c88186993707143b38747126211441828c9a974b00dc5d24dbb9962344c9c24db9994232f42288ed71b5f3a7c3058ed29b53083c64c872a9b430ee41b393c89b270e841d78f7c9b2304940704bb986a22ee266dd253128e0d3c7d24ca599b632f2504ca09194a3c0410c8f54986f0b2461b4cdb928e336c7db4cbd997a3b8a6c7c2311701363666e8eba9b17088c1044c159d36182c75d4bcb982a2f2a1ccc3b50731) (ReplayFast.packedGroup 6 0x2c4a4e4187850e3ab2058c105010204fc03f815b01620d0c95d8c2305620a1c6178f88820b470403fc68d020a51a4304807f0e2d041603f86090a021c5a03fc0c302ee062491381890102030c0b886db0dba1b1c24f84a10d1a1aa40ed8bff0416061c19a81df020a082465e8b311f5e0af44a7807f03c5077e0618335093e12845ff868d0d8e020423b846d036e09b446483eb03f60f2c5f8917c820b030c0ed8187010205c424f84a117fe082c354868d03121b6c363820916623ebc19981e100ff11bc08281ab0cc201fc0ef827683c306dc1378dbd19322f2c15781e1017615ea157c50d196208d646c8969110a255c45a41e1998a078465a42098d1a127c3638333041211bc082820f8a7230da104c26d036d076e061817101021aa4346849f03121b6c363815b036a11bc0828335066614e46a393c903b5078666b8c0283b7061c7d781e10cc106260618177018605c404086a90942127c238847308d61b6c36e86c7066a0ccc0c48faf119216ec2b281fb03b608246ca8cbd08ea2f2c23880b11bee353a0edcbbb08ea11c40ed81b1179633c4625850d041e307c4aa857112b1076e23a8bcb08e211745d280b11b7232d428682ca8313024c2358473030e1984250849f03b632f44a78189041306c465241899b2a32f423a8bcb08e211cc2358d4f0412154c11081890c1608d20edc4750942127c238847308d611740ed81b117fe082c29c8dcf279214f48898d47019e32645e58cf1041e327c65f80fd0eae1ff46688eab1d423a442ad8272841f33c460b8399017a28220edc09308d611cc0c3866108ea11c422e82090aa608840ed8c9f0b66364c5ef82f11d2908266e781fb0411076e0588ba51796154c11081db041e0abc06782cb0a1a07143b2876b0e9e4cb45c180251a6e022c34e42cb81622f2c1ae835117be0b2c73584c70f350d7670c8dc11eee32747c342cb86a22f7c735951b1aa908d61a88fc08413005400e807119aa08d20f1c1e3007630520f1cda9041232d2061c0c30256020430483ed255a2f841dc932700321a340b6835d007a0b2c3a186a502021e4432f846f08d610ec16c81b71bae078a165c3b9264e1aa435084e505b20b2c6f18da115dd0d761f683b917c24c9c346816d0d22182437681b508d6040465786a106b9040635281008ddb11e409f8609219e19d419a835d0dd9078619081e08ddb433c237867505b20b2c3308ccf0e6a4aea080c10105961e421aec7170d92520401f80d9219e11bc59f835c8d231b1c346865b27ae313a2c6c4ff0822123e23b81b483331a44a3840c38942127c2c6848f01020fb437681990336064c19180c28b1b1a3424f8b63091e020409f81810b1a40ec0718df31f863e5468d8e87171e33a420d936f004a086c08a8c088b1b0fb447b8b650b1a120c64d8b188b1b19cc2c686b296c702042478181025e127c3469549229216bc2db81c916c609e2207d18d10ed0c8e3468be30d661634495832287a313fc1e842c9881e0b220f9c483279207cc19b448f8dda123c0cd92270dda123c0cc803d0c121a8438b86dd093e2d9495692a10406444c13b448f891e4ab4950827a891f18245b783490e2d10e66e784830872123a47bc8f712ce132c49b4b6f8dda067491386dd0d5218243508de316dd2fc6102823496df127c1f692ad25420fc41b293c9044209e2376c08103010b266f292711c85080e1f883ed06ca373a0adc1b308ea06e2040c16502c2056c0c68203034a020424f84a10d1a55248a485af0b6e50cc5b182768103056c1018081033e069c01e814517c20fb40c383370d1a0b24170865f228a0aa2191c483091d06ee68d8df31b02392c376883a82b7080c0ad81a3031611dc0b288df1bd2237c6fc8b1882b7056c0b280cd16de1a34250849f02c2080c0dd91492a922d8c16ac5af0b6e09e20ddc1bb0646117416a4be38d1a1924833848e96df080c23881a902ca21b458ccf89176e30e22afd31706a2157c67f4add9ed6387c1768f56907321b45f842d5866e0ac416a8add1c3e49c46e242d5856206a46cf883d182e49c460e420385aa069c91382d5031a02040d2803d028205940a28b6f0c121a846f187170d8e1a5c25086a9093e00f441c843b2866090c0388203254209da41cc661055e007c0ed93c907d90b560ad82d48b7310442dc883885ab1a3435082d48b7317042dc84149413009469b45bb994e282216ac16509421aa424f82d517c606840d480cd25420fb42dd846d1b42159495692a1163116eeac1848f00e20d8c6e642d58b760b522e3c4ff082116ee239847903750b5635084a10d52127c0a08165028a033416a803f034611bc03894690c12378c6f085bb0b8d37860a285391b990b5625086a9093e06ec280846b0c12378c0668187255a4a845f0866105aa01040ef8b3321ee1c5a6e6c0590282050c5b780210cc2077c0ed82349b77131c4fb4d9f90da3ab26a7cd4f1f063de41fc8de087330e6460f487f80f621fa6c9c60b197e0bc474b4d378a1a364c20d9384984f37342288faa8b6736ec69b8d9f1d323a8c7508035004a04541fc8c2687a3504495085b307a137e698b835127be33fa6fbc28706a204847d68fc10a823c4a69fce591a7e3b449c44de99a824f7c6794c058a1a30126f1c3350e2d364e6c986f2984f02c469b8ea31d56309c5ea4de19ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c0658171279a439c080c10107e1026e04081b70e0e1aa408a847125b62afc040807f036e1aa434686c70ce20cd42358cab21ce11c423a94a50e0e1ab436f865b093e0ccc04d8141041e148204dc60925b62e945e5849f20a60a0422e815b03020ce412f826504b602244088c3304162eec1048871013632c46b3835720ca4f8204dcbbb174a2f2c20e84250e5a1c743a587550fe6026c11a83d304e108d62868d351a8634a412b8d5684132d1430882c9105620a43be90632256359c6dd84c7049e2bd40f48a42822b01fc0408333066a1824363868d0cb606dc36f86dd20a61aa43568707022a059461a8671093e11741f883ed25420f341bb93c92a62088427290cd19c611bc5e5820905aa08d41918e031dee2f1c1d7939f17de248a191cce3038a1d943b587f306460c94698839919bd0c9629b90c486471cb4045841b075e026c6b842d5979630d420e842305aa380c5e38bef1b590b562868def205235fc1b38e48841334546bb81bba6ea49d460741158c121a34363828108ba06e450581810672097c132825b08ee4f744088c3319c615b45dd90e704162afc5a281bb022a359c10483570f5e1e9c14d86ef13f508266588119022637246cd8d25011e372a08ac41d084a082408a82a79b5a114476a41159b563acc08a8d3e841314348148e83203a023c6bf41bb9776338c30888330e460d5c0dd8bbd015e35d46b584511a4d06ee67b8cd31bce35dc10480af0e561cfc6808e7508a239e20dbd1e1010106ae01e83e882c3414c0658b5d14c9020604080a902c106866308ee8832b0f2cab74161832a05940b48160832b02042c6817502e205861e8808180fe1824040803d04ba099c130826328d61c5c0b0819508e64cf40d381ab1022414c03781a1133506ae5f083ed03020ee40958d8f195d06563048717007a01fc0ca817103260fb41dc954706462d920cac6090e2e01fc0ca816527b206dc6c484790d66068632586752b410656062803d17c20fb41dc81950d1a12845f186bc832b0ee423c8125033e363c3a1818082c301fc04080c5007a05840d08473094206520d0c08102c201fc0b48175018a00f40db8479024a065624f86bd0c9619d4192416184c601fa040d4bd00fe06ac20a8081019604bc0b8816d25420fb495683b9192a09fc09783b90d1a032c64a845d032a067421c8be328121af486688f7037504061e6942a810306ac22e8081233e056c0b28161028a30d4080847503760f742458c6506ba4e02080c7010a7102060d5808117c20fb40d083b908d611cc0d48181020232ba040c07f0c1203240b288110102414c037805906860a9c35e41a18a4a117461a840f0342058477c8c6505a9103e34683ed07722f840c081b5195e11bc08042d586ba07120d5c609081e05d40be8c3502d2056c0bd845d0a9e11d423882d5035631943b28745038a0d0c1ee8337083a0ac42af8ce727be34aa2afd271288637d22a7c17502d205f40da847711be34722a5c437097506ee6c0902b20760fe40dd453991be149455b89d529fa298a292d04d207e143477c452182ca05a41f644e59956153c8aa448b9dd247c46f4443b84b609942e541bda95e06f220ac609081f51ac38b40b7879611d423b935e80ff01fc0ba80b687bb37ac4fc8c551c8d0b2e1d08774855f0abc09041ab98ca1fcc3a78c2d01fa20ec06a8d9c816f01fc0be80b708ea0b2c3548ef9035602dc23a82cb0d5e1aa41ee8f96835702dc16586af0d5206ac6cf82cb016e06ac23a86a90d5e20f47cb40b780fe05a405b43ff907603f406a8d9887a720ec07e80d51b2d09c66ff82711bf902de16586af00fe05ec0be86a908ba0f4c23880b686bb1d943b3874f22f60d749ba83991a650d76673883b19d502de05b82d506ba06c458c83dd850e157a1aec86d182e0d7470f43d385961abc35491d086bb33ec1ae8e6885ab36c46798e5d05aa381a165c07f02ea0b2a1b3c83b000e1d52138c03b04e10b2e165836708ea37721b3c07f02d20b2c1b343998eca1d9c3a7917b0ee603f21b3c07f06ce05f444b436787ba11745018c0b021a035420780fc86bb103c41d4321a2f621da165d46b05950b5641d918d26d90b3e06a932c859701fc36f8b66857b4f5c44a410582260412157c5d510ad09de14e83fe84db17ec4b84209875e344a0fdc5f9237d078e11582ce83c313f438241df87a616020edc677245506960e58524831302d424541878cd240ba082c0b5289503363658b5281871b2c5a640b1882216e420a8043168d01fe058807f02ee0b44356869f0d5e1a9c6428be10f2102c6061807f0162066c35686af1bb9030e06180b100fe04c424f86af2972152c06680c1165e470495d8ddd08e24f1c5f5828717d1033601e8181028a0694066830d286601c2066c3372a9216bc2db9433165e09da061c6ad00fd02c603f80b102e204c424f81c9165e4ab495082788163030c03f8131093e1ab43578c850a960594a5c815b016223dc0498071061a0cdc3668321159e41840da40c38302033403f8131093e2cbc13a814700fe1abc356854b0d3e06a40d080c311ee0fb41b38438818701fc098849f165e1a9c35682d50dc102c635691c0810311cc23c81b480ff030c0bb80c302e2041403f80c3010202c4a4e813f2576061c09f92bb050e31047ab8521069a09b47b540b180fe) (ReplayFast.packedGroup 6 0xcfc14b897682c3275451581011561056e219820f005e045405880b7065e056c88e828114961a0419f830326ba0d4c2cf95650f51045605b802f0162056c576843302b602dc2488b151402132c333882f109e1f6c3c6845506da1544584832f149a04060f48c1a805f51ac05b800916222ba40178b12816305843a680b10a0211c40b0805f016e04044b3896f0a2223dc2bd41018162140427f847102c2017c05b820f0942127c19b81ab0d52187408a84c529e604020d5c1610522083a058c161016201740b4820f02ea1284346849f0ce21c440d58235036902c6107816101621aa430e81f304e20a3c19b94f3032a07ec33d8482851f00f4021841084e3083c0b080b72276127c25080b10c3209c40f9861d0d52045447b94f3066e040633d810101920a3c038427189421a3424f8663120609c20f9c161041e02c430e86a1016e44ec354849f094213140ba8169091e04540ca858d03f60d740f98b80822b106c08a833d130e153a247c4a10d1a127c331805f1702123a058c20f02c2139429c80b10abd15ee4ad867d121d02c62fc855d09421a3424f83370cea06ac058453989421a3424f88f70a71157e05b81612276157c4b3896f126e0c94480455f82c21a3410784a1093e14e619b8675133614e22a7caeb08662c348dd8ab48a73177c95083dd0c4113960ba81692a160a46250868d093e0cdc33a8290822b29ec08a8a8a88372a345768b15161e2adc500823b081f1764a4d882e82c3002405b8a89041e0a040b08bb5066a2c4c52489fd067a08ec3d9879f22c61e04431913322360a9c582416195d22a2458884cb28d6106c589415b8bee448205bc161016e0cbc1078145081e09249e585c9093e056c0ba81710bbe04020adc0b7028a127c250820f02c20d0c0ad828f1701103e1a180b682c302dc199946b041e1c5c05b834309421a3424f8145091a192c0b081ab02b502dea3580b6846b00fc14840b7816e1d3411a429185221af216ac28f04e30a440384235893e128410780b709ca08d4147829116c201c402f851111ee26344a5840f04b7202448a4235841e02dc250849f051e0a445c08b6100e2171c4a889ad037b22bc48d85d9135102de11a94a504e2096c11a85390dba1b1c107833505aa13fc05483cb087602dc0de42d5867a002416a8a3f13e62ab42a5d54f0f6509c612d82350a721b7c356800915020cd42638a2304e213fc1818fbe84b708d429c86a9294a002419a825a8a73478411ac71704691486264841a846b08d4272c4f710021a34191c43709ca0cda11ac009046a2bfc57e8983150108d6004823509fe002411a83f7098e41340be8322846b131c11a8b2915362b04aaa90c289f30d1c38044e59692152a107d46b041d134692792812575122e264832488e72bac4f68ae70cce457221cc6c10cfa479c8a6441b8c620cf4435955510b612ac38f87e0882b238435483e887bb177c2c4868f01260402107c20f082a177c1ee44158bbe44fa207d47520d6555433e829a87d3177ca5343dd8d5217ec31243d3898e4bc21e8c30d00e10f3621990a528e90e2e86a947486bb0e2c0fd4325a21a443c36a432381523472153c5f51615083e10786a90e2e378c35686df06665294004825b054e2a2457489fd14920cf421982990cde1ecc32091630cfa218c585925922522aca153c009054e2a044f98a3f067a1ecc8b18863223612dc92c912915590a9e24884c705aa13fc7c88fbf06a20d2c15342d5898e09c4aaa833d28ea21ac4ec9507145d09c621984c71446299c33785f316d1096e2488b13153a2bfc5098a5b098e10cc337825b158651d483887f50bba1f6c5e18b1e84b7096c3ce917484b719bc3628270841f00248f0820f065e4afc12d42a78a261c84407425b854e199c12d888b15d22924265843312510b2633384330d0218aa12dcb1315fe1334872825a854f2ca45888afd14b2099e19f8820841f52f48f08009041e08d41e5800904ce00241538a81131a2bfa153c009046a13fc88e8433054e097419c935f015211dc0de42a78cce2c4c54e8c19109e09c64d283d725f22c2a11ac23504cf132c2668ae8846b099c1388235067a2a0211ac33d08662a2411a8a6684e3099c333825d15022ba45568c190be62b6c807426784b62bfa12ed1c910b621aa12dc43316262b0c11ad2f51831083e5948b1115362bf426384330413555425582038b56168497141b78b124ee4347411594c6271c2ec92e48137131c57e4009801202062e085b10fd501fe1e5935b251d0026040807f0d8e06dc36e80091146002404d847111e1026e94780098c1201fc04081b70d521b7436f809b27fe439c004817104050026040807f013606dc36e86c70c124d6ca52870720a61aa413094fb157e127c8be93ff21ce2e0410582630d5a1b7c346865b0ce20cd4199828108ba083c23a8edb034e2f2c64c84f903024f240448bbb022a00241048235083a1094663827084133b1c76584511b4900264388bbb196202f428687270e3a36fc3a38209069a3ecc0048f38841339c45cd94431bb1045666681150411083e040807f013606dc36e86c70c121aa49ff90e70d5a1b7c346865b04ce098c12e82031866083c1538ef0846b0cfc6b3420f841e0d34268420f9fe2376c2289006822b0d346138fb68137182403f8081036e1aa436e86df093e)) (q (ReplayFast.packedGroup 6 0x12f2160c4c707990a7e300858084d7134c2d742058c0208120fcc03526f903ce6a283de81d71a1c33c408182360df2006c6531965000e34187cc800300041b69593000605cc0fc40038cba020446c890f1842020446c890f04d6000c354800d29ce010401f865d0a6a547c170918b117a0b0463c400d863e03ac487808102c605e407982df167e2364040890f04c60032079c0eb04d6433c46c890f0b2622e464580030d52316445a808102f22f440b1800118f22cf45d983ab031103ae000836d2b26243c46c808104d6000c354800106da17042d883ef2a3e03ac0b38c1317662f445bc8c4517ee31e4634888501e61ca2006c29f17a1000e48788d90102197429a853b00064f6c16e4003800609ac008940511b2322c487800300020db4ac9800106da17042d883ef006622fa001c31f11b2193c323890f0d662dd404085b10dc609ac000836d0b824c1c1f7800d00060494075c09102ce03aa487c26b01021ab463e48bf82ce22fa46cc26b11b202043568c2a91b3020463e48d58d063172017c49d005d22fe0008bed1972301c5c38bc118ae085c394c72904ad03ce45f826101e5232616894e684d72324000836d04d52326040800129f231b245fc03b006a2d6a45cc039006e2e4245ac8b5179a043c5c548b5821a04645c9477587f21dd230dcfff0a1e401230bc6170c351206240811e88570e841bf920d085518ae3158e80914747a4451486d9fd23f942848fde90af21b430588569153002407348a39db236c46a08e0723e60d9c76f4897842601a244ac1af10710bae1758d2f1c520bc479e408f9f123dfc6a98f75011e39a2445c5b71951221610f82191e190bae69782ed05d6382a3ccc7991fc521c67b7850f1ed921b68188de5089e405a42bcdf1208a113c80f483d90ae20f481a83ab2029215e1d6885690d700940138db290af0e9c1d7901a907b0ea41d890188ffb128424f80708ff3160c2be47eb844a4342369c0671331180e2818c3d0c0505560aa86d28aff1a0c2bf47e1a4122dea3d7c41d17391e667ed850f1d81100620090c28f1710d44b947758742195a2c5c5c915e90dd6339858b06e915ee21a857a8ee71a1c018422d8ce608b2353c67f067a54b4353885a887314bc21c4587867a25ea1f8d2d701120efc1f84581848616021e8c67507a10816102858721010f461e886b48eaf048c95b474594aa126a3a1c601040e15b239ad4ff14c11c161b6857c8e0317fc84046ed8ca61ad2370cb0f03ca1e2c584432b86560d0c54c836916bd1b6e2eb81e92a7a23842b78281212e495a369c32b029e0d0ca51824907b60f641b480208cc70cfc33146bd8b920482353c4310abd1a862da83ea8d3b0a544a6455f8cde157a34cc68723291a461a78ee88cc719a49ea465b923a3f3a2dec94106064a7a2dac5b50b7a1882326c6752176191632986b28c83192432886b28137133404d44b5896a1302318c22b03e9172e63a850f19d9155e2e58ebc845b08b42ab462b970a3972123ca051df107660ec93da810f091c0434625810a0f8230cceb913ae3aba2fbd5811ebd037634c80dd2609172e7e5834d1f3d171e14a90ba8b77120c2fa90568b7334149ef8d5c8b67191432686b68b5f1794a30458d97fa49f475185091d4900ae01593e080f3182c752407780f201dc40e4581840e09e22bdc5eb29a212ca20dc66b28750c8e191841a8abf0a64a47448f8d8a235213ec7b3024103d6845848f04fa03d22a7c6672af509f638b814703063fa490e8bc90ca219247f2827d0d6204a40a894988a7317442f58798872b0e5477a4115822a4132272c66725f5123e24780f487a30c3c1e8441b88363bc2268c68f0d61123e0a38b4e88e73404980887e883740e4287904287bb08743964395a06e3bbc2848ee886470c8c45c8eea8647142c2869032846b124c6bd40f5865203d208acef90a16412207ac0f5046a0452138d111101d08d611a80f504e2131c541427181ea08d413884c716020cf433f86f110b641e48ba89f4836f163c0db4271898e2b2a11ac0f5099a04567f08ebf0a1e3f6207ac11501ea3f8475f811b046a2b4c5458aeb162a19fc21a833d25be3f9c7e687f90362357c057944917a908d61388a6f046a2a32138c11501ea26340c7cad50c462bb207ac27115a62a2c58a833d15d6063c07b80f529ea0e5438b820f10862c1c3358322872b3f942248323853a483a138d19304e208d4537427189962b1c31886670b31083e2c783dc822b09c408a8a6f151a2a2c50e8a7b0cfe10d49094115841e2b4c08a8b14841f083c4c68ad5149a10d4334859884e309c45458291899629ea138c27115a6292c5758b150cfe10d414c833d0cde1902138c4cb041d045619e867f0229083e1078a3a846b53fc53d418f830604d40c7420f958e22fc57641f3928e336c7594161898e10cc454415b95120cf458941158de2216c83c871f022a056c48b86d3136d056e52592c913fd0456a758a8a816f0ee41f640b1931a2982017c49f005e4c9c1ca402f8162529401740b1805e13dc400868d257e0c8a017c0b1066602c410780b7005e0cbc140811502b628ec23990d726ba17cc554415b805e045405880b7065e1244219815b0996199c2688325109e1f6c3c6845506da15440b090d703e604844fd833f192507ce33385d9035645fc52341ab8d02) (ReplayFast.packedGroup 6 0x25c1d083671b8a0bb44468f5684670ee41da808e822f06a47cb4067822e019a115c86507d9080601792a4822f0894952802f1ebd019e03383010402387c23c81168403019c18082f11e66089c35c41d382e605ac7ca844b1b89045e44a8f96812f2edc0cd8f9680cf082c035806700de3d5c597822b04663ccc7858f9903a6205c7568097031208047bf84ef07ca3dd4226835f06e2045c3dd44ef97d23e2405e8f0b004e3ccc01c822518823e545fc9385021a046c0898e1f1f1e371406c888d0c8611347d785550ad22c0a1d8cc051f2908067ab8233031208ac785802700ce01bc0358b2f1e6600e440b8ead1f1202f41058201044a4e142878f971f1e11c466c4201821a046c0898e1f1f1e371406c8b6c83130ec47cc40979eae205c756806700de01ac5978f33007208cc7cc8cfb012e08047cb81a91cd206241d8c3af1f110626105818884033ab4086819f9c3e02d60d78f96812f3dac033806f00d62cbc799809705ea387a04bc20b00ce01bc0358b2f046608ac7858f3303a6009c40b8ead19f63dac04b8d53033e39a405a811b02263e3c6e280d9189a1cdc3bb820116da2fa205ac20b00ce01bc0358b2f046608ac7858f3303a6009c40b8ead1ed6025c6a9819f1cd202d47cc83b10e6e21da1d8c0390eee1cac94e820107623dfc2ac84ef1f1d025e05a8f3300723e6403980970e7e1ddc10082f50ab22fa470f84ef1f1e046ca84481780ce01bc0358b2f1e663e5c23c8e1f033a0bd47b54527805e244223cc1971f2d089629382251f1e046c0e58eac844b149c1128e1f1882072c756811902263d5c6e280d908de149c0e58ead02323d5c1128e1f0226371406c94d688df11e423782d68a4f136c1128e1f0396205c73481a30a4d04f63ae813c902f136c0e58ead1f2a089470f8f890a4e02f460287650fe606b46808d5280d3087c03442258396136c11244a3892202f496987650f361fcc22e845f2a863dfc9aa91fb1aa633a49cc417782ee17da112cead021a3e547c48527180a1d9c8bd82251cd2069c6a9937519f605947af42259d5a0434283938d19f63ab428388171aa6149c07d803d018206c47b58add05ea3ccc11284a29253387c0d18f969247069c7cb490f916a3c2a460c3ad07420e9c7c78f7f1eea102c23891fa917f230469848ab838236da3f3c5d913e11c3e12f8f108b231c5458b85910b1e1c3c24e8ba709da1ca40e6470f8e2a13644558b170ade22fc387890f094a12442c485df09b6024c0e59423041e54340db83eb077e0da419c83430a2223643f3892f1fe62604453843108351f9e49186870fce265c903893e9247247c92d89328fcf17c41bd84310fcd236646c8914921f072c8e548d991fa33f446848bf962e162438a84db12f922f605e94209173332482f445b88b64c3c35b446d88da11ac8df404f809e071245ad0ab03ae43449e041f980e6008c0fc48759a960bc4699455381be105c2a9481d8bb248449f282508e5300fc869431590ea19cc2aa945f058a258a13ed46b01cd056e27f84ed0b5a13dc280815b0e5209f455983c3067a496c58888b50296292213ec33d29c64f8442d9079062a557c583814b04fa291218ac81d0cd6173c296833d27c2216c83c94e3062a052c51587b313a90c5619e93e110b6442c42f86c50629207619e93e110b61c7ca71866b2af60cf49f0885b0cd6173c296910b10be1b1455a83158786207421984b30d020c52394c50109da13dc27f85ad02b62ba4572833d27c2216c38f872915d61994abd472989da13dc2d68ae9067a4f8442d9079029622e20adc15b15d20cf49f0885b20f21c7c39488b994761ecc4f6472995d2153c0a58aea82b71ca40a594e302b60cf445c955f156922e619e93e110c61c8c42d907910be202c3c083c3117225944ff88039006440a45cc33d24b5056e1898ab302b62c441e1925a8e530c4c3948ab302b6292445ac54b13f91ca6a718729145626dc1e1833d0476174c656472985320cf464893e110ba216c83c87b30bea2dcc4fd45ad89da13fc27b85010b591b862e982870f02202c39445ad95da22d458a814b08662adc1e18a4d09be19bc14e833b0d8a01745898a010bda08ec39285d327de16b437048b5956e222e8ce89f10ff616748b19156910f3d7c0ee88111ac206ec6834885886e2d2487d44f3852e1b0427993ed0241200e2f585d304761e8c143831b12a60d4c3088357042e0ebc08c81888fc3132440146ef8bd60a1c2e9833d04761bbc65b8829282e143430847cd88661f823c8c4c9237212aa1e9c41d07a51d5e33f90f9086a416a2bdc1350af51ca64a986ed83ca076a371d211050e449a003c0b307f2001a348c88b04f119e63488ffe8cc30cec94d465d86f62eaa327cb352ac60082323c14528c516b629785ac845b1b1c2f0822c8c2f1dcc57840018002185a312c0010ead170e00086248b8300045e940dd8002037203fc00100fd10ee000843a859b000416645bf80022ee22dbc0010f21092e000824a8b63000444345af8002528a2c9c00126b5101e0008406858b000416242d780020b5a2c0c001271d11f6000847c8a77000493740e5800203921f0c00107c1037e00080de8a6b000433043d18d1a0f421acc30106b112f61af8380896b16dc2df862087bf418c1e6c98d2aa50df62e18e52863f192c37642dd896a))) (q (q (ReplayFast.packedGroup 6 0x1324368892700be481c33e8924889b0b9c174802d076e1134262910d0d1a560c217868120d9113601e804305d200b417383f1095223dc82043f185d20b9c1db802d008600f426d84cb20810ede01683c3007a00fc4d683b7089a24bc38a899d039615ec0da43b7935a22744b342e785d20b9ca45894a85cf0ba40168057008600f402d866708da141c266904109aa2544173891f046b129c11a42e780860104394868d0d521ab4ac193c7076e10bc49f843907e23d141738fb488db11b4a45893688db00f401f846d12a2072c0da8135028a41dc46b446d807a00fc0e59138889b010c01f93be87ff178ca30402d807a010c2088011001e004c00a891b122a00b448083ff11fa113438a9406889b00f4021841122ca23e433f86670bd61744ab388d1226e21e419c949e87ff00f40218411123600fca7f93bf11f100b601e80430822245448d83b300590fce4178878876700f401f83b311f253fc49c88fd037e44e21d9c04300be20044838a2111f900b648a891b121a199c266868100590ba638982e90e220eca1f8c041007a156c6a483f91e910ede021803d205a360c1fc903c876700f4021841107661c1c48d43b380860104383896f134a10741cd89971e92408c1bd855b126640f4354872887371a2c5f342e98e2600f4021841105d21c44486839b0ce20ecc409439b807a010c208803f090e23e4a67885b20f2137c2f2814b121222cc43c87b311a10ba6388867105d20e6c39483b3805e294a1cdc03d008600fc45f805700b6129c6bd888907621074811845f10f90ba602a8043007e016414982e90736124424383b3050e257a1d9c2870763124c493439b80aa016414986eb05d2010c020803d1af61aa44098287278e20044af84b7208e250a174c043007a0ba47bd4367a36e1b5a17bc5ed2a25089e2f1857c81431a4c2ff944f24b20ef488b822705ee540c09280a100e10bde2ff846c85d335441fc8f8485cb0cec69142d987e60b62154c675055214d216cc3490c0509ee264878a84af140c9654233a5e6194c87442258f3e217c31c41d38ba608ec1f887a283a3086c10f860e837318141a2954a833f17ac19e8802810f02440434189876a145c94841778a9a24ac2e040d981b211bc0834129825235840b68d2b02ea36046c2805b089635f428e8526825335840948d591a822f5c0bb88c91a5505de01f8d33021a00940948d59008635cc0208d4b007e34cc02b805906220ac449892710e96117c44b8d7d0d5e361a09ec3a1103504a6020803f10e9045e0179092816b0d7c014803b012f086402987a52431023e08583ff0ea2131c09e404f8eb21d3c3f78765009e126a033c067016a45ec0478ead02523142033c0671f1e023c7568f890a1e025c6a980671f1e045c70f8f970362069c734808f1d5a05dc2514129812e248c6a940b5822e387c3b380671f1e023c756810d1f1202f49ca4067811e3ab408b8e1f012e354c0338bf91f2a3e5c0d381b11cd23dac0948cfb00ea17dc19d817b16e202d43af4129811e3ab404b8d5300ce3e5c0d88bf91f2a05f42fb40679f123e5c08b8e1f011e3ab405e810d006e025c6a98067044a069c0d888c11cd23dac969834d0f361dac7ab82f508ba1abc84981311e663e645b08819121d045e04b8d53035a3e5a04bc0971cd2045c04b8e691252025c734808f1d5a04342fb816902ca33ec7c4937521960ec205ac08f1d5a371408982250e921d4ca2182cf09260ac4181845d1f1e3d5c0988b2d094d025e09a808f1d5a025461f8c3b18921cfc39e87490ea61d7404b81ff016a387c0d9810d059e0ce434381291b8a510c447887e825304a47ab808f1d5a312439e80971ebe067c5d78f0b016a387c39f875305d20b3c3438135012a06cc19c80d5021a1d7403d80af006a07ac43f8139060610d40c4419f85b208820c4c45d0ee2089401388350e560c5c24b879d1f1e1f944328463073e3dd2094c08f1d5a312405a8e1f021a1fcc0578035025207ac1698f0b004e067c3578f990312086438e419f811e3ab47c7850f1f1102d605a819f012e023c09a8095037220e424080d91882226ca6b847b16d614d20cfc08f1d5a31246e281130e7e1d24a2182b1012e019c4138f5704ae3c2c17288052155025e0478ead189201ec04a8f3304ea07440cf808f1d5a3714089873f0e92510c39e875d01a619bc09d8433187e30ec17b80970f2507460e88f5702520b447af41d19e66025413a82f1033d04a609480670621025e39e875d0e7e1d240478ead187e30ec6e2811301a6510c12b8139027610ccab2833b2825023e7cb819b033a09d4047845d08f2387c7cb81911cd203540ce819b1aa600dc033822503a6007c0e8829f03ae2d64785839b004e3dfc22f8f8f012e24420e9c04100ce2d9404784791c3e3e5c0c88e690336354c0ce803700ce0e740e98f8f08be3dfc1db83b31f123e647ba8ce90052340439f93bb278a3d5c10c87eb1e1631c413d41d39f2e06740cd80671912023c22e81911cd2354c03d84791c3e035411283b51f123dfc6e393930a0a1cf42548ba2812f01ec1dc8f891eea4e4c1af91c6811f11e470f8f97032239a406a808f1f1e1fc43aa87410336354c60781d319f5023e7cb8191033608cc033808f00862d92047cf9703363e2467484791c3e06440ce8f6b1aa608946208f7f011e) (ReplayFast.packedGroup 6 0x25ba0c1c33d11a624e446d408f807a010c46f84ed175200f4094804301d6237c27b85fb06d2278c04785af120608dc0c1896f067a236a0c1c18312a222bc4cb84c9081d060e0c1833d11ad060e8cc85d90a4221ca075cfff07f23fda016c02d01d60d24088c02b23c226b2075c349005a00ac2fd834312ea22bc47a853f130900b60158043007a00b420888df23c224542c8803d008610441d98900805b1bac01591e10b2204443758591030500ae01680eb00561b3c0d28717037a060e0ce8183036e0ce4021805f1012078c109885b229a44a448342138e3e199c8e491cd1105078e4a8891b0fce22ba0c1c4d5079e41bc0c141b78d9e131447b84f7033a060e0a386cb00ae0154009801500b6177c1e7921d07d6192432884a7036e0ddc9e486b70aa6060a0dec0eb00561b3c0d28717005a078c0de88f711ba13dc26281bf00ae015402d85df079e48741f586490ca2129c0db86b7060222c20dec0eb005606943678717037a00b4075802b034a1b3c38b82130086017c27d84f7046a0894483914d10b61c7c1f942258086017c01e887b067a08944249063229a46d44924225a42a20bc1128872846b00b4075802b034a078c27b84fb09521b3c38b82130322010c02f803d007e265c499891b06f638ec6b790211cee02cc239421389aa06f6021805f1012084c11a896f037a254212dc4330f2108d633e85ef229a13ac42d871f242a20bc112920711ad0896009805924d207d435e4213927e241c3f3889883c7010c367871700be078ca708135028e0514109899720ee0a6a109c1350426254447a84c921520c62109d077229a1f8446b41e392de538409a814520ee236a0d2c02d09fa1c2c01686f70df617f4364802b0d9e03ac02b80590a020b640f186a30d5a1aac188946d11b20694112895f1316250c1098926844b004400a805b0ba2110429a82c505864f2418a8d2d07e1084e1bd86830be20f0c01984c9184a54e45d587f72222126424b87cb22c2214c1fe84b9242a107420f821310ce4a120f1c6cf05b217f4020803f1996069448688fd1202241c47c868503aa22cca3688d883ab4a64334829704f506960ea81e3034a249c20e892083c724dc20e894283ab262c20e895a834b0b9c1bd8687083a13241d88baa82930da4a8a408f808200f42fd827e805700440078013002a07540a487070056269447f940709be17940a58909118a239444f87b3067a553a015c0eb0e0e00ac338896f14a61b7c36e833311b6074c444402b8e0e078c47f867100aa010c01e805909be17940a58a5312120a4c11a85ed011e1b1401588af050e174c11d8f771862353417b83fb27e5023e02a80590526010c01f851110e60a1c2c68f771f023e0c70c81a502da117c731808f1b8100ae2f681d310de0cf4894822510ba216c3e5879720f20e6c5a588990b3a16ac01583fd0ab6561211ac2351235078e383841d03c60ce447f891b27c2137c2f2814b10b62424459907911a24b2443c41e3883a078c48d84df0bca242411ac8d103a621e20f1c671007a010c47184df14a650440b8816529c105260ea80eb005a26744b381e30bfa1be44c884fd129608d416c8501122a24bc2498148846b010c01e841d0e1224520f1c0eb0e2d0756075802d0e221c2c088c9ad0086017c4c8867d12ce04444978809122a41ac27b894a8223453442e87e5092615fc12d40eb805a0444074851f0a361464389871501d6267451084e7128503ae8a6885f22c203ac0ea81e309e224520f1c4b909da24ba0eac4e7129615640e78043007a0754478891483ab15c44c0856f0866005402d8673044e4f241b6914d10b6442c019801100260f0c85384b3026a07544978a73082e060e0f1818283ab15cc2ba914d10ba1f9442f91610f9617bc33e837b0afe55fc234840308420d8424a844901aa01ec393843903aa1c6a075d14d10b61c7c07588ff05d103ae8a6885b0e3e03ac11a84e1076d0fc602b805500b2016c4f8893a876f174433389f12422220a174d28110f108d6940887c81d7453442f91612afe0dec075885c82230444016870d0e2608d41cd89071322138c274893f29fe249211ac0430082246c4cb85ff246d0446016839b0e261c544c8898b0ba227c4273893e805b00b4386803d00861044088890105d22454016946b11f20fc446883b7008600fc2648235026a12b43fd9111225a458c42987ff089a4e8c0df815d2452144a226c33910810fc6008803d068e051449e43b7a91a23f2088c02d076e0fc4226846d083a04444548fda8223010c811803d1aee00fc45f84871af6044422f891f2a36051c73d446d80ae010c01e805b128613d425383b11af51136385802c87e324dc0a38234876f00b41748043007a0edc1f88d7b07a644ec4ce86a90cce27c455582c10b9a1c144bc43f185d200b41f88043007e1244243844d0e16249a226c04305d200fc2488487020624ba1f8c3b7007a010c01f88bf08ba0fc420e80e71186408a1f8c3b707e2132489d899c87e310d422e85fd2a721fd43f2870b13160dec34183b108c50ede4b3913b05cf040c4af42358692441a016c2e9005a0b9c1db83f1089a53fc4b7845d00ae010c01e805b046911361f882e905ce0edc016844d12de24cc26487290922199c55582c1259e26141b688e8889b0fc417482e7076e00b422680431242)) (q (ReplayFast.packedGroup 6 0xde434395650fc642740a98b1484ab14f450381fd04aa132c91c884f0f1a040212ac4330a7a281c3618a132532213c3b9926b04a30a2c4f541fd813a289c37281fd149a02745138a5b14ba453c424912d28ea28cc44090e504460ca40a282930e2e414c8ec848d022e0c7a0fec09d144e14f450384d914ba296c84e8a33028a17b44df848d050e03a4977864b0ca6019c2b791db0d65027629e8a070a5a027412881fd050e26fc50a84df09b2280412a880710520a1212ac29908661b0c896872f25da51d43428254851705545074285850e0a642f28a010606131c2e782850f1214f42b785710c164c6450786010d1615942419016850b150ca8e836d228e27720fec09d03fa297412889bf053a173c219853d140e14b436184d9149a45d4a1d879f0f3a28e4405923305ee295c0aa8a3283fb094404e853d140e07f450a83030b9e10cc36184d914020cec1a987ad0f56202c3b9926b05ee09564f58a0f02aa27720fec29904a2173c18984330a7a281c0f489a10bba1214981877f0f0615dc2bc830b0f7a1f6c3c687211712417c15f8451089e0a140fe80ab04aa144c4b6428589b603a454341fd8a7a07f418890910e2d07f619b84df03fa0a1400492a4850b3e2c8aa8f2a83fb07f41498f0684a3027429e8a0714b6284c9908b291346267c14c85d70476177409b82510efe1e0c3de878d0e42136482f82bf1626113c2288512826f0a6409b838f0f120a0e8429174826f0a1414185d706960c2c96482550f3e0dbc961409d8a7a281c2ea84cb0db221443c0809d14b6284c9908299047628b42b080ef8696094204ec4cb06261b3c19b809d09b603a47f4409d89960c4c29e8a070baa1b644249085109e1f6c22c86cf066e10cc38b831105120a1c14589bf115a280414c89a901de0ba44ee81370152358404e873f0e56108c7ef43118a7a019c4439155046208bc78d8fed0a82115424886b885d350b426e426d828a0caa12ac23b053207a42eb84330cda1cac39b826d04aa1dfc3bd878d091e421415c82e785de4b22136c08d00ea0f24136418783d2175c3368b7d04aa113c45c40ef861603bc0c342dd898e20c2136c43304760a644ae831d0f3e1e8439d911120be114425840a3825a028c13690bf0d210b562648844858b132c36b42c3886214bc3418836855351d499c82f6854b2164407428f89ae536213fc7e50afd09ee0a3822480af19d4152805720e909d611d881c849718cc31692d4814313a41c880a0846b0a1c17b40df81be5162007c00f0551089600788848427003c327420f801e0f42106c00f0ff907d600782dc83c7003c26840f5801e03d20eac00f05a90736007820e81e7003c07941bd801e34820dbc00f1335069600781cc82a3003c0a8419d801e092a0c1c00f0cb1055600783d6818f003c0634149801e24d2096c00f0d1d04a60078b488223003c5b240eb801e19ea066c00f16a9030e00780cc811f003c5a74071801e030a02dc00f108501660078b4280af003c5a04055801e2ce2021c00f025901060078b36807f003c5994021801e008201ec00f00e100ce2e18322805b1a1c0ea402b8932070428940158bd6347a009c5e503a5004679f82f11f41003e015802d0066004402b800e80230044015802d0066003c00980150ba2015402c8293007e019c14388892332220a00ac02b005a00cc007805500b20a4c033828723c2229a009c02b005a00cc021803d001e00fc46f801100aa010402c84d509ee0a4c033827510260a1c0ce839511110046015802d0066003c02a801500b2016c26d80110526019c14380132926229a008c02b005a00cc007801100af015402c8293115e0a1c033403f80aa010c01e80590526019c14388f110f1004e02a805916623ebc4664011a846010c015802d0066003c01e81290a0e136c008866711fe23f4015802d0066010c01e88df001e17ac2e884ed0eda247a008c4cb207640ac36883a10166109c3e787f30a6d003e00791e11339003e4d280430022003c0098015007a015c4af803f280e237c245894309ee249c8da885b0e3e4a0444f403f851e13fc14789a5124e19fc27d803e80af269402b890d051e138c274894329fe249a02bc043007a237c27689a5124e19fc021803d11be139c01fd207128500ce016802b01d6224c019803f011e243201fc6fd0a02015c28080e7008600fc0ce85031c6e3fdc8cb900480af039c0888057007a00fc1a481b280af091c1ca8057008600f401f805900b6059c0b181a918a6186c45140eb805600b40198043007a04a41a480ea82232404047c503051d00ce19c8055008200f402c8442805b00b404780330e06010c01e814912360da44f185af067a2342019c08f005a18240158043007a04a47ff8ff7074200cc0888dde806700cc158802d00563ffc0218ff7074200f409480b3007e38dc047860912621d2c3ea8428806700b40158fff00863fdc01e8129016601047a1803f1c6e1824019801300b2539c6ef802502161dd410681f51e45044605984290f9e1f443f9917b17aa4dd4739815f1a21023e047802d0056010c01e812901d60da44f185af0e0604440aa83312a9205d40b494e082ab0cf4476408f805a00ac0478703007a04a402180eb11be0fdc0aa81cb29c2051419d851123950556282803f007a051c0d981bf13c605540c189332436) (q (ReplayFast.packedGroup 6 0x1c6441d807316ae01660268c5f008e2e5422e845f26aa318a028cc670a1e02f41d6804d18be011c5ca8045038a1d943df805118c61bcc1fb91fb08ba1e6c1cc80cb17610146298852f08be0e02026c5310a5a01340288c6b07520dc2028c04d0a6214b40288c7707560dc2029c68d094d01463548c7a809b02ac0288bcf023600a43d280c518d6011c5ca8037008a014c02680cf185101360238b95006e01143d2802900a6082c0628c6b00b22ddc09587b718ce01345ab8b81077a31dc5f980d8809b0314635805916ee04ac3dc87370f6a1efc01480e518c60134064937516750396298852f0315016601487a5018a31ac3da87bf008e2e5401b80450a6614c429780d10e32041402980e5019e2d5c6148073167603240a88c4300b2319c1da8c6303170fe41bf4151808e2e5410882ed181a097c62d410580a2046c5e740e5808e2e5401b804500a6033c61480e504c6316a072c047172a0bd406cc2611819033e10d821d04450316062844f16ed032e0af8b3a818b1ed40148047172a00dc2998531088e31bc0b18bb101aa1c6403a8179167501463da802900a231ca026c7a50f76011c5ca8037008a14bc29683b516c2082c02980b3017e2d5c6148d8f009a31da055c3a718cd01460238b95006e14cc298819103362ec45ab80d500a1011e6398197008e317c01485330a622f3c0558b7718e606b40d18b57176200d4057807b01a61c6c39e8d0081572f3c0238c5f0a5e047c22e8c7308ea06b40d1847f18d62d5c5d88c63075202bc25e87b12649011e0238c2918e6065c0d78bcf069e316a028c07b0e31012e022849a808f0b9c028804708ba2f3c6338c6b0a1e0eb405e8c6b01022f3a023c04b16ae00d408f8b77004a0b9c5e78c6700a231ac28783ad017a011c6218045256201149dd872b18ee085c1088bf517423032025c2e7179e011c6218263009501461738bcf008e310c6338b2b024a0ee40288c770156039408340ab88ea31ca028c125017a01142998531043e0ebc0288bf5045200f45c080c916ae2cec01a8023255e01cc06c8719019e041a028c21f004e03646c8811f17622ddc1dd82b4808f319c298852f024608bc02881510ac62efc63b83b918c602ac5e7818b17620b2c02340ab845e158c1ce85330a6214bc29680ab16ee047c22e90cf07020ac416987c117ea1dbc10c81ee815731ac633850f017a00ec1178563073a0114298852f004a02ac59d80c516ae0fe41bf842b0f7e182438e821927ba2fd2062c1ad18e502ae0768c6b18ce143c0df8089015627bc5ab40ab87f20412028cc67008a03140648b57167602ac63583ad00a207e2055c123165614c42978c73034611d45d881070596007463192b914fd014602880c9167603145ab807301962f3c055812318ce143c1638b7718e6476415881a3262a2ec2163cb2b0a6214bc08f845d219e19d4163847d18c60e041fa9362856b14cc29682b503dd088e62186af18ed064e111805481b311dc631803b008a03641d2938a823702f463340d98a6214bc22e847718c60e941c0404b869a316a022c045179e04345ca811316ee0464621811b18d6042459580d8808f064c5ab404585ce2e540858b770096011c02285330a62055c0b58bb11676035403a87190e66023218ac075154e4dc2188c075061705ac59d42ef80f60ba60ab8bb085cf065c63942bf8c2a0a4a145c5eb0bda2b12142ca6504464cf212ac30b03820d5211ad0cb180907f62d586e083ef4e1408d810d08c9061e3469522826f127493d4101817a07da04ec43f004100c604e8591013a00c408085df079616ba080c53d013a07f4018823502022c5454681e70b5a198456a4101813a00c4aa681870a7a02740fe8031046a0f2c2ef8a07299202a456b84832a4255bc0b981790202297451395331471040604483f70c1214f45038101153e273c47788f314f2175436c921b03d215141b3885106d607041d786570f02087412741018a7a281c12a9533134e26ac50a81010476177409b86db1d363a3475e86ad1af1095657189eb0bba456a0c3c53d013a00c411a8493013a0f2c219853d140e079c05484ff277a2b8c51c8a7909061e4414c95210b5602240c389ea846b137ca644031813a1d3404e81fd046a00c45198ac524722772018c09d03fa08d4ab4809d03fa10cc3618a5d214e1fd43fd878d22c600c41368a5d052e285454f82e7071d08d62198849225a08d48538ac4846b08d44ee8849225a51d45004235909e2124842912d0f1a10cc12a94752832293409a81e9065608d45464255909e2124842878d086628cc0f4826d14d608d624792c905de26520fec4c50996131c02e8b148203565c52e409d82021b9408086c703fa027429e8a07153a273c12a823709b22a34963829b121629ac11a947684ab07a44a9863f0efd08d62e7880b09b208d454641a5850e2b0a080c1a50996175412a81fd0a7a281c36c884f0f1a04042ea89f113b9069612a81fd16522b142f683c3086614f4503852d0d860a145938601040a28540f486f50f26306c2b786870f1e4f0457187cb06f20e241fe841d162a127426d81a501d214aa142c297086614f4503852d0d861a142b8872f100e495c50a425583fa10cc29e8a070a5a1b0c12a8b29142a0a5c1428b2713261a148fe4285942a4bfc30384330a5a1b0c92c93c115c6) (ReplayFast.packedGroup 6 0x9c9b6810f1e361cdc39580230436019a00cc005009e006428e8fea80333204002804f077205bc7f48157024e014c3738feb02d611ac00c801d06ca501426086750b8216fc0a4824d257500660b583b902de373c33985b70032003a027cfeb0092341c7f2845d000a013c03d8e2d01aa1fc43aa8741000a066c6078d6080b3055c002404f82ae39b2024c16b000901161d4839f1fca11c47eb40059d8a00140228e6d00923fa40bc8d07235601ec716810d2719012603d8e2d1fca043428584471faa012402782ce80933f9403d8e2d08ba117c0558fd6808b00147f28feb1d8a058c7f4850b00f638b40d38d6102be21846834005812e3f541dc8feb000a145c7f48fdf1d8a04ac0228e6d030a016402486af0d4a06dc78840499d8a04ac0028feb1fbe145c7f480971faa0164025850700f638b43cd845d021a07143b5803719023fb41d788191e36031c3f68641003a012407c405980f638b408680370d361a2c34f8fed039e016408040498cea01ec7168c810b7e170493b8f1b1fae0e8402440979d8a0014025850700f638b404b845d0f3639b4022c15f0089025e0028fdf074e3b140258507025601ec716810d008a07143798cc10ece1dac10587b70faa032c2168fd706be0fe41b88d610af202b2022cfeb000a145c762804b0a0e341c0c2807b1c5a04340e2876722f64dd40d38d60800b04ac7f5807b1c5a3b14086803719023f7c05e80050c92194423584a710ca0e741da83bd1faa3f5c7f686b300520d7c06380971e35001664080051f42160434f82d6800b3f7c067812b00f638b4762810d006e00142538865076a0ef47ea8fd71fda00a410f8044800b3b147ef80bd019e117400240cf9d8a033c7f4850d1fbd033e762804b02563fac03d8e2d021a32040c48fd7019e129c432839d077a3f547f680b51e36031c7d08351069a3d7c7e782f104be3cfa067cec500f638b40b18e6d08ba0b3c0bc87510642341a002c07b1c5a043400240cb80f638b401b8c8100223fb410f88191f423c6c063c581082d004603d8e2d0d5e42fc0084005838a1d9c8bd87650e9e1e6c9968e6d000a057c0468d06818b0bc47e7870f1e7d02be0258ec4815b2ffc1de8fec815747ec82b906724ee4c343804081817a0eb4040409982e6341a03dcfeb032e02b48d581ad034639b40928ec51ac202647eb80ab1baa044c069807b035e3f3c1a78f5f1fbe4e4c39f874901e20ac48ec4099824a02b4283809917b102b604c8ec5034639b40d68d6103d6044c08f8dd48157026408f40599f42085c02c8f1a813311d47f2847f1fae0e8c762845d013246ac0404099815e06b46b0407b835e196a039c3031f4101667d08211043e3cfc5d08fec804f043c01b8217004e07940ab816b1cda341c02a82f10e4e3cfc8bd81931a2d0156056805183363582026cfdf075e1abc7f64049804e0ee40248ec50096320401b810d009a2194095850700a239b406d82bd1f42085c9c24051821a00dc013938d270a341c1058215007a03247af404d9fbe0ee40248ec5021a00dc013804b009a336435785171fda3fa410c8100809b37540f28fa1234a4a4c3e4404b817a3f7a024c51d1221011e0c68d60808b02f41d0941a804708a402a400b809a317c0228b2b0a5e14b4633804b18d601445e7800b004a009c0118049056e2ddc5fa8b3b0d1605e46378c050ed21f0c1398c770d4a05dc2db400b98e6011c0d3800a808f002c6338047172a2d5c02c8b7701a202640398b3b02ce31bc0238b9501a201445e78b5718ce013462f804b18d60ee40228b2b180a1d943b387bf0e9e1d1c996893108ba0ac4055807b18c502ae1d080e480f747ec82b848320ce49dc9d284090e020f9c88982cc80b301445e78c67008a057c0b18b3b18de08d49ba400b98ce011c5ca8bb101aa002c5ab807b0131002e0288bcf008e2e545d88c67017a013462f800b00ea2cec02c850d0f3611740558c6326aa31ca055cc6700a22f3c02280bd009a317c0258c6b0772011c5ca8037027a082c0678bff185204c4131826105d5016602680c518bd002e0238b9501aa00dc29985310e36002c3b3876100a22f3c0238b9501aa319c02285a50c76169c60281390276455c8b584aa80a3319c0238b95006e14cc29880511762035402c8b3b00460c5202cc04d18be012c635817318de0ee406380510a5e0f9c639851d122204fc374820517d501460268c5f009631ac1dc805108ba244428e8c7280a3011c5ca815716ee034401280370a6614c441d87510e36056459d8073031a2d5a025c051179e319c0258b77008e2e5402c80d505d101666338051179e012c5bb80ab16ae0164065815706222ec202cc05918e5032e0238b95006e14cc29887f10ea2032c38d40ab98ce01445e7804b16ee02ac04c80cb80460c2a04cc0b3009a317c0238b95006e011429985310e3602643a883f707f203f4631845d23f502ae02582ef16ed012e0268c5f008e2e5401b802501a231cc025845d08be01646318b5723f602cc1fb809900e601ec59d81591761026629985310131012e6398047172a034401283ad006e14cc298883b0ea21d6438d87ef009614246378173167601cc03a8b57034e2ec2028cc67017a143c0288b7718e6013462f80ab1676112c062c3e518dd02ae0238b9501a2009401b80450a6614c40e287650e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x404147814313aa004c559414389b2050c4db86a713c1050e26c833d002629246468ad0824f136432a8101138e2a240a593ed143904065da81010caa1364546810109ae1364500811b0296293208dc4d900ba042c5894101828e023c0a594a50caa4ba408089eb14f228e40858ae08203135c1e792e90202487421e843f0ca2529432a828f0236052c09389bf119e232c5138a5b027f0cec0894127892604fc4e78a9d018220b43f2857f024e0a6a09fc66f09261b1414c82c3027e049c0858a0e827f049c592413d81fa53cc4b58020824f17941f594f323f61d0c010411b89ae17941e792e90202487421e843f0ca2052ca528655051e10741f594f3153a296c8fd802109261b14337829905861d0c592410189ae052c32a92e9051e2774535805d146604040d289dc823328744db81d31491044e11d86c50bda107414390eb0ba620ac41990790efa130c391831b062e0e1c1e083c506ae0a8c1508aa710ed0146218866b00a1043e1ea8607018503661588619279631d2046c5e9161d01de19f8bda80930ccc19f93ed0c0253f414385d30bd64fdc340885f10c6018440587230ade43ac17b83570a1a0cd450b90810092137c13482591ecd018e08785d3050e1a0419f80610bd64fdc42f880b21d60ebc431872310ba1e5c3c093ed27aa01dc206806306ae18cc11e823906120c1c05e92510e4e45ec3b7808d01b1043e9fb885b20f245d49f6810f01722a448648a4e821f19c452980b98bd6043c05c93ed29be293c1998a1e81734fdc431872310b641e442f880b0f02043c19a832f12fe067c5484077850e174c2f586c10fa6018c9fb8681067e0c2442f885d240a1e0440587970c5e18cc206838721d6494405c80770bce4a8a087c10f0bd64fb49fb833f116e22ec42f885b10c603e4405871f0e46505c875850d0911043e36786eb0c1219d408787d300c615bc1808186821f0cbc29c85d30bd629c433f84e4821b042c3728a9282170a1c080410586020042080c30305c903f62c1856b0442439a006c00d0ac903e614385eb10be218c405872321d6516c43440f386ae0d4c30780f18c2204640e888bc81cb07a482f9435049d036e0aa8a7481b307bc12740d58286021e052808681a31c1c52140cf8d061972065d53b03b5031e291870705b103163468224818317b487540bf8c0a438a05ac2df00b502ce1038020815f048401889f6815b1a1c8f184ac80df12740374025821600dc0128be48157343c3058d0a81332bfc0188b1e812f3664732844f1cc1022e2ef83b9077a1a82040c5df07dd01ee33f84352412212436b85950b3647ba039c4930cfe054c3ab87e30b42549a037c1cb0a5101a619b800480b315b4884856680ab187421d40538c961912028c6c50d31013e340943c809b0d04547404b8396191a024c6c71215011e118812d052501163618160807f1b2c0794029807e0672013c2db0b12193200ec5df07d5006618f864b0ca6052435940118d1a00bc35a400b83020b440c24005800a02bc7f58051000a02cc7ef400580163f9403d8e2d000a375406880111fbe46ac436849302ba05cc7368d0717ba1fc2008c00b1fca00146ea801108963fa4a50807b1c5a0f947ef8d07075a00740138e6d00521cdc00c402980163f9403d8e2d000a37540858744804f03449b6918d0fe100760058fe51fbe0204762401180163f9403d8e2d08be3f5c22e800501565282005c07b1c5a00146ea810b18fe002c0038507003a3b140258011038a1d943b3874f0e8e20ec49884310cde0a5c18292ed1f421e2435782b904323fb2008c007003a3b14025850700f638b40028dd50216009401b93851fbe001c00e8ec50096141c03d8e2d000a375408583a1075e3f5c7f681c50eca1d3c41d845d002100760e580079fbe01ec71680051baa001c037839d07720ed41de8fd51fae114422284531fd2009c41d8461003a3fb47eb8fd500f638b40028dd5021631fc00580291e7e22d405a8f1a8053042c0128bf30e8e02d43c98930804f3fb47ef807b1c5a00146ea810b004a1d443aa8747003a225c3e280691e7e3c6c7d081d712620ac4318401d817a02e404c8ec4800f3f7c03d8e2d000a3754068810b000e244422e80fd0eaa009c00e9270804f01ec71680051baa042c012803700861abc0338fed017e0ebc1ee401d856201ec71680051baa042c01280371f4246940118067017e086c396939b075e3f545bf8fec800f3f7c03d8e2d000a37540858ec5000e3fa460287650ece1d3c3a3883b1262117466c8072800f00747368fdf1d8a02f47f58007123a06a47e740079fbe01ec71680051baa03440858025006e04c466c86af009a062422e8fed1fae03f43aa872d000e082c10e8d6117023d7a00ec005026a05fc76280051baa3f7c03d8e2d01a2042c012801d08ba03f43aa87411fd611c47eb93930116358410580c10419007666c807b1c5a3b147d0834d018900669ba8046800b3f7c00e8019000a05bc7f5851d02d608aa00ec00502de01247f283ad1a0e02e443680591cda4db439c87d7084e0fdc03d8e2d0e6e1d4c06a801926b23f5c8fd83ec803300140ab8feb00f638b473680d500321174002816b1a0e01d47f2807b1c5a1fc43a8917b00aa023200cc49f000a055c73680191faa00a403d8e2d006e32040b58d071fd616c402280551f42) (ReplayFast.packedGroup 6 0x4c56f418580262c720bbc013158105be0098ac482d7004c5944163802628520b0c0131149057e00988a082bb004c54d415980262aba0abc013160105460098afc8297004c591414980260cda09ec01314b9049e0098a368233004c520410d802626f2085c01313e903f600989e881cb004c4ed40d1802627fa061c013139902e60098a0c815f004c50840a180262bca046c013157102266848e2f1e3a3b1c7b08e6f1fde08549c84041808209240fa832d07b20f6c156802080fb368c6e9850f1ba101a6050927a8067004c0344015a0ce1ada009cbb50026022404680150e9a27ca00ac0330026022404686e5138a004c044814b136a4fdc00984d901120cf44f6801510ba216c3cb907923a62d2c03e86810b7a22ac92e408d8066004c046814b09b202bc3a689fc815f13644db843309b20cfc34093f710b6157c37289c6811b00cc0a58433098e082400986e504ce26ba02ec27128e900ce26f801300ba284c04489f7002a27ac21986c30dca273c19d829d0066283c2978685011a277430380a9029626fc3379565060649ac17d87a906a61e748ab81ff050208dc13c408d80261364500808913ee131c200814b137d00ce26c8a010d1a02244fb815513ba51d420e85ed07861fdc3e583fd06f2052c07e80ae802700548f0808d0066052c37284df0026174c14393ed0bca022426c86c7143a286c50c82a9098e285c27f807f1f2102368f080330dca052c3888bad011213645448a8104ce288a019c6e502961c4438380890066296c54e8aff0cde10cc36280890132296c26c91750f3a012693582a68067052c38386e509be13640198a8d01722932019c14b0e0e0224019814b0e0e0a1c2e986e505520124519810b14d50126383814b0ce2294c02484330d860a1c2e986e513920234337810b053614bc2f4868524d61e4c41686ec811b289c52b823b024d0126018810d023500ce52180e501a200ca00ac74d011a005408c8bb501860ac402484350dca04f40188148807714b401d4149821a048209eca13153a2c7c296866d2875030e1588049086a1b0c22e8677279e1b94a17837514a604f4061815106da2a7459284c70cde550414c814882a3117415883750cee50bc09e839701860db424984c70cde550416087dd0fb244b416e85ab077e16843708ad713b90526a1887d8823700c452841198236052c33b942f002a11745da8375027a046452b413d93921a2c1c980fc8233137c08d91ed002a23ec0a58a27137e08ec08c8d6d024f17a4370879f22e9046e0a5801502362ed4528411b829600540248bb5006104660a584df002a2ed402e8a5a80930224024814b01ca2ed452140e589be022437291e100ba1c1c57f89f715ea2a1403b93ee809300cc02480d18cee02248b9870713ee1c440858afe809319dc044814b01a245ca019c6770112137c8b988fb0e0e2a1200ac08d08ba0224363867f0066178433b814b0092039426f942f14a645cc47d89c50e9a0dd454085eb299e174c143885f002a1b8420e823702362982072c67708ba03948b980c306da046208dc53b0195046621a867f098e19bc90487d92a8103963a686770dca294c8b98a23135e17aca6784c710be07f48f74049811a0cf408d808d029602242c381190e9a28fa019c6e50066023407295570296217c4058671135e287c26f8a5300ba288c970804881cb00cc04680e5067a046e33f86f110b6442c10182dc81cb19c407281190112052c51f41198cfe0cf437888630e46216c83c885d0fca217c40587810112124c2188467033e052c4da403380660232080c4230aee1832065c0a911e100ce33f86eb08ba022426c8493086219bc2c385e509be032c26380450f9a48240df87d92a8249cc1b682b316620fb48a38faf0a0a00cc29286ad1f7d032e26f85e501121b9402e86e9138a29f454092c70093012414d408d8ce2052c5da808d0202032c072c71122e5032e06585e501c9032e37280ca8203022426c8aed00622c22046cbb5029613642f0874d01ca1b940658a8d0bea0232065c5870195039626c8a4d09be1b9408c408d8cde117426c808929ba1b1414c858714022c3c11d852f0d061cc458985d30119032e26c8a8d138e28749f68a888187022411686952389023626c8a01050e1e0440589532ab615bc2c1808d0c1d00ee343803a8173004c08d403b8cda20fa01bc03b006e11a2044c3cf09a61794a5281010172022432a81470296487421780c303a64fb450c40c3938626cc14c866f0872279430080c280c7018c09040b98caa02e404489cb294a29d205cc0b90112272ca5289e68173040419e808913960a3ca528a350a962a8a044c10109ae032c07285e503a6040490e843d087e194432f814b0bca049c33f80e5228221743f280cb0112135c35384930afe054c05c89ba81cb040404484d7236a21743f2921d087a10fc328865f0296179433f812713961bac26c84930afe054c05c8b0a8197022426b8655020219fc09391b510ba1f942f2814b243a197c328843f087a124c2bf8153053602e61bc813c8113135c32a8671020219fc4e5828f238252ac0a581491382285c53382870ba617ac8a0885f0e761e04405826b01ca022406580b88293135c0a585e51396040414781490b0e074c4d841498b0e28ba0a1c49304fe2172093c14b09ae529426c805d024e)) (q (ReplayFast.packedGroup 6 0x26604a8041018e01a402484cd0cc251ac564888b154501a6a46804900d2025402084cd013202be3308ae081330104283843709ee0f3c15e4069812a0104266898c8097033c36a4049815e012404a8041099a199c0258a81018e1b5453395191091012e024804b026a025402084cd0cce49944128069052a1b542cb884f109218d489680950082133421990a7018e51ac04c8a2e814b10c49764099812a01042668433214e10643438aa28093012c09a80950082133433386d5109e212489680a501b6418c0208507012a199c35f92452aae2bfc52d80990866012206dc041012a13343338a81153a10cc85392fd0566036c53340a5812a010426686670149012e02580af812a01042668667291a029636a884920c609acaab8a9c8097025402084cd0cce012c54086d51092418c034955715fd01a604a8041099a199c36a884f0fca1afc063946b155a2b2421884930afe2bdca368a3f0bea185a025c095008213343338acd0da9010602088932846025402584cb0396029403480e9153a19840378ae080d302542658667064a53fc8c182b714ce29d442484f100d20f7a052c145012a012c2658343091a503c14a889101d2026452d80a50606136c7e1404b812a199c57f89f3012a460c540804f00962ab204dc0c90301010604a8041015e493c424948d225a01040578ae9018e026a020c041151202bc04a898d1625033e4a08848808302bc04a866700822ba40678b13044a001419781ab1491033e05780950cce0104574924f109244b41a380af0dfe08e404dd0c31565010604a814d213e135495f93d100822924568833924622124831913516261bec04a86bf257e0534910909f15a210bc3288a4913fa00ec2ec9211160a214442485e31e2e4584831810f0ade160c0f0809a815f02542658ae9098a27f4940884920c602bc58980cf29722b42067d1b5287e2aca057c09509965234574409b812a026c56188d51575026e25c91b51649025604a946b02d6026c067815c813702540578203013605440c2850109fe05ac44e8176830b0254057818528d608920c2c09509f206140b540af8312057404a80af0e1a05ac04d815109da0d0caab8681067e2174641940f038a0a5c20c4189815e1c340b580cf867a033c4114185867e0d0c80640af80de025204dd4bd012b026c04a816b03c205443618189086a02bca3681c5007606141a38145049218140a7848d0297192c0144095813609141a1809503120b343758687044a0cfc378900d10ba14143cb888103fe32ec83a81c4812b0624166815101361a1c0e5814500960d0c922848d02ee071414a86530be646d41e18303067e217c42e87cb0f2e561417e81ff01f606cc04a840306f20deca05814a859b09ac04dc09b02d60624343815d06821bc4067c85b20f245d4057409b9126080c0c48493291a080c063817702ba06240a883c30d0e026c16e80cf17561fd40a5837900a2480c0c240b5816a0b6a165c48321720fba163c167290d029624686530c96072c0a7832704921b3403786310c4a06cc052930900410b0e0d1833d03490b06396874b28860df2155c21b02c607a409e42a1886a00ea13ac5051f8d04be33281e904e900f615582a0800f072c3568007005e424c3568007005e05c4097817500790af611284bb00090ace159852110b6554a15dc5911126093c2c8889314260aec267940f009609fc4df89dd25322124896919c8577224c4e7866700de27ac218859885732154431907c82f7070c21285148273523412b89d3112627b42a3870b13e618dca3c40759dde0e540b4817b02fa18ac6f68d1901a601d443b87370e661d243ad8b9702720ac4189803280a314b4028420f8ff247ec901406580da0194250820e856f132c92740efa0fe214442788490f021e3484280ef25910ad648b885b0c72456483e42b3a2161c7c16a42ad8a024eac0ce89f1158d0a9e51581b713e228ea151c2a303fa088c361803a85471afc265803b15c90a8632f82ad0a92008214cc6890e1a4452149c80b0f020a1c2d585a107860f241c390eb231e440a147c33f27a90a2e4e292e5138109fe0ab827f150a199ca2989f684ff515413f89f681df08ec2ec80ef132909fe0ab828b109e1e3433482970606306c1c781e515ea09fc0ab8aff13ee19a415885f515f65174ac7427f84fe27da145d07f02ad09fe0ab8669052e0c0c60d838f03ca162a05bc297057500f695280b7007909e60698f2d288509ce24983d2815b10cc09080fd0a5a19ac0564271883a18dc06089de813b34ec6b1850f1ac9002e0a3800a801f1b2c04e800e84d748740a3865f091909a635f92348027004c5fd426180260a2a0c3c013030d093e00991f48137004c04d424d80262af211ec013198508e60098c3c846b004c95d422d80261aea115c01322bd08a60098912844b004c38b422380262c1a110c0131355087e0098948843b004c4a2421b80262c8210bc013134d0846009892c8417004c534420980262a92102c0131461080e0098b1083fb004c57541f9802625920fac01312c107be0098a7683d7004c51241db802623aa0ebc01311cd074e0098a8283a3004c56541cf80262be20e2c01314b106de0098a4a8353004c58641a580262c520d1c013151506760098ad28327004c55a419180262b8a0c6c013153d062e0098b268313) (ReplayFast.packedGroup 6 0x3161a180750bd6030c19c93e110be202c87585d3050e1a04030856f0cea019c132806f0d1a061c0d186b1061a1074106820b09fe2622043c04d06860d2403a85eb01860ce49f0885f101643ac42e87e50d0207bc04380c3050e033c0d18067083a098c105815306f223c2043c343009a0d2403a80c306724f840ed81d70a0e03e203ac343031901361a48339018a0134067808700ce022412f826301c603ec0a18163042e06940898005102a05bc0df850f11e201d408b820116c1050e07181430269056e0dd87a2828717ac895885f10b6218c3c0880b20f21c8c0cf413581a21074072943f251e23c408584ff06f201cc07e40fb81f617ac34093e1053a217c4058c8f0c2103ee0b18217034a044c2e9917502de1e7c40586110c2617a42b787010315021e1a4804d018a0ce4043943f050e058c11a810b0bd6203c2199111095616ac971408785020ce407d94bd291648740a381b10ca210f4043800f053e0a1c090c16301a2039407e80b902864f8207dc28702c60344072889d021501360268287009a03141a4833901f6141ca11909d04fe03ce10b822104c205bc11d85d30d8a0f0c26187a9105603ca07dd4fd009b03141a48163009a05840af850706721a049f0829d10be218c405872301e317ac647835706a603c4030404d82c6013409a80fb259a042a07dc5eb06724b8c2d58237009a04d464893e110b6442c42e87e50f2e0a743408433070619ac0e5812102b607fc13782ff01f606d427884ed0956039407e844908c616a41bc92030171056e14085072a0a246407280b90b5203f40ad8136818b0ce41a481ed02020ce40628287057608562668a00818b0a1c2e886d71092421415d83190cce455c94d8a01026a16ac4f580c504b609fa0f6c349067219d409d81ed04720aec2a7800514022154266872306a64a6c180801113d507b619c829d29a504ee19c8101a7c2216c38f854e81a7174417b882b0e3e453a05dc667229e47fc93940b7879209e2052c33d056900e68429157047e09042d1859d2a5e20ac3d48795053a0cec35f830320ba095405b8c1b05e60d4c05d80d3042a04ec3af87630ec21dc43c381ed051a02940808db70e5a00e417c401586c64da400a426d86060462014c609005101061368040803b007402040138c12004a040c0810081022e0458040830f18240c3424f896a010202ac0550081091630482be804f009c020423d8c120a12051c0a3008108e6304824e82b718240ad400180020102119d535008108962da80408433545402041e383c60102101c35d008107560ea8040839b073402041fb882a01020f9c3e9008107a63048d8883c3171402041dd8c1220420e2c60903b906e64ba8040836f07ec02041ab8b920102096c12d0081017e02f8040833354f402041898b220102047c08f0081061684780408307548402041818c124f720bbc905008105ae5a8804082bb435c02041518aa201020a6c7030081052e4068040821f369c020410991c20102074c55d0081037630493d881b7162402040cf8c120892063c5850081030638a8040817f187c02040ad8bf60102055c5f9008102862ef80408133176c02040978b1e0102044c60920a501e63138040807b1884020403b8c520102014d1a7048a06e43028345018205140439265049200a4355803b050a033a01dc605030606e41a280990ef2066c9bd81f307c600f2014c03b028a053c1a282490c0a0914a3692650c9600a4a008299008202fc454865f28d6469c0dc80c10d121b34a2f91db0c4a1b4c59680dd01321de4597819b08b60424a3985bb107a01e4044948302fa025c7c08f051f1a386c67c82192721025e144834f01563fe49c88e32811301e404480971b8637040be850f271a339204bc287069e04844dc8db4811301e422780891ee221c40be938d19e9022641e8857069e05f40444079994201e4776844f1dad01e66d7844f00f23b8201dc605048a0d14a36814524ca192c0a78249005250040c185cd0532010405f88a9052a51ac11981e10182025c06380ad0216074405081fd086207a42498c01007502b636180ad050e03a406d819d0542088a074c6c304120a8404640db87860bdc99c84ae815b1b0c05640c7836e08f408c82a90409025e14c804128d608cca3681e1018212244288849101644b404b9247147609c45144097808203043028299068a02fc454814524ca1224424912d018e0a1c42a8723109e1e343338183060602dc1ad80ed037e033c73383e3012d031e9238138818307841198345018e02fc06084cd008217440dc814f0c0a1f7c1978145049249943258029046a0ab415394dd054503060a78605018e02fc3ef80c101a206740fe832f028a10d40db824924ca052c15140c1829e181405f8041098e0564085841d018220b43c6832f028a04641249265052e0c0c325838f00520282067c6ff018e1f7c02080bf1152414c0a7924524ca476c083945f1b125202063c605033102fe0a293ac801b194c0064073898e01ca057c2910345012e1a0804a81330d1405f40958d0213ca034c1cb026d012e3ca879720f2217431c4049828e0312020c049012a0104266866700d20264057804b15fd02be04a80410132031c02484cd0a4202ba063c433008202640248095099a199c35f85210daa213c424912d214e2b0c0aa92f9096d))) (q (q (ReplayFast.packedGroup 6 0x1314a5c921d00660484328843d01aa003c300820700b100d63d794bd01f900b60128005005a063406187c70ba60a1c17b820b287e0f2c30380a903a644bc20984ff06f201cc0f7402d804a141c0678005017a43a4005865f0022058c19f8821243a042a014c433098e0a92012c0050052095ca4680250416074c44981a304e651ac0f74025800a224c01280d10476095c014948d1126064c0fe83c3086617b4115946b006a2134296852f044606a42c1802c806b067411d856f005a088c296841a805b174c0c98227251647ec0f2920312a606a440f877a804b001412b802d004a00d4072803f0ade4a2c0f28724807f0014a468257005a00d40ac946b012e039c1a484c706763f2c7b29001200605d40be81e91a1a06ec04e4035a91a51ac01a821d043e04fc0854035855209cc2e980fc805b0014a468257050e0394085946b04e603f2012cb45000a5234012833b003d0096002948d04ae0564072808d086614b4335946b2876082200fc2a9043a087c089810a8017004408640058cce55ec424906327ee007c002800b0ba227c413f401f8cce002c002801f051e09fa00fc025005a007c28382bb109244b4428829320d100b62e882c4804b199c147401f8ba200fc26486d71092418c002801b019e009419790e900224fdc4df89dd005a4394440801f13d5009600280cf0066174401f84c90dae214c3908849225a009400282b100ce00d453c924720d200ac05b80ba806b00140678a6b0152006c00484ff006a091a033c5d10992031436b403f804a001400d80cf001600fca078675151a02bc4e385eb00f6199c9778a6f0ade002492a403f800a033c00889b70cc6280201ac17102ea2e3a012c035000a174401f84c90a421b5c42780250cce10cc35f9533053a48cc12840258ba2001401f84c9004a1b5a01fc667007e011ea298a00807f132c4c64035800a00d455b853913a900d600285d10992148436b89dd004b0a0c4244005801600a412b8025000a00d401f88931456298c334946b2a662a8201fc25711262aa201ac005004a002c08185ed005200cc09c870d050e28ec53d866901de04bc97781e528ba2b92002c025005205240028287007e10740128257005204e44d889c128d619a4a9989d0800b1a24a34803f04fa001437c86fb084a107421185d1099a1b5c42988550e421c8c033809b0a260d5c1ad8035033606b41768dfa806b00d40cb8d3d032e08f412c82ea806b047474d8ebf1a72022401a93df19de059c0bc80c903020f9403e80470b96325c43582c0813706fc287855680cf1074180835b0a1e3d7411781dd038a16e201fc03f004a001414092cb0df61a2436485d10146034c66e80dd037e340c66e93df0d46037c6ad81a702fd00fe1a48f5b0ba20a1c09c8b9f069e3f22012c0250fbe095c014800b0ba251ac01f86d710924214033809b02720a1c069917514c1026e2e880e700521a244d4867501360a1c2e886d710a61c840bd88550e462124896884f0fb6214440587810cce10cc91190690b5616841e3895304a64ebc881936d0ade1cdc35b87b9060248641ad850f08a9026e4e0862313a1019e2e880290fbe00fc36b8849225a2144a6e866700ce41a497b829313a9019e2e88029007e1b5c424908514f645d409c403f899a08d4057866728a5002ea4680e12846033c00d832f004a1354005809b00ce0a1c01f8171212a085433384cd27aa0cf44e3409b828e038c012942301360b440b6809f05c6080411886b8813f52e40a3809f023e06ca04dc2450392026a071c6530cbe04a4260403f8c160a1c1f683ff06da0aba005c4d5028e508c06780e10036009490e948b0cbe002c0cd81c902da05c49508245007d002e01281a10016037433c806681c3508c1358033291a033a05ec02524d102ce0b18287254a424c171806680030c7c35c82e101b60764000401f82aa362a00dc0cf0009003600f801b072e0034a0a40a3899a212a04bc4930411021e051809703a901d6017800480a700940194019a1620e340594011850e019c04491d900660d0c0a78329028a123432580890022014c00c810703d206ca034c033004a224c0e59423010e01a403a833b1ffd021e01980250cce02f4abd8849225a0a3c4e78a85050e46740338a6b0112021a062c84920c64fda05ec4db0676199c80584cb230609fa03ad423006600940e591cb094a1244449850700d20cec767807502c609fc14380f3010f4fe427880e1297d01d605e833b0bd653f40af816101fa042c33f8757053a263c4a083a10fd21e9c41481f7051203c2034c50700c3063406181d703b617ac19f80f92ab101362768136804b01840268349067219d41a18069019e009408089cf000a199c0829124804b0d0c1a4806900c21afc0268339056204044e78a79151a199c94086870862133489286e310a2213c42480bb06020c1c3c087e501da00942d1859f12a61a7439740258386133405d8667050e4bbc67083af004a448a034c34900c201a409d823880d301341a4806100d2072c03a84f129ed01d61a185072846174419c8075050e019c13180e3010e17b406289f11509031615c912b0f0a103407c408794be1cd453540758516273a034c4ed00d101860268349067219d403a83430186174c143868127c20184431856f0e46021c06280cf09da04dc0c381bf06b1) (ReplayFast.packedGroup 6 0x13fc0ae800b0d7e00643338c190866213c3ed845508ae0db407681df02a2007400f82692466171c03d401d800a00c40de80a7021d006e004800b297a01f400d838b0031006e00580610cce514c01b4017806a45d403340158016073c12680288023006400580290786099c102400f8016082c02e81d2800f0014020802480030004002801c80030004032802c8003001c009800f00220004187802c8003001405586b9010e03dc0998001107206bc8e84001800a03a41e58000800f001400a8675002607240e38017001e1a340f180070d65005e0028199002b00140e481c70259004e0028022801b001400682030026036c09693790126060a009c005036e0e1400681d503e50036006801909fe0014050868d015606dc0878085002e101c041824304250036035806d0222001405080ab001a1354a30807102ca01e2006c0050796028400d806b00da00640558ad7002a120c16581e1032a02440bc81670f32102c010813301fe00340d78013017e536a006c005002a01ac24181e1014201b41658179032a328c04883cb015607cc2d980b500aa016400680d901363632010c005024605ac0374015800a01b40a880db20ae005418785f480370014010806d003203a401e80c7000a028408483cb00fe164c478801b059610140b991aa807b00140cc4021800a02ac0dc400b800a002c01080ad037100860028047001201448ba879d0f1a002c0d581e5004200f43378c1a80430014010800b01b603540754021800a002c0d581f100a60014023800900a245d43cf87810476002c06d8673015a061400280ad008e002402891750f42444406080190016054404c859b06e6035401082dd028201c4021400b80d2011c296800b00a619ac218943b000a016a005c68d001601a4023866b009a015c028404d8d1a1b148ba829d0f3a1e84888804d04f6010a026c00503120064a3a8433009a48cc027402d800a02b405081770059002e0028069007a19b4005804718361e24842917500b70104028400f80b6003a027c15d009d006e1e5801b11e1016603d8058804b0cfc19d8050801f0064012800f048d002e00582aa80fb002c13f407b8016046a03bc00b00ed00c6005803080f3002c07a4075801609da037c00b171901a6005821a80cf002c53c4063801628e2030c00b14d5016e005850480b3002c521405380160642028c00b0319013e005818a809b002c0b740478016058a021c00b02ad00f6005813c8077002c51340378016277201ac00b13d500ce0058a92804f002c56c401f80162c6a007c075004a007c0029093254a02b401a8233000a0284007800901d2098c21d8225025a049409581b502d2009c0194035804a01d4a45800f201a002c77c834d04e900b605080ad03aa01e2012c005038e072409680a1015a00f200fc019003e071c292401f800a073401d8005003e022c0ea401f800a006408a81c7039a1ae401d80050142010c9e18176803b0104019401980160014020801d003203440d281a305861a04857916310c65404ab081928033002c00e80050082199c00f8a8d138e0cfc2ec804f21b6006200fc6672306002c3338046803b002c0028041003e0094333801c804b002c0028041034a068c8b380050082068c42d907922ea034200fca8d0046007a00ed183000a0074011c147011d007e5378a7b034602bc03d401d801600740208a8c803b002c0c781a48037415cab7401994c6057414d401380be00640a54011a1264a9400280ab03f6004400981510356036c1ba81b900461a5c0f380cb08164d9c00280db02a216ec12f80d500b605040d94013879644bc00292a5212600441e581fb0142003c06591b30816120c00e8195058e06cc12f843b1732311c1788c1080230f2c5e281b7035a0862007c6ad000a1abc074824f007600440c48cd9001e4f0c1f0400f800a1abc112800f0101004600286af044a0074007c00502620ee40c484a6801700141a4814c80130104002c025000a002c11c80cf0bd6508c0e5804d001e042c07e90f910ba00440618009213a03941e185a90172014403185e3041d0026002800f004a002c06781cb009a03f411c8011018617ac87c88630e46217c405815f02c2002419e867f053a03c2008c025001608e42f58005019e508c007810b0396013407e90f910ba10cc00980bd021a05141a1814f01aa09240668094801f009400580cf0396013411c8009000a4fdc42f885d10b6218c3c0880b0fca41e4391800f086219fc01b885f0f02103419f80f8801f08440cf93ed03de02f4093400b801e002c9fb833d0012001400881f503f203e40684011862601bc034400b800a00240128061017a0d0c874800b052a004433780d128464fdc340833f190e042a007c005004a058c007818d017a0042007c025001200140d2942304fe058c143909d067603ca004c025000a141c067800f0036007c00480b2803f00140128507019e00b4189800f00a6058c143833b0c362052007c02d000a003c01a833d27c2218c391885b20f2442c42f880b0f0200fc14385d3033e007c114403f81ca51d40854035805a0cf418980250a0e033c0028053015235a40ad81351ffd003ea1f802d067a0c4c0128507019e0014007803500a6135480540358dde0392007c02d067a17ac18980250a0e033c002841d2252217c40590eb006a)) (q (ReplayFast.packedGroup 4 0xa6c33e80290cde211c06b80448027000ca5e80130002006419e8521002a005c5148a952251005e002800100321484001815d147a19f42f78a96802b000405280138002006400582c9001a29842f9801310b65562009c4bf00310036ab08002801752f4001400980020b2400c4003801a00240128013000200640068009101e1fa4001800f03de0f2c8468ad68007001400c8001101e1fa4006800300be0de434086f110b6054c00d40038026000400c800d045a000c00a83f70015000e0008019001a08b4378885b002e006c001800b801a005c00080190de2216c00d8009005201cc1df837915ae002a00dd07922ea03f200bc0130002003400481d103a619fc19e86f110b641e48ba810a801b0024009800100321334164924f1092418c0069261131a29b2006c01300ed002e1058bad01c900060028001001a0104002800b00323064427878d0fb6212433384cd0d7e01d400b86610862550401d877306da05440194017800a002c00c806300ce306c19d863d28a647e40f28039035600c4013400d8016006460c8849210a00040068009002d00360058019099a198400280190016133460c884f0fb6199c93982b110a61c84424912d0046006403e8831095a00ac05b40018016000400c94bd00fa133400d84ff001a1244356802f000a) (q (ReplayFast.packedGroup 3 0x62400280410006001c00680490032002c266800104ba001400c800300161334004815d000226344e2882f21c20f32004c00d0006001c024800b00020064266800918322124831912901610026004800a801b000c00380490016000400c82c900ed002e006800700061a3413d8019004a0004007800b2252216c83c910b22ea00fa005c00100320564407802929aa44442d0824b007d001e0008007067a0034003800b0026000c22e80010032004408c826d02b222c4340804b24ba17cc0e088c71b6e0904971401180260042003c0050032004c00581d3000200540098006802b07ac0ed81d70006203c888800f02ba) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31163 : (runProg 6 (evenMask 217) (s31163,get4 s31163 0) p31163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h42 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u91 := (R u27 Z1341 27)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31163 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7787,(R u1 Z4 1)⟩,⟨(R Z940 u23 23),(R Z5177 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2002 u47 47),Z6383,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7196 u104 104),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4158 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,Z5562,Z1182,Z1182⟩,⟨Z2234,(R (R Z6568 u30 30) u64 64),Z2234,Z2234⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7391 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z523,Z4528,Z523,Z523⟩,⟨Z1394,Z5837,Z1394,Z1394⟩,⟨(R u79 Z2446 79),(R Z6839 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3260,Z7501,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z700 78),Z4688,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1789,(R Z6158 u47 47),Z1789,Z1789⟩,⟨Z2693,(R Z7033 u64 64),Z2693,Z2693⟩,⟨Z3531,(R Z7673 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7819 u104 104),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z5335,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2040,Z6442,Z2040,Z2040⟩,⟨(R Z2906 u104 104),(R Z7238 u30 30),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4181 u86 86),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1253 57),Z5718,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u124 Z2278 124),(R Z6642 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3090 124),Z7427,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4596,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z5862,Z1474,Z1474⟩,⟨Z2499,Z6884,Z2499,Z2499⟩,⟨Z3337,Z7535,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z743 79),Z4718,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1825 4),Z6218,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z7071,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,(R (R Z7696 u30 30) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R (R Z7842 u64 64) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),Z5395,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2131 u106 106),(R Z6492 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),(R Z7277 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4294,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1314 u30 30),Z5748,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2346,(R Z6680 u47 47),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7450 u30 30) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4634,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u27 Z1566 27),(R Z6006 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2576,(R Z6945 u64 64),Z2576,Z2576⟩,⟨Z3386,(R Z7599 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z777 32),(R Z5104 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1883 53),(R Z6290 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2747 117),(R Z7112 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3644,Z7728,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1161 87),Z5534,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2209,(R Z6538 u30 30),Z2209,Z2209⟩,⟨(R u121 Z2945 121),Z7335,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4402,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5813,Z1338,Z1338⟩,⟨Z2428,Z6733,Z2428,Z2428⟩,⟨Z3205,(R Z7474 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z684 78),Z4665,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1680,Z6082,Z1680,Z1680⟩,⟨Z2649,(R (R Z7000 u30 30) u64 64),Z2649,Z2649⟩,⟨Z3446,Z7652,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z854 65),(R Z5158 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1959 102),Z6332,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 Z2784 117),(R Z7146 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3716,(R Z7759 u30 30),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z7792,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R Z5182 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2020,(R Z6400 u64 64),Z2020,Z2020⟩,⟨Z2859,(R Z7212 u47 47),Z2859,Z2859⟩⟩,⟨⟨Z228,(R Z4164 u86 86),Z228,Z228⟩,⟨(R u32 Z1200 32),Z5568,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2238,(R Z6600 u64 64),Z2238,Z2238⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7397 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5842,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2465,Z6848,Z2465,Z2465⟩,⟨Z3292,Z7510,Z3292,Z3292⟩⟩,⟨⟨(R u78 Z704 78),Z4695,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1799,(R Z6168 u64 64),Z1799,Z1799⟩,⟨(R u124 Z2703 124),Z7037,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3563,(R (R Z7677 u64 64) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R Z7827 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z5365,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2053 u38 38),(R Z6453 u30 30),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2910 u104 104),(R Z7248 u30 30),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4185 u86 86),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1271 121),Z5725,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R Z6652 u64 64),Z2295,Z2295⟩,⟨(R u124 Z3095 124),(R Z7431 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4613,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,Z5871,Z1497,Z1497⟩,⟨(R Z2505 u104 104),Z6897,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,(R Z7555 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4730,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1833 4),(R Z6232 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2734 53),(R Z7076 u104 104),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3615,(R Z7704 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3873,(R (R Z7847 u47 47) u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z5399,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2148 42),Z6498,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u121 Z2933 121),(R Z7287 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1319,Z5792,Z1319,Z1319⟩,⟨Z2351,(R Z6688 u64 64),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7455 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4643,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z6026 u64 64),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2584,(R Z6968 u47 47),Z2584,Z2584⟩,⟨Z3415,(R (R Z7620 u47 47) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5109 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u53 Z1891 53),Z6300,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z7120,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3683,(R (R Z7735 u30 30) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3959,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1166 87),Z5540,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2215 u47 47),(R (R Z6546 u30 30) u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7342 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1344 27),Z5819,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2432,(R Z6761 u47 47),Z2432,Z2432⟩,⟨Z3209,(R (R Z7478 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z688 78),Z4669,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z7008 u64 64),Z2662,Z2662⟩,⟨Z3471,Z7658,Z3471,Z3471⟩⟩,⟨⟨Z882,(R Z5163 u86 86),Z882,Z882⟩,⟨(R u102 Z1970 102),Z6342,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2807 53),(R Z7161 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3722,(R (R Z7765 u30 30) u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7797 u104 104),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5188 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2025 u104 104),(R Z6412 u30 30),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2883 u64 64),(R Z7224 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4168 u86 86),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u87 Z1218 87),Z5575,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2242,Z6612,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7411,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4546,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5848,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6855 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u124 Z3301 124),Z7515,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z735 79),Z4704,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1808,Z6182,Z1808,Z1808⟩,⟨(R u124 Z2710 124),Z7049,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3569,(R Z7682 u47 47),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7833 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5371,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6469 u104 104),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2917 57),(R Z7259 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4270,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,Z5732,Z1288,Z1288⟩,⟨Z2320,(R (R Z6662 u47 47) u104 104),Z2320,Z2320⟩,⟨(R u124 Z3099 124),(R Z7438 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4618,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,Z5958,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6914 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R Z5077 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1838 4),(R Z6253 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7081 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3620,Z7710,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,(R (R Z7852 u47 47) u64 64),(R u4 Z157 4)⟩,⟨(R Z1098 u30 30),Z5407,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u42 Z2154 42),Z6518,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2937 121),Z7295,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5798,Z1326,Z1326⟩,⟨(R u78 Z2378 78),(R Z6702 u47 47),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3179 u64 64),Z7461,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z4648,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1623 32),Z6044,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,(R Z6979 u47 47),Z2607,Z2607⟩,⟨Z3424,Z7639,Z3424,Z3424⟩⟩,⟨⟨Z811,(R Z5139 u86 86),Z811,Z811⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z6310 u30 30),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2755 53),(R (R Z7131 u30 30) u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3690,(R (R Z7742 u30 30) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4134 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1174 87),Z5553,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2220,(R Z6554 u30 30),Z2220,Z2220⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7366,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4418,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1349 27),Z5824,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u79 Z2436 79),(R Z6787 u104 104),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7483 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4673,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1735 u38 38),Z6110,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z7020,Z2667,Z2667⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩,⟨⟨Z899,(R Z5167 u86 86),Z899,Z899⟩,⟨(R (R u102 Z1974 102) u104 104),Z6350,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u53 Z2818 53),Z7168,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3733,(R Z7773 u47 47),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R Z7806 u104 104),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z5331,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2029,(R Z6428 u104 104),Z2029,Z2029⟩,⟨Z2894,(R Z7232 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z303 u15 15),(R Z4172 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),Z5580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R Z6628 u64 64),Z2249,Z2249⟩,⟨(R u124 Z3085 124),Z7423,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4551,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),Z5855,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2483,(R Z6877 u64 64),Z2483,Z2483⟩,⟨Z3317,(R (R Z7525 u30 30) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z739 79),Z4713,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1816,(R Z6196 u30 30),Z1816,Z1816⟩,⟨(R u53 Z2723 53),Z7056,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3589,(R Z7687 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R (R Z7837 u47 47) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),Z5389,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7269 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4290,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u30 30),Z5741,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2334,(R (R Z6670 u64 64) u104 104),Z2334,Z2334⟩,⟨(R u124 Z3103 124),(R Z7444 u30 30),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4626,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6936 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),(R Z5082 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1859 68),Z6274,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z7090,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3635,(R (R Z7720 u47 47) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1156 87),Z5413,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u42 Z2160 42),(R Z6532 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2941 121),Z7303,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4393,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5806,Z1331,Z1331⟩,⟨(R u102 Z2388 102),(R Z6710 u64 64),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3183 u30 30),(R Z7468 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z680 78),Z4655,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6062 u30 30),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z6991 u64 64),Z2613,Z2613⟩,⟨Z3430,(R Z7643 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R Z5144 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),Z7141,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3707,(R (R Z7755 u30 30) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4148 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1178 87),Z5558,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2225,(R Z6562 u30 30),Z2225,Z2225⟩,⟨(R u121 Z2979 121),(R Z7384 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4520,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1362 27),Z5830,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2441,Z6824,Z2441,Z2441⟩,⟨Z3245,(R (R Z7487 u47 47) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z696 78),Z4680,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1765,(R Z6130 u30 30),Z1765,Z1765⟩,⟨Z2679,(R (R Z7026 u64 64) u104 104),Z2679,Z2679⟩,⟨Z3505,Z7669,Z3505,Z3505⟩⟩,⟨⟨Z914,(R Z5172 u86 86),Z914,Z914⟩,⟨Z1984,(R Z6364 u30 30),Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z7191,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3739,(R Z7782 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7789,(R u1 Z8 1)⟩,⟨(R u87 Z944 87),(R Z5178 u86 86),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z2003 u47 47),Z6386,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),(R Z7199 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4160 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1193 32),Z5564,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2235,(R Z6589 u47 47),Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7392 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4530,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5838,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u79 Z2447 79),(R (R Z6842 u30 30) u104 104),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3261,(R Z7502 u30 30),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z701 78),Z4690,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1793,(R Z6160 u47 47),Z1793,Z1793⟩,⟨(R u124 Z2694 124),(R Z7034 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3533,(R Z7674 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3805,(R (R Z7820 u47 47) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5336,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2047,(R Z6446 u64 64),Z2047,Z2047⟩,⟨Z2907,(R Z7242 u104 104),Z2907,Z2907⟩⟩,⟨⟨(R u87 Z317 87),(R Z4182 u86 86),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1254 57),Z5721,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u124 Z2285 124),(R Z6644 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3091 124),(R Z7428 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4600,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z5864,Z1476,Z1476⟩,⟨(R Z2501 u104 104),Z6886,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3339,(R Z7538 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z744 79),Z4719,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1827 4),(R Z6222 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z7072 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,(R Z7699 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R Z7843 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5396,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u42 Z2138 42),(R Z6493 u30 30),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2930 121),(R Z7279 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4298,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,Z5749,Z1315,Z1315⟩,⟨Z2347,Z6682,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7451 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4636,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6010,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2581,Z6955,Z2581,Z2581⟩,⟨Z3390,(R Z7604 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z778 32),(R Z5106 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u53 Z1885 53),(R Z6292 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2748 117),Z7114,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3645,(R Z7729 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1163 87),Z5535,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2210 u47 47),(R Z6541 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2946,(R Z7337 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5816,Z1339,Z1339⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,⟨Z3206,(R Z7475 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z685 78),Z4666,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z6084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7003 u104 104),Z2659,Z2659⟩,⟨Z3447,(R Z7654 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z5159 u86 86),Z859,Z859⟩,⟨(R u102 Z1967 102),Z6334,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7148,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3718,(R (R Z7760 u30 30) u47 47),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R Z7793 u64 64),(R u1 Z18 1)⟩,⟨Z970,(R Z5183 u86 86),Z970,Z970⟩,⟨Z2021,Z6402,Z2021,Z2021⟩,⟨Z2878,(R Z7217 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z249 u14 14),(R Z4165 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1202 32),Z5570,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2239,(R Z6606 u104 104),Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7398,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4539,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z5843,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2467,(R Z6850 u104 104),Z2467,Z2467⟩,⟨(R u124 Z3295 124),(R Z7511 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4696,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1802,Z6174,Z1802,Z1802⟩,⟨(R u124 Z2706 124),Z7038,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3564,Z7678,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R Z7829 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z5366,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2055,(R Z6454 u30 30),Z2055,Z2055⟩,⟨(R Z2911 u104 104),(R (R Z7254 u30 30) u47 47),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z334,(R Z4186 u86 86),Z334,Z334⟩,⟨(R u121 Z1279 121),Z5726,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u47 47),(R Z6654 u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3096 124),Z7432,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4614,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R Z5914 u30 30),Z1498,Z1498⟩,⟨(R Z2506 u104 104),(R Z6900 u64 64),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3353,Z7557,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),Z4731,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1834 4),Z6234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7078,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3616,(R Z7706 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R Z7849 u47 47),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z5401,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2149 42),Z6502,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2934 121),(R Z7289 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4309,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,Z5794,Z1320,Z1320⟩,⟨(R u42 Z2354 42),(R Z6692 u47 47),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7457,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4644,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1611 32),(R Z6028 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z6970 u64 64),Z2585,Z2585⟩,⟨Z3417,(R Z7627 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5110 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6302,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2752 117),Z7121,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3684,(R Z7736 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3966,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1167 87),Z5541,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2216,(R Z6549 u30 30),Z2216,Z2216⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7347 u104 104),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z436,Z4415,Z436,Z436⟩,⟨(R u27 Z1346 27),Z5821,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2433,(R Z6763 u64 64),Z2433,Z2433⟩,⟨Z3211,(R Z7480 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z689 78),Z4670,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,(R Z6098 u64 64),Z1706,Z1706⟩,⟨Z2663,(R Z7010 u104 104),Z2663,Z2663⟩,⟨Z3472,(R Z7659 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z885,(R Z5164 u86 86),Z885,Z885⟩,⟨(R (R u102 Z1971 102) u104 104),Z6344,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u53 Z2808 53),(R (R Z7162 u64 64) u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3725,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,Z7801,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5189 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2026 u104 104),Z6418,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2884 u64 64),Z7227,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4169 u86 86),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5576,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u42 Z2243 42),Z6614,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3039 121),Z7412,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4547,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z5849,Z1447,Z1447⟩,⟨(R (R Z2477 u47 47) u64 64),Z6859,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R u124 Z3302 124),Z7518,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4705,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1813,Z6190,Z1813,Z1813⟩,⟨Z2715,(R Z7050 u47 47),Z2715,Z2715⟩,⟨Z3570,Z7683,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R (R Z7834 u47 47) u104 104),Z88⟩,⟨(R u68 Z1016 68),Z5372,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6470 u104 104),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2918 57),Z7260,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4272,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1291,Z5734,Z1291,Z1291⟩,⟨(R Z2321 u47 47),(R (R Z6664 u47 47) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3100 124),Z7440,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z595,Z4620,Z595,Z595⟩,⟨(R u78 Z1536 78),Z5970,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7577 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),(R Z5079 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1848 68),(R Z6254 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z7085 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3627,Z7714,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1100 u30 30),Z5408,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u42 Z2156 42),(R Z6524 u47 47),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u121 Z2938 121),Z7299,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4388,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5800,Z1328,Z1328⟩,⟨(R u102 Z2382 102),(R Z6704 u47 47),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7462 u104 104),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4650,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6046,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,(R Z6981 u64 64),Z2608,Z2608⟩,⟨Z3425,(R Z7640 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R Z5140 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z6314,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),(R Z7132 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3691,(R Z7744 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4136 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1175 87),Z5554,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2221,(R (R Z6557 u30 30) u47 47),Z2221,Z2221⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7369 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z469,Z4419,Z469,Z469⟩,⟨(R u27 Z1355 27),Z5826,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u79 Z2437 79),(R Z6792 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7484,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),Z4674,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u102 Z1744 102),Z6114,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2672,(R Z7021 u64 64),Z2672,Z2672⟩,⟨Z3495,Z7665,Z3495,Z3495⟩⟩,⟨⟨Z905,(R Z5168 u86 86),Z905,Z905⟩,⟨(R u102 Z1975 102),Z6358,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2820 53),(R Z7169 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3735,(R Z7775 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3795,Z7810,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z5332,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2036,Z6430,Z2036,Z2036⟩,⟨Z2898,Z7233,Z2898,Z2898⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4174 u86 86),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1244 57),Z5582,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2267 u60 60),(R Z6630 u104 104),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R Z7424 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4552,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),Z5856,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2486,(R Z6880 u64 64),Z2486,Z2486⟩,⟨Z3319,(R (R Z7530 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z740 79),Z4714,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1817,(R Z6210 u104 104),Z1817,Z1817⟩,⟨(R u53 Z2724 53),Z7057,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3591,(R Z7688 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R (R Z7839 u64 64) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z5390,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),(R Z6489 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7274,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4291,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1311 u30 30),Z5743,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2342,(R (R Z6672 u64 64) u104 104),Z2342,Z2342⟩,⟨(R u124 Z3104 124),(R (R Z7447 u30 30) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4628,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5989 u30 30),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6937,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z756 79),(R Z5083 u86 86),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u68 Z1860 68),Z6276,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z7107,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3639,(R Z7721 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1157 87),Z5414,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u42 Z2161 42),(R Z6533 u30 30),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2942 121),Z7305,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z5807,Z1335,Z1335⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6716,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3197,Z7469,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z681 78),Z4656,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6074,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2623,(R (R Z6995 u30 30) u104 104),Z2623,Z2623⟩,⟨Z3441,(R (R Z7646 u30 30) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R Z5146 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R Z6326 u104 104),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R Z7142 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3710,(R (R (R Z7756 u30 30) u47 47) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4154 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1179 87),Z5559,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2228,(R (R Z6565 u30 30) u64 64),Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R (R Z7385 u47 47) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,Z4522,Z493,Z493⟩,⟨(R u27 Z1363 27),Z5831,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u79 Z2442 79),(R Z6828 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3247,(R Z7488 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z697 78),Z4685,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1782,Z6142,Z1782,Z1782⟩,⟨(R Z2690 u60 60),(R Z7028 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3527,(R Z7670 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R Z915 u86 86),(R Z5173 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1990,Z6374,Z1990,Z1990⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7192 u30 30),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,⟨Z3741,(R Z7783 u104 104),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7790 u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z950 87),(R Z5179 u86 86),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2014,Z6394,Z2014,Z2014⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7200,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4161 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1196 32),Z5565,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2236,Z6594,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7393,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4532,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u27 Z1396 27),Z5839,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2448,(R Z6843 u30 30),Z2448,Z2448⟩,⟨Z3263,Z7507,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z702 78),Z4692,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1796,Z6162,Z1796,Z1796⟩,⟨(R u124 Z2697 124),(R (R Z7035 u47 47) u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3534,(R (R Z7675 u47 47) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3806,(R Z7821 u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z5338,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2050,(R Z6448 u64 64),Z2050,Z2050⟩,⟨(R Z2908 u104 104),Z7244,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4183 u86 86),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1268 121),Z5723,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2287 124),Z6646,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3092 124),Z7429,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5865,Z1495,Z1495⟩,⟨(R Z2502 u104 104),Z6890,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3341,Z7541,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),Z4720,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1828 4),(R Z6224 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z7073,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,Z7701,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,Z7844,(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5397,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u42 Z2145 42),(R Z6494 u30 30),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2931 121),(R (R Z7280 u47 47) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4300,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z5752,Z1316,Z1316⟩,⟨Z2348,Z6684,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7452 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4641,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u87 Z1594 87),(R Z6020 u47 47),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2582,(R Z6958 u64 64),Z2582,Z2582⟩,⟨Z3412,(R Z7615 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5107 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u53 Z1887 53),Z6294,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2749 117),(R Z7117 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3647,(R Z7730 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1164 87),Z5537,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2212 u47 47),(R Z6542 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2951 57),Z7338,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5817,Z1340,Z1340⟩,⟨Z2430,Z6736,Z2430,Z2430⟩,⟨Z3207,(R (R Z7476 u47 47) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z686 78),Z4667,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1692 65),(R Z6090 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7004,Z2660,Z2660⟩,⟨Z3469,Z7655,Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z5160 u86 86),Z864,Z864⟩,⟨(R u102 Z1968 102),(R Z6338 u47 47),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7159 u104 104),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3719,(R (R Z7762 u30 30) u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R Z7795 u47 47) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z5185 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2022,(R Z6409 u30 30),Z2022,Z2022⟩,⟨(R Z2880 u64 64),Z7220,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4166 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1205 u23 23),Z5571,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2240,(R Z6608 u104 104),Z2240,Z2240⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7401 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4540,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1435 124),Z5845,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2469,Z6851,Z2469,Z2469⟩,⟨(R u124 Z3296 124),(R Z7512 u30 30),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4701,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1803,Z6176,Z1803,Z1803⟩,⟨(R u124 Z2707 124),Z7042,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3566,Z7680,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R Z7830 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z5368,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2056 u38 38),Z6462,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2914 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4187 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5728,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u47 47),(R Z6656 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3097 124),(R Z7433 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4615,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,(R Z5915 u30 30),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6907 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R Z7563 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),Z4732,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1836 4),Z6238,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z7079 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3617,Z7708,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R (R Z7850 u47 47) u64 64),(R u4 Z153 4)⟩,⟨Z1088,Z5402,Z1088,Z1088⟩,⟨(R u42 Z2150 42),(R Z6510 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u121 Z2935 121),(R Z7290 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4310,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1322,Z5795,Z1322,Z1322⟩,⟨(R u42 Z2360 42),Z6694,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7459,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4645,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1612 32),Z6030,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,(R Z6976 u104 104),Z2602,Z2602⟩,⟨Z3418,(R Z7633 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z791 79),(R Z5113 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6306,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2753,(R Z7122 u104 104),Z2753,Z2753⟩,⟨Z3686,(R Z7737 u30 30),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4126 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),Z5551,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2217,(R Z6550 u30 30),Z2217,Z2217⟩,⟨(R u57 Z2955 57),(R (R Z7361 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨(R u27 Z1347 27),Z5822,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u79 Z2434 79),Z6781,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7481,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4671,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨Z2665,(R Z7015 u64 64),Z2665,Z2665⟩,⟨Z3475,(R Z7661 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z887,(R Z5165 u86 86),Z887,Z887⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6346 u64 64),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u53 Z2809 53),(R Z7166 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3727,(R (R Z7768 u30 30) u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7803 u104 104),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5192 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2027 u104 104),Z6422,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u64 64),(R Z7228 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z281,(R Z4170 u86 86),Z281,Z281⟩,⟨Z1235,Z5577,Z1235,Z1235⟩,⟨(R u42 Z2246 42),Z6622,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u124 Z3083 124),(R Z7417 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4548,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1464,Z5852,Z1464,Z1464⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6871 u47 47) u104 104),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R u124 Z3307 124),Z7520,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4706,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1814,(R Z6193 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z7052 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3574,(R Z7684 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R Z7835 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5386,Z1018,Z1018⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R Z7262 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4285,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,Z5736,Z1302,Z1302⟩,⟨Z2322,(R Z6666 u104 104),Z2322,Z2322⟩,⟨(R u124 Z3101 124),Z7442,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z599,Z4622,Z599,Z599⟩,⟨(R u78 Z1545 78),Z5974,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6928,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7578 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z753 79),(R Z5080 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1853 68),Z6266,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z7086,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3632,(R Z7715 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1101 u30 30),Z5410,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u42 Z2157 42),Z6526,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2939 121),(R Z7301 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4389,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z5801,Z1329,Z1329⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6706 u47 47) u64 64),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7465 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4651,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6054,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2610,(R Z6986 u104 104),Z2610,Z2610⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z825 1),(R Z5141 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1911 117),Z6318,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3692,(R (R Z7747 u30 30) u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4145 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1176 87),Z5555,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2222,(R (R Z6560 u30 30) u47 47),Z2222,Z2222⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7371 u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4420,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u27 Z1358 27),Z5827,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2439,Z6821,Z2439,Z2439⟩,⟨(R Z3237 u47 47),(R Z7485 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z694 78),Z4676,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u102 Z1750 102),Z6122,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2673,(R Z7023 u104 104),Z2673,Z2673⟩,⟨Z3498,(R Z7666 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z911 u86 86),(R Z5170 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6361 u30 30),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u117 Z2833 117),(R Z7187 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3737,Z7778,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R Z7812 u47 47),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z5333,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2038,Z6432,Z2038,Z2038⟩,⟨Z2900,(R Z7235 u47 47),Z2900,Z2900⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4175 u86 86),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5583,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u124 Z2274 124),Z6634,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3087 124),Z7425,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4590,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),Z5858,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2487,(R (R Z6882 u47 47) u64 64),Z2487,Z2487⟩,⟨Z3323,Z7531,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z741 79),Z4716,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1818,Z6214,Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z7067 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3593,(R (R Z7691 u30 30) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R (R Z7840 u47 47) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),Z5392,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2126 121),(R Z6490 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7275 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4292,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1312,Z5745,Z1312,Z1312⟩,⟨Z2344,Z6674,Z2344,Z2344⟩,⟨Z3105,(R Z7448 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4629,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R Z5990 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,(R Z6940 u104 104),Z2560,Z2560⟩,⟨Z3384,(R Z7588 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z757 79),(R Z5086 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1864 68),(R Z6284 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z7108 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3641,(R (R Z7722 u64 64) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1158 87),Z5417,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2189,(R Z6534 u30 30),Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z7306 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5809,Z1336,Z1336⟩,⟨(R u78 Z2390 78),(R Z6725 u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3199,Z7472,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z682 78),Z4658,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,(R Z6078 u104 104),Z1659,Z1659⟩,⟨Z2634,(R Z6996 u30 30),Z2634,Z2634⟩,⟨Z3443,(R Z7647 u30 30),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R Z5147 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1955 102),(R Z6328 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2781 117),Z7143,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3712,(R (R Z7757 u30 30) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4156 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1180 87),Z5560,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2230,(R (R Z6566 u30 30) u64 64),Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7386 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4524,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u27 Z1364 27),Z5833,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u79 Z2443 79),(R Z6829 u30 30),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3258,Z7490,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z698 78),Z4686,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1787,(R Z6146 u104 104),Z1787,Z1787⟩,⟨(R Z2691 u60 60),(R Z7030 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3528,Z7671,Z3528,Z3528⟩⟩,⟨⟨(R Z916 u86 86),(R Z5174 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1998 u47 47),(R Z6378 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),Z7194,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3756,(R Z7785 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R Z7791 u47 47),(R u1 Z14 1)⟩,⟨(R u87 Z956 87),(R Z5181 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2016,(R Z6398 u64 64),Z2016,Z2016⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7201 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z225,(R Z4162 u86 86),Z225,Z225⟩,⟨(R u32 Z1197 32),Z5567,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2237,(R Z6597 u64 64),Z2237,Z2237⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7394 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4536,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5841,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2454,(R (R Z6847 u30 30) u64 64),Z2454,Z2454⟩,⟨(R u124 Z3291 124),Z7508,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4693,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1797,(R Z6166 u64 64),Z1797,Z1797⟩,⟨(R u124 Z2701 124),(R Z7036 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3550,(R Z7676 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R Z7824 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z5339,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2052 u38 38),Z6450,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2909 u104 104),Z7246,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4184 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),Z5724,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u106 106),(R Z6650 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3094 124),Z7430,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4608,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1496,Z5868,Z1496,Z1496⟩,⟨(R Z2504 u104 104),(R Z6895 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3351,(R Z7553 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4729,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z7075,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3614,Z7703,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3868,(R Z7845 u64 64),(R u4 Z149 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5398,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u42 Z2147 42),(R Z6496 u30 30),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2932 121),(R (R Z7282 u64 64) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4305,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z5789,Z1317,Z1317⟩,⟨(R u42 Z2349 42),(R Z6686 u64 64),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7453,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4642,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1595 79),Z6022,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2583,Z6964,Z2583,Z2583⟩,⟨Z3413,(R Z7619 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5108 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u53 Z1888 53),Z6298,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),Z7119,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3651,(R (R Z7731 u47 47) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3958,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1165 87),Z5538,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2213,(R (R Z6545 u30 30) u104 104),Z2213,Z2213⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7339,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4413,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1343 27),Z5818,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u79 Z2431 79),(R Z6747 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3208,(R Z7477 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z687 78),Z4668,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),(R Z6092 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,Z7005,Z2661,Z2661⟩,⟨Z3470,Z7656,Z3470,Z3470⟩⟩,⟨⟨Z875,(R Z5161 u86 86),Z875,Z875⟩,⟨(R u102 Z1969 102),(R Z6340 u47 47),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,(R (R Z7160 u47 47) u104 104),Z2806,Z2806⟩,⟨Z3721,(R (R Z7763 u30 30) u47 47),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z7796 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5186 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2024 u104 104),(R Z6410 u30 30),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u64 64),(R Z7221 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4167 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u87 Z1215 87),Z5572,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2241,Z6610,Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z7409,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4545,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),Z5846,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2472,Z6854,Z2472,Z2472⟩,⟨Z3298,Z7514,Z3298,Z3298⟩⟩,⟨⟨(R u79 Z734 79),Z4702,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨(R u124 Z2709 124),(R Z7047 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3568,(R Z7681 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R (R Z7831 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5369,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z7257,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4188 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),Z5730,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2319 u47 47),(R Z6658 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3098 124),(R Z7434 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z5954,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6910,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R Z5074 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1837 4),Z6246,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),Z7080,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3619,(R Z7709 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R Z7851 u64 64),(R u4 Z154 4)⟩,⟨(R Z1097 u30 30),Z5406,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u42 Z2151 42),Z6514,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2936 121),(R Z7292 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4311,Z387,Z387⟩,⟨Z1325,Z5797,Z1325,Z1325⟩,⟨(R u102 Z2376 102),(R Z6700 u64 64),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3158,(R Z7460 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z637 79),Z4646,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1614 32),Z6042,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2606,Z6978,Z2606,Z2606⟩,⟨Z3422,(R Z7637 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z793 79),(R Z5114 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6309 u30 30),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2754 53),(R Z7125 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3689,(R (R Z7740 u30 30) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4128 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),Z5552,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2219,(R Z6553 u30 30),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7362,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4417,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u27 Z1348 27),Z5823,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2435,(R Z6783 u30 30),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R Z7482 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z691 78),Z4672,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u42 Z1726 42),Z6106,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2666,Z7018,Z2666,Z2666⟩,⟨Z3489,Z7662,Z3489,Z3489⟩⟩,⟨⟨Z888,(R Z5166 u86 86),Z888,Z888⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6348 u64 64),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u53 Z2817 53),(R Z7167 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3732,(R Z7770 u104 104),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7804 u104 104),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5329,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2028 u104 104),(R Z6426 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2892,Z7229,Z2892,Z2892⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4171 u86 86),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5579,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2247,(R Z6626 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3084 124),Z7421,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4550,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),Z5853,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2481,(R (R Z6873 u64 64) u104 104),Z2481,Z2481⟩,⟨(R Z3314 u96 96),(R Z7521 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z738 79),Z4708,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1815,(R Z6194 u30 30),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z7053,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3575,(R (R Z7686 u47 47) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R (R Z7836 u64 64) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z5388,Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7264 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4289,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1309 u30 30),Z5737,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2332,(R Z6668 u104 104),Z2332,Z2332⟩,⟨(R u124 Z3102 124),(R Z7443 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z619,Z4624,Z619,Z619⟩,⟨(R (R Z1548 u86 86) u96 96),Z5982,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6934,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7582 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),(R Z5081 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1854 68),(R Z6270 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z7087,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,(R Z7719 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1102 u30 30),Z5411,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u42 Z2159 42),(R Z6530 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2940 121),Z7302,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4392,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,Z5805,Z1330,Z1330⟩,⟨(R u78 Z2384 78),(R (R Z6708 u47 47) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7466,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4653,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6061 u30 30),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,Z6988,Z2611,Z2611⟩,⟨Z3428,(R Z7642 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R Z5142 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),Z6320,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z7137,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3696,(R (R Z7753 u30 30) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4146 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1177 87),Z5557,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2224,(R Z6561 u30 30),Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7379,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4518,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u27 Z1361 27),Z5828,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u79 Z2440 79),(R Z6823 u104 104),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3243,(R Z7486 u47 47),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z695 78),Z4678,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1762 u106 106),(R Z6129 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R (R Z7024 u47 47) u104 104),Z2678,Z2678⟩,⟨Z3501,(R Z7667 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z913 u86 86),(R Z5171 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,(R Z6362 u30 30),Z1977,Z1977⟩,⟨(R u117 Z2834 117),Z7190,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3738,(R Z7781 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,Z7813,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z5334,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2039,(R Z6440 u47 47),Z2039,Z2039⟩,⟨Z2903,(R Z7237 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4176 u86 86),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5586,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u124 Z2276 124),Z6638,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),Z7426,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4592,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,Z5859,Z1473,Z1473⟩,⟨Z2490,(R Z6883 u64 64),Z2490,Z2490⟩,⟨Z3331,(R Z7533 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),Z4717,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1822 4),Z6216,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z7070,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3594,(R Z7692 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R (R (R Z7841 u47 47) u64 64) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z5393,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2128 121),(R Z6491 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),Z7276,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4293,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1313 u30 30),Z5746,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2345,(R Z6678 u47 47),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7449 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4632,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6002,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2575,Z6942,Z2575,Z2575⟩,⟨Z3385,(R (R Z7596 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z5087 u86 86),Z758,Z758⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7109,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3642,(R Z7727 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1160 87),Z5533,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2198,(R Z6537 u30 30),Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z7333 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4400,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5812,Z1337,Z1337⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6728 u47 47),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3200,(R Z7473 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z683 78),Z4660,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R Z6080 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z6997 u30 30),Z2639,Z2639⟩,⟨Z3445,(R (R Z7651 u30 30) u64 64),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R Z5157 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1957 102),Z6330,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7144 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3713,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4157 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1181 87),Z5561,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2233,(R (R Z6567 u30 30) u64 64),Z2233,Z2233⟩,⟨(R u57 Z3011 57),(R (R Z7387 u64 64) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4526,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u27 Z1367 27),Z5834,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u79 Z2445 79),(R Z6838 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3259,(R Z7495 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z699 78),Z4687,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1788,Z6150,Z1788,Z1788⟩,⟨(R Z2692 u60 60),(R Z7031 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3530,(R Z7672 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z917,(R Z5176 u86 86),Z917,Z917⟩,⟨(R Z2001 u47 47),Z6382,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),Z7195,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3758,(R (R Z7786 u64 64) u104 104),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31163 ok31163)
