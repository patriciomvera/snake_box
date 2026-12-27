import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s21576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080983766262743130) (lf 90117) (lf 90117)) (node (lf 33538124849165) (lf 15235481688) (lf 33538124849165) (lf 33538124849165)) (lf 1777753) (lf 3416479)) (node (node (lf 9887652990688889487364) (lf 9371909854331165917228) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1098977826827436180) (lf 107761669537806) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 128108474179749) (lf 3195197)) (node (node (lf 3825410071) (lf 9371783757939645825076) (lf 3825410071) (lf 3825410071)) (node (lf 14161600707) (lf 127553416003606) (lf 14161600707) (lf 14161600707)) (lf 2056431) (lf 3424633)) (node (node (lf 99517413499043) (lf 8412697199984778100822) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005647) (lf 107763951239216) (lf 6376005647) (lf 6376005647)) (lf 2023635) (lf 1035926879402246196))) (node (node (node (lf 1597587) (lf 1144039658134208517) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 90169349013516) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12765570287955624935450) (lf 3277077)) (node (node (lf 1187857) (lf 963869282075574318) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 81367887249428) (lf 12416622761) (lf 12416622761)) (lf 9076870068535266394278) (lf 3408215)) (node (node (lf 12550627475) (lf 963872580610506806) (lf 12550627475) (lf 12550627475)) (node (lf 1035937878814244998) (lf 90163980304416) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177901) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 8855473103149164445786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 13153894460) (lf 1728595) (lf 1728595)) (lf 8523800631) (lf 125353251864630))) (node (node (node (lf 1171591) (lf 810742494416715820) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 118756651761676) (lf 16174686377) (lf 16174686377)) (lf 8523604059) (lf 3227943)) (node (node (lf 1204243) (lf 1080966172666970158) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 693636808134836246) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136904835916005) (lf 3391845)) (node (node (lf 4228128791) (lf 1117012562409111606) (lf 4228128791) (lf 4228128791)) (node (lf 14027399367) (lf 104457765879840) (lf 14027399367) (lf 14027399367)) (lf 17114734831) (lf 981879282806915079)) (node (node (lf 7046832169) (lf 78071970103310) (lf 7046832169) (lf 7046832169)) (node (lf 6241853509) (lf 118760544075846) (lf 6241853509) (lf 6241853509)) (lf 136905775456473) (lf 981886982274367546))) (node (node (node (lf 1646737) (lf 981879282806997036) (lf 1646737) (lf 1646737)) (node (lf 33538930286643) (lf 84671925010446) (lf 33538930286643) (lf 33538930286643)) (lf 14899937488) (lf 3359031)) (node (node (lf 12147957909) (lf 1080990361923141678) (lf 12147957909) (lf 12147957909)) (node (lf 4228309039) (lf 96767089967126) (lf 4228309039) (lf 4228309039)) (lf 909421) (lf 3285391)) (node (node (lf 158331889188880) (lf 9371909862027747311674) (lf 158331889188880) (lf 158331889188880)) (node (lf 14698504331) (lf 14898937888) (lf 14698504331) (lf 14698504331)) (lf 1085498367919390896) (lf 125351036829701)) (node (node (lf 3959808043) (lf 1022425978204897318) (lf 3959808043) (lf 3959808043)) (lf 122610110881991) (lf 208914457788476) (lf 1026938369496236039)))) (node (node (node (node (lf 548883) (lf 1117012562409111559) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651596) (lf 16846143582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8120901705) (lf 3178761)) (node (node (lf 11611021453) (lf 9150566939844758159404) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 118756785979406) (lf 30239992635415) (lf 30239992635415)) (lf 9003056068993060733092) (lf 3547567)) (node (node (lf 5972893717) (lf 9150548929844295155764) (lf 5972893717) (lf 5972893717)) (node (lf 6778593349) (lf 10335027226) (lf 6778593349) (lf 6778593349)) (lf 1859755) (lf 3219847)) (node (node (lf 125906229469349) (lf 8855464093750886432854) (lf 125906229469349) (lf 125906229469349)) (node (lf 12322920488879407054918) (lf 122057602613296) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9224480056518695862450) (lf 1116991672695062580))) (node (node (node (lf 172037) (lf 1080990363466727526) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 7231952416195958210572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 122610245066907) (lf 3227927)) (node (node (lf 5435957263) (lf 1144013269854748718) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 7305649324896429572116) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 3211609)) (node (node (lf 14698373275) (lf 1080966172666970166) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 972868784883023904) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 117656804573189)) (node (node (lf 1035920284480454790) (lf 9372026973210245202010) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 679955) (lf 13959299132) (lf 679955) (lf 679955)) (lf 17114800375) (lf 131950321729590))) (node (node (node (lf 598023) (lf 1026915279751725100) (lf 598023) (lf 598023)) (node (lf 3691421747) (lf 5682272792713718054926) (lf 3691421747) (lf 3691421747)) (lf 778327) (lf 3457325)) (node (node (lf 10134659219) (lf 1026938369496236078) (lf 10134659219) (lf 10134659219)) (node (lf 33539064504365) (lf 792716001010778134) (lf 33539064504365) (lf 33539064504365)) (lf 136905372803301) (lf 3539301)) (node (node (lf 6375858209) (lf 1117018059967332406) (lf 6375858209) (lf 6375858209)) (node (lf 14564270277) (lf 936856480001851424) (lf 14564270277) (lf 14564270277)) (lf 62129454063665) (lf 1035922481355735084)) (node (node (lf 12416524455) (lf 15234924564) (lf 12416524455) (lf 12416524455)) (node (lf 1531274456747098180) (lf 122059750096976) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 136904835801273) (lf 1035930175722176517))) (node (node (node (lf 7379454317793767374980) (lf 1116987273641377836) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661720085) (lf 972855590743441422) (lf 33538661720085) (lf 33538661720085)) (lf 811043) (lf 3522871)) (node (node (lf 5838675991) (lf 837768490630168628) (lf 5838675991) (lf 5838675991)) (node (lf 17114325179) (lf 855766398747000854) (lf 17114325179) (lf 17114325179)) (lf 909411) (lf 3457393)) (node (node (lf 3422855203) (lf 9150566947541339553850) (lf 3422855203) (lf 3422855203)) (node (lf 15906513037) (lf 936838887815741476) (lf 15906513037) (lf 15906513037)) (lf 974931) (lf 131948911902725)) (node (node (lf 11611234467) (lf 15235153968) (lf 11611234467) (lf 11611234467)) (lf 135804250415255) (lf 1720444884563509310) (lf 1117010363385823237)))) (node (node (node (node (lf 1138823) (lf 1144034161180262490) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 7969633027961332547596) (lf 97318390292621) (lf 97318390292621)) (lf 16711885015) (lf 3293449)) (node (node (lf 3154255887) (lf 9150611975841031946284) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730988573316399126) (lf 122055320911886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 108203214782563847118798918) (lf 3227975)) (node (node (lf 10268893333) (lf 9150566944242804670516) (lf 10268893333) (lf 10268893333)) (node (lf 1026930679425286276) (lf 101165404979226) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194661) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 9371981935014948159574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 108863999754296) (lf 1712209) (lf 1712209)) (lf 136355885383860) (lf 102258474139655))) (node (node (node (lf 1220741) (lf 1117024658043895920) (lf 1220741) (lf 1220741)) (node (lf 62125695688749) (lf 9395732492) (lf 62125695688749) (lf 62125695688749)) (lf 1126021967331803290) (lf 3211553)) (node (node (lf 5436088337) (lf 125351036895278) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455804051498) (lf 7969822183543728963604) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 66527500755017) (lf 3391835)) (node (node (lf 1261716) (lf 1026938369496236086) (lf 1261716) (lf 1261716)) (node (lf 7047028807) (lf 855780690384781344) (lf 7047028807) (lf 7047028807)) (lf 7584210991) (lf 136348502523909)) (node (node (lf 2751782949) (lf 9372026978707803340900) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 15570108476) (lf 14430134419) (lf 14430134419)) (lf 17114783959) (lf 136348502523958))) (node (node (node (lf 598057) (lf 6862999537914772619308) (lf 598057) (lf 598057)) (node (lf 3691405331) (lf 7010438366023221690382) (lf 3691405331) (lf 3691405331)) (lf 17114587355) (lf 3457327)) (node (node (lf 10403111059) (lf 1026940568519524398) (lf 10403111059) (lf 10403111059)) (node (lf 1423171021246464044) (lf 972859988789952534) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 136905372803273) (lf 3457383)) (node (node (lf 4228079631) (lf 1117024657037197366) (lf 4228079631) (lf 4228079631)) (node (lf 15638143177) (lf 1044943972181000224) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510795824) (lf 98965106622510)) (node (node (lf 15637749925) (lf 10067140630) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 127557845188696) (lf 1761367) (lf 1761367)) (lf 1121531562716496056) (lf 1116994970222804997))) (node (node (node (lf 9597722763) (lf 8412553061706957799468) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 90169483231246) (lf 101716973740181) (lf 101716973740181)) (lf 1859747) (lf 3277113)) (node (node (lf 83573018345606) (lf 1035926877187260468) (lf 83573018345606) (lf 83573018345606)) (node (lf 12752191664) (lf 8191246163922941165590) (lf 12752191664) (lf 12752191664)) (lf 811051) (lf 3391859)) (node (node (lf 12013838499) (lf 9150611983537613340730) (lf 12013838499) (lf 12013838499)) (node (lf 1062963874826322060) (lf 11140562982) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 679987) (lf 136348502523950)) (node (node (lf 12550758539) (lf 2056252) (lf 12550758539) (lf 12550758539)) (lf 135804653068439) (lf 140203773386943) (lf 1144031962157006934)))) (node (node (node (node (lf 1204363) (lf 1080989263820882020) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 7969669056758351577100) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711884953) (lf 3293453)) (node (node (lf 79174434898054) (lf 9372026947921477763116) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511025036863824265240) (lf 82473304375316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 131407277777063) (lf 3391829)) (node (node (lf 14563877013) (lf 9371981916323250487348) (lf 14563877013) (lf 14563877013)) (node (lf 5839052867) (lf 10335518746) (lf 5839052867) (lf 5839052867)) (lf 7315693613) (lf 3359103)) (node (node (lf 30239724216359) (lf 8486529214475047567450) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712273) (lf 122058139484216) (lf 1712273) (lf 1712273)) (lf 8121147479) (lf 119852807667717))) (node (node (node (lf 122887) (lf 1144050653250650117) (lf 122887) (lf 122887)) (node (lf 11216124826914660876304) (lf 7969885229540465754124) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1826911) (lf 3227941)) (node (node (lf 14026940559) (lf 139646432886830) (lf 14026940559) (lf 14026940559)) (node (lf 11584834533905444192282) (lf 7305793440084505690132) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66528037642313) (lf 3539291)) (node (node (lf 2214813711) (lf 1144031961552699446) (lf 2214813711) (lf 2214813711)) (node (lf 5973352521) (lf 972878680487821344) (lf 5973352521) (lf 5973352521)) (lf 1040495) (lf 837764097751072812)) (node (node (lf 3288670245) (lf 9372063014101892137072) (lf 3288670245) (lf 3288670245)) (node (lf 6241853523) (lf 122058542137406) (lf 6241853523) (lf 6241853523)) (lf 1693419988264484952) (lf 139647037456438))) (node (node (node (lf 1384583) (lf 9150395803058917769260) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 82472901722126) (lf 12550824099) (lf 12550824099)) (lf 14967054545) (lf 3309873)) (node (node (lf 14161240211) (lf 1144034160575987758) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 90170020102166) (lf 69823216705591) (lf 69823216705591)) (lf 8855486620552901755048) (lf 3228009)) (node (node (lf 6375858191) (lf 8412679170193105797178) (lf 6375858191) (lf 6375858191)) (node (lf 1663171) (lf 13959299104) (lf 1663171) (lf 1663171)) (lf 132507057660081) (lf 117656804573230)) (node (node (lf 1400875) (lf 6644531232) (lf 1400875) (lf 1400875)) (lf 103367511432038939215151174) (lf 2056379) (lf 981902375437156438))) (node (node (node (lf 13624270987) (lf 8043744281021662281772) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 96766553096206) (lf 134702322458773) (lf 134702322458773)) (lf 13134568226422340206628) (lf 3440955)) (node (node (lf 117657878806662) (lf 7896044232040197341236) (lf 117657878806662) (lf 117657878806662)) (node (lf 4765294659) (lf 118757322850326) (lf 4765294659) (lf 4765294659)) (lf 1941731) (lf 3539315)) (node (node (lf 1351717) (lf 9371981919621785370682) (lf 1351717) (lf 1351717)) (node (lf 5436432455) (lf 11140825126) (lf 5436432455) (lf 5436432455)) (lf 2007267) (lf 963869282075574277)) (node (node (lf 33538124898341) (lf 1044959921408114758) (lf 33538124898341) (lf 33538124898341)) (lf 9076798002144061571222) (lf 1148555359906676926) (lf 1035947767908483077))))) (node (node (node (node (node (lf 155655) (lf 1080983766396960858) (lf 155655) (lf 155655)) (node (lf 90671650296583557193433100) (lf 16846094424) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 5973401673) (lf 3514795)) (node (node (lf 1206973497100812292) (lf 8412697176895033917484) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1098979476296204436) (lf 8191246159524894654478) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 134705543946405) (lf 3244349)) (node (node (lf 5972893719) (lf 8043744285419708792884) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 855768595756744730) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958091) (lf 3449251)) (node (node (lf 125905692565667) (lf 8855419057754612645974) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747471) (lf 108863462883376) (lf 7449747471) (lf 7449747471)) (lf 2023603) (lf 1080962874132037637))) (node (node (node (lf 1597603) (lf 1144039658604183652) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 7969741114352389636108) (lf 26941189349415) (lf 26941189349415)) (lf 12765561280206010400794) (lf 3293461)) (node (node (lf 1140973581) (lf 981883680853491758) (lf 1140973581) (lf 1140973581)) (node (lf 12416622745) (lf 936830091722489876) (lf 12416622745) (lf 12416622745)) (lf 8781695141208057757862) (lf 3424599)) (node (node (lf 14698111123) (lf 981886979388424246) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 11006148640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941733) (lf 3506559)) (node (node (lf 127004935774371) (lf 9150621008329054142554) (lf 127004935774371) (lf 127004935774371)) (node (lf 712787) (lf 1044943972181000252) (lf 712787) (lf 712787)) (lf 7986798679) (lf 125353386082358))) (node (node (node (lf 1237127) (lf 94561624244268) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 1044912086343974924) (lf 16174686353) (lf 16174686353)) (lf 778331) (lf 3309863)) (node (node (lf 1543675923) (lf 1116994970222805038) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998013082) (lf 7010456384819777716246) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 132506789404873) (lf 3424613)) (node (node (lf 6375612439) (lf 1144034160575987766) (lf 6375612439) (lf 6375612439)) (node (lf 14564270279) (lf 491552) (lf 14564270279) (lf 14564270279)) (lf 17114718439) (lf 981879285827190828)) (node (node (lf 7046897705) (lf 999877189246369806) (lf 7046897705) (lf 7046897705)) (node (lf 6241853461) (lf 122059079008326) (lf 6241853461) (lf 6241853461)) (lf 136905775325369) (lf 981886982408585274))) (node (node (node (lf 1384601) (lf 1026915279751790636) (lf 1384601) (lf 1384601)) (node (lf 33538930286629) (lf 747675606019473422) (lf 33538930286629) (lf 33538930286629)) (lf 1769680) (lf 3408183)) (node (node (lf 810731505810817156) (lf 1117024657037197358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216672815) (lf 101165136543766) (lf 69823216672815) (lf 69823216672815)) (lf 893027) (lf 3375473)) (node (node (lf 1335331) (lf 8412697184591615311930) (lf 1335331) (lf 1335331)) (node (lf 14027415693) (lf 15570108448) (lf 14027415693) (lf 14027415693)) (lf 1085498367650955440) (lf 125353386082350)) (node (node (lf 3154468875) (lf 1044959919260631078) (lf 3154468875) (lf 3154468875)) (lf 135804653084887) (lf 2089087) (lf 1080981565829988357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012563415990362) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 15571116136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8120901657) (lf 3211529)) (node (node (lf 1187981) (lf 9371927868729675431980) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 999877188910809102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 9003074083391570215076) (lf 3195205)) (node (node (lf 3825475609) (lf 9371909858729212428340) (lf 3825475609) (lf 3825475609)) (node (lf 11953940559313576148996) (lf 90170288537626) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1663147) (lf 3375485)) (node (node (lf 125906229502117) (lf 9150611998930776129622) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920488879407054862) (lf 12348522552) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16712114405) (lf 1144013269854748677))) (node (node (node (lf 303109) (lf 1117019160351539302) (lf 303109) (lf 303109)) (node (lf 91277957943850287122137102) (lf 7969822179145682452492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 122610245001371) (lf 3408159)) (node (node (lf 2214731789) (lf 102258474139694) (lf 2214731789) (lf 2214731789)) (node (lf 1116994424494424216) (lf 7010510426915794632724) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 62129454243941) (lf 3277145)) (node (node (lf 981886983751221386) (lf 1116994970222805046) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4899528773) (lf 1044926379994693664) (lf 4899528773) (lf 4899528773)) (lf 7584211047) (lf 119855827861509)) (node (node (lf 126455112851590) (lf 9372063002007264231514) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107619411) (lf 14496235580) (lf 6107619411) (lf 6107619411)) (lf 16712130791) (lf 131948911968263))) (node (node (node (lf 335889) (lf 1116987273641312300) (lf 335889) (lf 335889)) (node (lf 3959857203) (lf 675618011578810382) (lf 3959857203) (lf 3959857203)) (lf 8523604055) (lf 3522861)) (node (node (lf 10403094675) (lf 1080981565829988398) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 828744798566613014) (lf 4094124085) (lf 4094124085)) (lf 132506789388489) (lf 3359079)) (node (node (lf 1812127759) (lf 1144039658134208566) (lf 1812127759) (lf 1812127759)) (node (lf 15638012101) (lf 1044942872669356064) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464) (lf 1116987273641295877)) (node (node (lf 15637749927) (lf 16845537300) (lf 15637749927) (lf 15637749927)) (node (lf 1531274456747098132) (lf 127557308317776) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 1121531563521933528) (lf 1035930175722176519))) (node (node (node (lf 1138699) (lf 1144008871808253996) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782356) (lf 78071499849742) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1876195) (lf 3178809)) (node (node (lf 5838659603) (lf 963869282075590708) (lf 5838659603) (lf 5838659603)) (node (lf 17047216314) (lf 104463671476246) (lf 17047216314) (lf 17047216314)) (lf 909387) (lf 3482023)) (node (node (lf 3422871587) (lf 9371927876426256826426) (lf 3422871587) (lf 3422871587)) (node (lf 15906414733) (lf 11006345252) (lf 15906414733) (lf 15906414733)) (lf 974899) (lf 131950455947310)) (node (node (lf 12550774955) (lf 12348842040) (lf 12550774955) (lf 12550774955)) (lf 122609976631447) (lf 1720444884026638398) (lf 1144031961552699397)))) (node (node (node (node (lf 1204359) (lf 1035953267547095140) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 639588119074684940) (lf 97318390243469) (lf 97318390243469)) (lf 14564384921) (lf 3195149)) (node (node (lf 139279) (lf 9371972904725949218860) (lf 139279) (lf 139279)) (node (lf 1515577) (lf 127552879132686) (lf 1515577) (lf 1515577)) (lf 108203214782563847118798886) (lf 3457359)) (node (node (lf 12416393367) (lf 9371927873127721943092) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 10335256602) (lf 1630279) (lf 1630279)) (lf 925805) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 9150666042126304673878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7583965201) (lf 972878680756518968) (lf 7583965201) (lf 7583965201)) (lf 2023543) (lf 102263641554998))) (node (node (node (lf 1351813) (lf 1144046255204073477) (lf 1351813) (lf 1351813)) (node (lf 62125695688745) (lf 7969876222341210996748) (lf 62125695688745) (lf 62125695688745)) (lf 1126020317460381850) (lf 3244321)) (node (node (lf 5436219409) (lf 126450682740782) (lf 5436219409) (lf 5436219409)) (node (lf 11584834534455804051482) (lf 828743701471100948) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 66528037642341) (lf 3440987)) (node (node (lf 1261708) (lf 1035945568885194806) (lf 1261708) (lf 1261708)) (node (lf 5436416069) (lf 11811553312) (lf 5436416069) (lf 5436416069)) (lf 8523735143) (lf 139647037456389)) (node (node (lf 3288670247) (lf 9372063007504822370404) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 107764890763326) (lf 14698569923) (lf 14698569923)) (lf 16577781975) (lf 139646432886789))) (node (node (node (lf 79791760605869320014184452) (lf 7896017206044386557996) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 7305586271203111387150) (lf 12550840499) (lf 12550840499)) (lf 17114587351) (lf 3506479)) (node (node (lf 12013723795) (lf 1035947767908483118) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 82469546360854) (lf 1564735) (lf 1564735)) (lf 136905372803241) (lf 3506535)) (node (node (lf 6375563279) (lf 1144046255204073526) (lf 6375563279) (lf 6375563279)) (node (lf 1663051) (lf 13288128544) (lf 1663051) (lf 1663051)) (lf 132507192074417) (lf 3624255493)) (node (node (lf 12416589993) (lf 16845553686) (lf 12416589993) (lf 12416589993)) (node (lf 48934106587207) (lf 14898937948) (lf 48934106587207) (lf 48934106587207)) (lf 1121530463204868280) (lf 1144016568389681157))) (node (node (node (lf 10403029131) (lf 8855274919476792344620) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 7231871352502177021966) (lf 99517816152213) (lf 99517816152213)) (lf 1876069) (lf 3309881)) (node (node (lf 963853893275631750) (lf 1080962874132054068) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1556664) (lf 108861718052886) (lf 1556664) (lf 1556664)) (lf 614443) (lf 3424627)) (node (node (lf 11476983971) (lf 9371972912422530613306) (lf 11476983971) (lf 11476983971)) (node (lf 129756332376204) (lf 104464745218086) (lf 129756332376204) (lf 129756332376204)) (lf 1666396739890462770) (lf 139646432821253)) (node (node (lf 837764100167843978) (lf 12751495230) (lf 837764100167843978) (lf 837764100167843978)) (lf 135804116066455) (lf 1148555360443678942) (lf 1026940568519524357)))) (node (node (node (node (lf 1335435) (lf 1080989263955099748) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 82472767504396) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1117012018962432152) (lf 3326221)) (node (node (lf 79174434898054) (lf 9372062976718496792620) (lf 79174434898054) (lf 79174434898054)) (node (lf 94300641405253634983526424) (lf 738671705165398036) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 128108608413863) (lf 3424597)) (node (node (lf 14564139161) (lf 9150666023434607001652) (lf 14564139161) (lf 14564139161)) (node (lf 6912925767) (lf 122056126218266) (lf 6912925767) (lf 6912925767)) (lf 892973) (lf 3383707)) (node (node (lf 30239724199971) (lf 8855464095949909688410) (lf 30239724199971) (lf 30239724199971)) (node (lf 16174948497) (lf 127555697705016) (lf 16174948497) (lf 16174948497)) (lf 8121147447) (lf 119855693643830))) (node (node (node (lf 188423) (lf 1144050653720461432) (lf 188423) (lf 188423)) (node (lf 11879686313) (lf 8191246158425383026700) (lf 11879686313) (lf 11879686313)) (lf 6376087639) (lf 3260709)) (node (node (lf 11879456909) (lf 963872580610506798) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 108861583835156) (lf 105015911276699) (lf 105015911276699)) (lf 66528037642281) (lf 3318163)) (node (node (lf 4228128795) (lf 1026940568519524406) (lf 4228128795) (lf 4228128795)) (node (lf 7047094345) (lf 101161244229664) (lf 7047094345) (lf 7047094345)) (lf 8523735087) (lf 963864887317676076)) (node (node (lf 3825541157) (lf 1022395190134030348) (lf 3825541157) (lf 3825541157)) (node (lf 5973368901) (lf 114362363281476) (lf 5973368901) (lf 5973368901)) (lf 1693419988264484920) (lf 963872580610506757))) (node (node (node (lf 1646727) (lf 9371756731943835041836) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 693632410088325134) (lf 12550824083) (lf 12550824083)) (lf 14899937488) (lf 3375413)) (node (node (lf 1220629) (lf 1035953265466703918) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 7305658333195195957270) (lf 4228341807) (lf 4228341807)) (lf 9150634525732254580904) (lf 3359083)) (node (node (lf 10551960982613844508694) (lf 8486466146488078221370) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1794251) (lf 14496235552) (lf 1794251) (lf 1794251)) (lf 132506789224625) (lf 119852807602181)) (node (node (lf 3154485291) (lf 1859616) (lf 3154485291) (lf 3154485291)) (lf 103367511432038939215151126) (lf 25502253148) (lf 981902375571374166))) (node (node (node (lf 11476885643) (lf 8412679162496524402732) (lf 11476885643) (lf 11476885643)) (node (lf 828761849185206420) (lf 101164599672846) (lf 828761849185206420) (lf 828761849185206420)) (lf 13134568224772871192612) (lf 3473723)) (node (node (lf 1253401) (lf 8043618184630142189620) (lf 1253401) (lf 1253401)) (node (lf 13356277955) (lf 999881586957320214) (lf 13356277955) (lf 13356277955)) (lf 1941707) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 9150666026733141884986) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436432399) (lf 122056931524646) (lf 5436432399) (lf 5436432399)) (lf 2007251) (lf 981883680853491717)) (node (node (lf 33538393350181) (lf 16845946950) (lf 33538393350181) (lf 33538393350181)) (lf 9076770979996205891734) (lf 9408965512754617893054) (lf 1035947769988956250))))) (node (node (node (node (node (lf 155659) (lf 1117012562409111557) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 811100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8120901719) (lf 3547567)) (node (node (lf 1206988890464952324) (lf 8486484153190006341676) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 31339772796951) (lf 108861181181966) (lf 31339772796951) (lf 31339772796951)) (lf 9003074085041039229124) (lf 3277117)) (node (node (lf 2214797333) (lf 8486466143189543338036) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 84668569616410) (lf 1613893) (lf 1613893)) (lf 1958059) (lf 3473785)) (node (node (lf 125906229436579) (lf 9150566962934502342742) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375956551) (lf 118759067680816) (lf 6375956551) (lf 6375956551)) (lf 1859795) (lf 1116991671687872517))) (node (node (node (lf 7158066364012550996100) (lf 1144039658738401380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 91268860657676) (lf 26941189316623) (lf 26941189316623)) (lf 12765570287405265141786) (lf 3162391)) (node (node (lf 2214731791) (lf 1080962874132037678) (lf 2214731791) (lf 2214731791)) (node (lf 16711622837) (lf 9932374036) (lf 16711622837) (lf 16711622837)) (lf 9076843046387410583718) (lf 3473751)) (node (node (lf 12550627467) (lf 1026922976333217846) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575462789254) (lf 828753594659684384) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676909) (lf 9060073477)) (node (node (lf 92370185240710) (lf 9371981937213971415130) (lf 92370185240710) (lf 92370185240710)) (node (lf 745555) (lf 13288128572) (lf 745555) (lf 745555)) (lf 7986798647) (lf 126452897726518))) (node (node (node (lf 1368199) (lf 963864884029014060) (lf 1368199) (lf 1368199)) (node (lf 1080961228892078224) (lf 666610812324053006) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8523604059) (lf 3375405)) (node (node (lf 1812111379) (lf 1144016568389681198) (lf 1812111379) (lf 1812111379)) (node (lf 1126002723126591642) (lf 693636812161368086) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 136904835915977) (lf 3457381)) (node (node (lf 4228128783) (lf 1035953265466703926) (lf 4228128783) (lf 4228128783)) (node (lf 15638012103) (lf 12751192096) (lf 15638012103) (lf 15638012103)) (lf 139654084813030) (lf 1026915282100977708)) (node (node (lf 11342766245) (lf 15234875406) (lf 11342766245) (lf 11342766245)) (node (lf 5973254165) (lf 127556637229126) (lf 5973254165) (lf 5973254165)) (lf 136905641238745) (lf 1026922976333217797))) (node (node (node (lf 1646745) (lf 1035922479140749356) (lf 1646745) (lf 1646745)) (node (lf 33538930286613) (lf 78069352366094) (lf 33538930286613) (lf 33538930286613)) (lf 827491) (lf 3424567)) (node (node (lf 1237015) (lf 1144046255204073518) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 82469546590230) (lf 8523341879) (lf 8523341879)) (lf 893003) (lf 3408241)) (node (node (lf 2617548835) (lf 8486484160886587736122) (lf 2617548835) (lf 2617548835)) (node (lf 13624713357) (lf 96768029491236) (lf 13624713357) (lf 13624713357)) (lf 1085497268139327664) (lf 126450682675205)) (node (node (lf 3959775267) (lf 16845684774) (lf 3959775267) (lf 3959775267)) (lf 122610110881943) (lf 1720444884563640414) (lf 1080981567239487574)))) (node (node (node (node (lf 1138821) (lf 1144034161046044762) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 5534662810227242549260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12691900403601495359512) (lf 3227913)) (node (node (lf 1417357) (lf 8486529189186280128556) (lf 1417357) (lf 1417357)) (node (lf 93696104730989123407855638) (lf 9530212366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 3260741)) (node (node (lf 5972959257) (lf 8486484157588052852788) (lf 5972959257) (lf 5972959257)) (node (lf 15369543875) (lf 91269800181786) (lf 15369543875) (lf 15369543875)) (lf 9224444023323630321834) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 9371972927815693402198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920488879407022094) (lf 7969876246530466807864) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16712114357) (lf 1144013269854748679))) (node (node (node (lf 565253) (lf 1117019160485757030) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 828739303424589836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1126021967331868874) (lf 3490079)) (node (node (lf 5435957261) (lf 117653515976750) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 96766955749396) (lf 1531963) (lf 1531963)) (lf 66527500755045) (lf 3293529)) (node (node (lf 10403094669) (lf 1144016568389681206) (lf 10403094669) (lf 10403094669)) (node (lf 5436416071) (lf 11140382752) (lf 5436416071) (lf 5436416071)) (lf 8523751535) (lf 126452897726469)) (node (node (lf 126455045701766) (lf 9371981942711529554020) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698602707) (lf 753724) (lf 14698602707) (lf 14698602707)) (lf 16712130775) (lf 131950455947318))) (node (node (node (lf 598033) (lf 1144008871808188460) (lf 598033) (lf 598033)) (node (lf 3959873587) (lf 6124994650483552600078) (lf 3959873587) (lf 3959873587)) (lf 1040479) (lf 3408175)) (node (node (lf 12013707411) (lf 1117010363385823278) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 855766396733489174) (lf 4094124077) (lf 4094124077)) (lf 136904835899593) (lf 3408231)) (node (node (lf 4228079639) (lf 1080990361923141686) (lf 4228079639) (lf 4228079639)) (node (lf 14564335817) (lf 13153894432) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432) (lf 1144008871808172037)) (node (node (lf 11879653541) (lf 855766399216762902) (lf 11879653541) (lf 11879653541)) (node (lf 1531272257321074708) (lf 14496268376) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 1121531563521933496) (lf 1035930177937129530))) (node (node (node (lf 1006739467) (lf 7896044227642150830124) (lf 1006739467) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 999877188910317582) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1892579) (lf 3211577)) (node (node (lf 5838921751) (lf 981883680853508148) (lf 5838921751) (lf 5838921751)) (node (lf 12819308721) (lf 107762206408726) (lf 12819308721) (lf 12819308721)) (lf 909355) (lf 3539313)) (node (node (lf 11208532131) (lf 8486529196882861523002) (lf 11208532131) (lf 11208532131)) (node (lf 129756332376260) (lf 127554355527716) (lf 129756332376260) (lf 129756332376260)) (lf 811091) (lf 136347495284741)) (node (node (lf 11611234443) (lf 16845832248) (lf 11611234443) (lf 11611234443)) (lf 118211661586583) (lf 14093884494345342271550) (lf 1144031962022789206)))) (node (node (node (node (lf 1335431) (lf 1035953267681312868) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 78074720927756) (lf 130304007577765) (lf 130304007577765)) (lf 136903762043033) (lf 3244301)) (node (node (lf 122891) (lf 9150620983040286703660) (lf 122891) (lf 122891)) (node (lf 66524279136309) (lf 675621310113693716) (lf 66524279136309) (lf 66524279136309)) (lf 108203214782563297027211302) (lf 3490127)) (node (node (lf 14563877015) (lf 9371972909123995729972) (lf 14563877015) (lf 14563877015)) (node (lf 5839069255) (lf 104463939911706) (lf 5839069255) (lf 5839069255)) (lf 7584194605) (lf 3506557)) (node (node (lf 8412526040113757855876) (lf 9372026971011221946454) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712329) (lf 118759604551736) (lf 1712329) (lf 1712329)) (lf 8523817079) (lf 117653515976709))) (node (node (node (lf 1613957) (lf 1144046255673950320) (lf 1613957) (lf 1613957)) (node (lf 62125695688721) (lf 8560172032700990390284) (lf 62125695688721) (lf 62125695688721)) (lf 9224371956382669815962) (lf 3277089)) (node (node (lf 9731956877) (lf 131948911968302) (lf 9731956877) (lf 9731956877)) (node (lf 11584834534455803985946) (lf 101165002326036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 66527500738633) (lf 3473755)) (node (node (lf 1212556) (lf 1080981565829988406) (lf 1212556) (lf 1212556)) (node (lf 5973286981) (lf 101159096746016) (lf 5973286981) (lf 5973286981)) (lf 909415) (lf 94567060062252)) (node (node (lf 3825541159) (lf 9150666050922397696102) (lf 3825541159) (lf 3825541159)) (node (lf 14698569875) (lf 114361960628286) (lf 14698569875) (lf 14698569875)) (lf 2039929) (lf 139646903238710))) (node (node (node (lf 1187975) (lf 8043591158634331406380) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 675618015605342222) (lf 12148170915) (lf 12148170915)) (lf 140202699612375) (lf 3522863)) (node (node (lf 14161207443) (lf 1080983764853276718) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148527) (lf 999881586956828694) (lf 34638576148527) (lf 34638576148527)) (lf 9150666052579048063176) (lf 3539303)) (node (node (lf 4228046863) (lf 1144050653250650166) (lf 4228046863) (lf 4228046863)) (node (lf 745547) (lf 114355383959584) (lf 745547) (lf 745547)) (lf 132507191877809) (lf 102263641554990)) (node (node (lf 15637815465) (lf 16845586458) (lf 15637815465) (lf 15637815465)) (node (lf 48934106488855) (lf 127558247841886) (lf 48934106488855) (lf 48934106488855)) (lf 2089211) (lf 1144016568994218042))) (node (node (node (lf 10403045515) (lf 9150422824656682041388) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 7305658328797149446158) (lf 101716973625493) (lf 101716973625493)) (lf 57731139018789) (lf 3359035)) (node (node (lf 963853893275631750) (lf 1116991671687888948) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1556656) (lf 936831192039817238) (lf 1556656) (lf 1556656)) (lf 13355938164704931299370) (lf 3473779)) (node (node (lf 12013854883) (lf 8855473085556978401338) (lf 12013854883) (lf 12013854883)) (node (lf 129755929673868) (lf 108862791794726) (lf 129755929673868) (lf 129755929673868)) (lf 2023669) (lf 139647037456430)) (node (node (lf 1417261) (lf 16845881406) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 1148555360443678910) (lf 1026940570734198874)))) (node (node (node (node (lf 1597579) (lf 1117018059967332357) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 84671790792716) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12765570287955625001034) (lf 3195157)) (node (node (lf 9664848006) (lf 98959670804526) (lf 9664848006) (lf 9664848006)) (node (lf 11511308765289750265880) (lf 792714901499150356) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 135805189808295) (lf 3490133)) (node (node (lf 1269787) (lf 9372026952319524274228) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 127553684439066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177957) (lf 3408255)) (node (node (lf 56628540203047) (lf 9150612001129799385178) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948553) (lf 12751192124) (lf 16174948553) (lf 16174948553)) (lf 8523800679) (lf 119855827861558))) (node (node (node (lf 319495) (lf 1144050653250650119) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 114358605185036) (lf 11879686289) (lf 11879686289)) (lf 69825364451415) (lf 3309861)) (node (node (lf 14026940557) (lf 981886979388424238) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 114359142055956) (lf 105015911211163) (lf 105015911211163)) (lf 108807456308923179341512744) (lf 3514795)) (node (node (lf 6375612443) (lf 1035947767908483126) (lf 6375612443) (lf 6375612443)) (node (lf 7047159881) (lf 1044936275599491104) (lf 7047159881) (lf 7047159881)) (lf 909359) (lf 981879282806915077)) (node (node (lf 7046766629) (lf 1022431474018287628) (lf 7046766629) (lf 7046766629)) (node (lf 5973368853) (lf 127556503011396) (lf 5973368853) (lf 5973368853)) (lf 1693419988264353848) (lf 963872580610506759))) (node (node (node (lf 1253521) (lf 837764092583657516) (lf 1253521) (lf 1253521)) (node (lf 837768498751226002) (lf 7010456380421731205134) (lf 837768498751226002) (lf 837768498751226002)) (lf 1818840) (lf 3391797)) (node (node (lf 10182836929063844724740) (lf 1117018059967332398) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705583) (lf 91269531746326) (lf 69823216705583) (lf 69823216705583)) (lf 9150666052579047833768) (lf 3391851)) (node (node (lf 10551960982613844508686) (lf 8855401027962940342330) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1663115) (lf 122052099670048) (lf 1663115) (lf 1663115)) (lf 1085498367919587536) (lf 119852807602183)) (node (node (lf 3959791659) (lf 2056224) (lf 3959791659) (lf 3959791659)) (lf 103367511432038389123694614) (lf 25502253116) (lf 1026938369496236037))) (node (node (node (lf 13624369291) (lf 8855401020266358947884) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319140) (lf 9529950222) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 134705812644037) (lf 3506491)) (node (node (lf 1677910037) (lf 8855274923874838855732) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 10067083286) (lf 14161584323) (lf 14161584323)) (lf 1941675) (lf 3375481)) (node (node (lf 88255274378863047984037892) (lf 9372026955618059157562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005703) (lf 127554489745446) (lf 6376005703) (lf 6376005703)) (lf 2007219) (lf 1026919677798285317)) (node (node (lf 26941055082509) (lf 15235416144) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061472918) (lf 3162371) (lf 1035947770123173978))))) (node (node (node (node (node (lf 286731) (lf 1117012563281772634) (lf 286731) (lf 286731)) (node (lf 90673421184014633310388236) (lf 1859676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 5973401625) (lf 3383707)) (node (node (lf 1155211) (lf 8855419034664868462636) (lf 1155211) (lf 1155211)) (node (lf 31339772698647) (lf 114358739402766) (lf 31339772698647) (lf 31339772698647)) (lf 9003074085041039229092) (lf 3350935)) (node (node (lf 3825410069) (lf 8855401024664405458996) (lf 3825410069) (lf 3825410069)) (node (lf 6778560579) (lf 999883785980084250) (lf 6778560579) (lf 6778560579)) (lf 1859787) (lf 3187075)) (node (node (lf 99517413531813) (lf 9371927891819419615318) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375923727) (lf 11811913776) (lf 6375923727) (lf 6375923727)) (lf 1728691) (lf 1116991671687872519))) (node (node (node (lf 106501) (lf 1080990361923141637) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 96766418878476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 122610245066955) (lf 3211543)) (node (node (lf 3288473615) (lf 1116991671687872558) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 7231862348601457147924) (lf 16711622825) (lf 16711622825)) (lf 9076870067985174806694) (lf 3490135)) (node (node (lf 14698111115) (lf 1035930175722176566) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 882796790993436704) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941677) (lf 9060139013)) (node (node (lf 1035920284480454790) (lf 9150666044325327929434) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 680003) (lf 1044949469739221052) (lf 680003) (lf 680003)) (lf 7986667575) (lf 131948911968261))) (node (node (node (lf 1630343) (lf 981879282806931500) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 81373390077966) (lf 1466419) (lf 1466419)) (lf 8523604055) (lf 3391789)) (node (node (lf 3422740499) (lf 981902372551442478) (lf 3422740499) (lf 3422740499)) (node (lf 9224227823600260169882) (lf 84672461881366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136904835915945) (lf 3506533)) (node (node (lf 6375612431) (lf 1080989262411497526) (lf 6375612431) (lf 6375612431)) (node (lf 14027399365) (lf 891820483057057824) (lf 14027399365) (lf 14027399365)) (lf 1974385) (lf 1035922479140667397)) (node (node (lf 11879653543) (lf 16845488142) (lf 11879653543) (lf 11879653543)) (node (lf 6241689621) (lf 13959397456) (lf 6241689621) (lf 6241689621)) (lf 136905641107641) (lf 1026922978682372154))) (node (node (node (lf 1646761) (lf 1080958476085542956) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 855761998686978062) (lf 31339638464533) (lf 31339638464533)) (lf 843875) (lf 3473719)) (node (node (lf 3691192343) (lf 1144050653250650158) (lf 3691192343) (lf 3691192343)) (node (lf 8523341871) (lf 10066821142) (lf 8523341871) (lf 8523341871)) (lf 892971) (lf 3441009)) (node (node (lf 2885984291) (lf 8855419042361449857082) (lf 2885984291) (lf 2885984291)) (node (lf 14027366541) (lf 101166076067876) (lf 14027366541) (lf 14027366541)) (lf 974947) (lf 126452897726510)) (node (node (lf 3959775243) (lf 1044959919931719728) (lf 3959775243) (lf 3959775243)) (lf 119311441649815) (lf 1720444884563640382) (lf 1080981567373705302)))) (node (node (node (node (lf 1204357) (lf 1144034160575987719) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 7231763265011608305676) (lf 97318390292645) (lf 97318390292645)) (lf 14564384969) (lf 3260681)) (node (node (lf 1171471) (lf 8855464070661142249516) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 8560289127390813863950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 57731273252903) (lf 3342661)) (node (node (lf 5973155865) (lf 8855419039062914973748) (lf 5973155865) (lf 5973155865)) (node (lf 15369576645) (lf 96767358402586) (lf 15369576645) (lf 15369576645)) (lf 1941613) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 8855473100950141190230) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920488879004368910) (lf 882806688208945208) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16443547829) (lf 102258474139653))) (node (node (node (lf 1155205) (lf 1117024657909678192) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 101164465455116) (lf 1450033) (lf 1450033)) (lf 1126021967331868826) (lf 3522847)) (node (node (lf 3288604689) (lf 119852807667758) (lf 3288604689) (lf 3288604689)) (node (lf 33539064487963) (lf 7231952420594004721684) (lf 33539064487963) (lf 33539064487963)) (lf 66528037642343) (lf 3359067)) (node (node (lf 10335977612) (lf 981902372551442486) (lf 10335977612) (lf 10335977612)) (node (lf 5973286983) (lf 828759092217905184) (lf 5973286983) (lf 5973286983)) (lf 925807) (lf 131950455947269)) (node (node (lf 1384489) (lf 9150666049822886068324) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 14898937916) (lf 14430134467) (lf 14430134467)) (lf 17114783975) (lf 136347495350277))) (node (node (node (lf 598041) (lf 810742494550982700) (lf 598041) (lf 598041)) (node (lf 3691405347) (lf 675618013457858574) (lf 3691405347) (lf 3691405347)) (lf 14967070935) (lf 3440943)) (node (node (lf 14161191059) (lf 1144031961552699438) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 882787994900365334) (lf 4094074925) (lf 4094074925)) (lf 136904835899561) (lf 3424615)) (node (node (lf 6375563287) (lf 1117019159478976566) (lf 6375563287) (lf 6375563287)) (node (lf 15638077641) (lf 108857825738784) (lf 15638077641) (lf 15638077641)) (lf 111225344864161882050265136) (lf 1144008872412823596)) (node (node (lf 12416524453) (lf 82470016614422) (lf 12416524453) (lf 12416524453)) (node (lf 1531274456344330260) (lf 122060286967896) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 1121531563521802424) (lf 1080966174210916410))) (node (node (node (lf 1812045835) (lf 8043618180232095678508) (lf 1812045835) (lf 1812045835)) (node (lf 11363464594523139899412) (lf 9529720846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1859779) (lf 3227961)) (node (node (lf 84023517546404981246148614) (lf 1026919677798301748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12752191664) (lf 891795195766030358) (lf 12752191664) (lf 12752191664)) (lf 811083) (lf 3359091)) (node (node (lf 11476967587) (lf 8855464078357723643962) (lf 11476967587) (lf 11476967587)) (node (lf 114362766885004) (lf 101166210285606) (lf 114362766885004) (lf 114362766885004)) (lf 811059) (lf 136348368306222)) (node (node (lf 12550758563) (lf 811068) (lf 12550758563) (lf 12550758563)) (lf 122609976533143) (lf 140204310257855) (lf 1144031961552699399)))) (node (node (node (node (lf 1597575) (lf 1080989262411497477) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 7231799293808627335180) (lf 130304007577741) (lf 130304007577741)) (lf 16711885001) (lf 3260685)) (node (node (lf 385039) (lf 9150666019036560490540) (lf 385039) (lf 385039)) (node (lf 66524279136297) (lf 6789077440436839301140) (lf 66524279136297) (lf 66524279136297)) (lf 131407277777095) (lf 3375445)) (node (node (lf 12416393365) (lf 9150620987438333214772) (lf 12416393365) (lf 12416393365)) (node (lf 6912811079) (lf 108861986488346) (lf 6912811079) (lf 6912811079)) (lf 893029) (lf 3539325)) (node (node (lf 1368103) (lf 9372062999808240975958) (lf 1368103) (lf 1368103)) (node (lf 1974481) (lf 12348784696) (lf 1974481) (lf 1974481)) (lf 8121147495) (lf 117656670355510))) (node (node (node (lf 1105927) (lf 1144046255808168048) (lf 1105927) (lf 1105927)) (node (lf 11215841098488869093392) (lf 107761535320076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 761947) (lf 3195173)) (node (node (lf 11879456911) (lf 136347495350318) (lf 11879456911) (lf 11879456911)) (node (lf 11584825526706189451290) (lf 9932603412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 66527500738601) (lf 3490139)) (node (node (lf 2214813719) (lf 1117010363385823286) (lf 2214813719) (lf 2214813719)) (node (lf 7047028805) (lf 882806686598234144) (lf 7047028805) (lf 7047028805)) (lf 7449927727) (lf 94567060127788)) (node (node (lf 7046766631) (lf 9372026979807314968678) (lf 7046766631) (lf 7046766631)) (node (lf 981902380672499858) (lf 12751437886) (lf 981902380672499858) (lf 981902380672499858)) (lf 66527500640313) (lf 139646432886791))) (node (node (node (lf 1253511) (lf 8412526040109193527340) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 8191029986742780477454) (lf 12148170899) (lf 12148170899)) (lf 139652943790294) (lf 3211569)) (node (node (lf 12013756563) (lf 1117012562409111598) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 10066591766) (lf 4228341815) (lf 4228341815)) (lf 9150666052579048063144) (lf 3211625)) (node (node (lf 6375530511) (lf 8043744288718243676218) (lf 6375530511) (lf 6375530511)) (node (lf 614411) (lf 1044949469739221024) (lf 614411) (lf 614411)) (lf 132507057856689) (lf 117653515911173)) (node (node (lf 15637881001) (lf 96763667415072) (lf 15637881001) (lf 15637881001)) (lf 52232641372183) (lf 2056411) (lf 981902372551442437))) (node (node (node (lf 11476787339) (lf 9371783753541599313964) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 91268994875406) (lf 134702591025301) (lf 134702591025301)) (lf 13134568226422340206660) (lf 3391803)) (node (node (lf 117657945956486) (lf 1144013269854765108) (lf 117657945956486) (lf 117657945956486)) (node (lf 1507504) (lf 114359276273686) (lf 1507504) (lf 1507504)) (lf 1958125) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 9150620990736868098106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129756332327052) (lf 118758396592166) (lf 129756332327052) (lf 129756332327052)) (lf 2056437) (lf 98965106638900)) (node (node (lf 26941055131685) (lf 15235317828) (lf 26941055131685) (lf 26941055131685)) (lf 8191327264458147414166) (lf 1148555360443547838) (lf 1026940570868416602)))) (node (node (node (node (lf 1335443) (lf 1117018059967332359) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 9395503116) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12765570287955625000986) (lf 3227925)) (node (node (lf 9597698182) (lf 837768490630152238) (lf 9597698182) (lf 9597698182)) (node (lf 11511308765289616048152) (lf 828743699054985236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076870068535266394310) (lf 3359063)) (node (node (lf 6107389979) (lf 9372062981116543303732) (lf 6107389979) (lf 6107389979)) (node (lf 963880284776317062) (lf 828752495148040224) (lf 963880284776317062) (lf 963880284776317062)) (lf 1974509) (lf 3441023)) (node (node (lf 88858040197222780681601030) (lf 9371972930014716657754) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948497) (lf 936856480001851452) (lf 16174948497) (lf 16174948497)) (lf 8523800663) (lf 125351036895237))) (node (node (node (lf 581639) (lf 1144050653854679160) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 8560262104693537964044) (lf 16174686381) (lf 16174686381)) (lf 6376087639) (lf 3162407)) (node (node (lf 14027202705) (lf 1026922976333217838) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998078634) (lf 122055723565076) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 132506789404901) (lf 3375461)) (node (node (lf 2214780943) (lf 1080983764853276726) (lf 2214780943) (lf 2214780943)) (node (lf 13490512069) (lf 12348489760) (lf 13490512069) (lf 13490512069)) (lf 16175194343) (lf 981879285692973100)) (node (node (lf 3825606697) (lf 16845471756) (lf 3825606697) (lf 3825606697)) (node (lf 6241804357) (lf 114362497499206) (lf 6241804357) (lf 6241804357)) (lf 1693419987324829752) (lf 963872583899070522))) (node (node (node (lf 1384593) (lf 963864884029079596) (lf 1384593) (lf 1384593)) (node (lf 1482805) (lf 693632414114856974) (lf 1482805) (lf 1482805)) (lf 1818832) (lf 3424565)) (node (node (lf 12147925139) (lf 1144039658134208558) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 792716003963699222) (lf 8523341883) (lf 8523341883)) (lf 9150666052578913616040) (lf 3457387)) (node (node (lf 10551960982613441822734) (lf 9150548933142830039098) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14698504387) (lf 753696) (lf 14698504387) (lf 14698504387)) (lf 1085498367919587504) (lf 119855827861550)) (node (node (lf 3154468899) (lf 1022413883576811558) (lf 3154468899) (lf 3154468899)) (lf 122610110882003) (lf 25502122044) (lf 1026938371710943318))) (node (node (node (lf 1155085) (lf 9150548925446248644652) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 104463134605326) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 134705812644005) (lf 3522875)) (node (node (lf 2214797335) (lf 9150422829054728552500) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 122055857782806) (lf 13624729795) (lf 13624729795)) (lf 1958115) (lf 3408249)) (node (node (lf 88255274414891845003001860) (lf 9372062984415078187066) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436399631) (lf 11811651632) (lf 5436399631) (lf 5436399631)) (lf 2023651) (lf 1026919677798285319)) (node (node (lf 33538393350157) (lf 14496325720) (lf 33538393350157) (lf 33538393350157)) (lf 9076798001593970114710) (lf 3260675) (lf 1080983764853276677))))))
set_option maxRecDepth 524288 in
private def p21576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x219a68ac8b5126a2534192809d012e2f7e18d8a848bfb17f4005409999ea08b203cc09900ee01e428646d18b721c1437586d119552c7654981391639142628481f103de16241d8c3af0762009234ac539071617b45ef86949a270bfc1904d118a76113404b8c1f189208b2687c58b0992172a2e9c5370b3a17b22e8c5d10aea174a686c46313a7105c4e94d0b822a044c2e74d0980b200540c84b05960a2b4c0a58a6a9a0b119c29b85a51a09340e16e8d029a0f140c1ba4d05833a124a56dc19d15b5340e29d86749a0331941134cff8a2e177267ec5a919e11926375864899f72dac55b826717152ff60f08bfc95b703b418d8ada989708bc11346758bba312c33a46938dd61a4a67cc031005e04d212ec25d0b1133de0f082d5056133d6328867a982f305c2b94c678a6e16940ce8c6704553386670805299e7014c670808499e315042fa4cef8a8233b61cb855c99d714fc2504ce98b5a10442e546c58dd61b12673c5330921183637d860d00a5334e0298cd302f51b0e36187030e21339608980688c4b1c1c31249d3883201a2378c70f0de215ca3e6c9d3050e27923c0c7cd05961e0266eccdd0c511876384861c99c7216c165887699c3184c3054cdf8c6605821cfc39f00d1199638186648de71c0c37985728cbb1c3c32e4cdd8df618ca62ec5a307b2317424846138e12184a66dc34d0b95336611f82f699af275409b89d299ab1a5c1e54cd38c6e182a31cc6fb0c71334605c8068999f046c0344ccd8486090403442b583ba0b3415a4ccb8202043c1ed4cc9856a19fc2124301875a0c0418f4cc784b6096463c4cc5849a047c606841f0cff19fc34486b8998717542d785430be9330616c8c8c995b169c65646a38e061a8a65fc6bd0d2932f605f806899771a2433f4cb98cce32de37586d098af0b6462b4cb5849a0b5c15846758e3219d42f38cb38ad60ac2658cc150e15317e2338c5e995f167429985e4995b03b41484cab86361242654c35517d9329e05b809a98fb0d2c0344bdd833a08b2162c5d917b60b145ee825904b631f2307c60f00a52f6e2ec850b03de07c45ed466f8c661bec33746738d7619ca652c3ab07b5136e24d84da9947147c2ae4ca18a5a179264fc6df09e932762a085f2993703b457f4c998b6217ca64bc31b178531ee2ec858704b2096c63d84348e1b17640948431085e142c2c382c68c0318043864c95811a04ca643cc870d45324e2938bf88d5f07ac5fc46078d5e181c38585da99231c6c3574c8f8a8217e2646c5a10bd1310e0298c43053d322e27285da87fb034407c42c38bb20b0a1fbc3fd0b020fda644c53b0b420b8c2f34c878e061c7a642c5db0caa320e2ce85330bcd125623384948db7072c0e284868d6f181c36d84f48c07180c35b4c818bb20b1263ac5d918e9303e22085db0e16181c3578719181d31fe38786b098fb0d8463dc35f004931e61ae8359004931de2938c5898eb04841624c738d9e1c7a638c46f08e20092637c59f088e1792636c54d18d71c3438786e48dc72f9c3714c6988d6149461a465598961c62302c6050ca9319e2498c658c9e1b3e38186ce98c707841134c6183b608c411345018a0a13dc10d42bf8a0a140415f46dd8dba13d262fc31b0929317636886eb0d49316e27a86b50dd61b7a62cc08d043d315e12682b098ab078412682b898a704540784c5187460f62627c50509ee2fe2626c6af18971c6c38546518dd61942624c6510dd61c82079c09f013a006402e80f2988f032407141a5808a0692622c29d00a6310e338860f8dc2183a24cc2fb0641069e0228499034d0a0e01981c502da064213dc27b0afa0a0a067c045038e0692066c0cf019a1622620c253057d30fe1ef83e30b1130f606c8429076d30ee018811700d130c624d8345186130e60b6818e97ef011c61d4b57859a2fda5a8cc350a1a175c0954b4b98722d2c1998b56968f2d1c5a8832b16952d1e1988337168d30ee17f831e98730cec19b8b48986f0cfc1a0836c986b17640f5850c986301146184aa1825a2a82000c007000206ec0bd4c338856143232bc35b0a1908de32b8236986306a40118322985f011c1a28068985b2d8c2a48b5898570bb459946578cae18de384863698530714022816d0351309e02281c7035519de1ca80688c570ae40af86770e1e18aa612c6af0c0e1c2c2f04c238cea19f430386030e161adc21084e50bc1308615382a900d1307e2d082e50bd930761a78068983730642f0870b0c0e19d437782b109e215ca60cc4e309ce15cc1588c178de61c0c33c4c158e3619d2609c24d0b420ae4608cc050bcd2f665ec8434890b11ac2424bfb8bae2fea607c53906aa17942b4841c981b047c15c4c0b81da056a604c30d0049300628d82cf0bb92fde60086070e162fdc33b86010e3a301e2f584e10bb9301638e8c038e1e19da600c6750e320acc2b585e897ff14e42f54bfd84960ac25fdc35b08652fe6046821c97ef0ad427385dc97eb176415f4bf38d5e1ac430386010e161c742ed84e10bc92fc62ed84e517d92fbe29d81db0bce13d438e86dd8e1e1b725f6c3a5086e10725f5c2fb067e162c1884be9823e0ad25f3c71b0e312f9628d85da97c716845f0c5390bc92f7e301872297bb10cc2c382c497b710cc5ecc3b3076a00925ebc2ff064d135e0f081dd1095135626a806709ad) (ReplayFast.packedGroup 6 0x2e0c0478d1b188d34be04b8a829a57112449a4d2781a2345608980f09707023c11cc8b51a2a025c02e809d1521023e0478239129a25446938935064a0c6c6958405178108e621c808f129a119c69489350b4634bc4a98533195e1c8438e8693196e1804192831b0dea12540db87ad0f4e1eac3d482a50552308447980f701422d4c6008af301fe219c09f8659071a2e0c19d82389a5f10e42288d2f127d34ce0eb84d89a6307ac6404d2f8f4e1eac0b546d386aa0eac36686d318fe32fc3538425071e052c1ee416b863614d41aa83ab0b46119c5f686b50d661a4c65b86a30de60e3c1c486f5092a0f6404b8093067606dc0b5840700a6190c0cf4d2d98fe2fb2695c11b083533ce1d5840517da2f661ec86a30d652c5e03a809e8ba72d8c5ad85b7167d10560c5827c811f2c5c04780630ba633cc20a841312a213745ec8bd49957140c2164b17811e0174031894d1956254426e8d29126a0c9418d8b91178a16dc5e0811516a62bcc09f8137162d34a64a68d278872114c2278953127e32bc692c71d1a3331fc6544cab929a023c20c80630ba213642c585cf0b52254c29984a9082a24d423386f50d9e1c7c68c88b497e331fc3008bf08c4b03bc31285fe882b16b403184150ba232ac2e74d2386b610b2690c075194d2c5e5428b171a3f01d404d4d1d8b5217ca370c5a30e421c7c65b86a30dc20f642548d1788021742679c94d126a0c9464b4bdf84960ae2047c08f0872174e2218449089a24fc49a8953188e140c679408f811e0e4445a894d012e174c4a98c9f1522114c49a832517bd327e05c809c87170d541c58bec8d2b1a4c35a45d385ce174c39086930b3a14dc04b8695071a0d4c1aa831b127e344449a438b8d6a1a4c1c5408f993e023c2d88d17087217cc68dc503088633cc49f4d17993e023c2298d15916a025c548809f003201d45b080f1163604dc57f4d1394de050452c4ce7839a0652662c1d509b132161d28c5d86aa107232cc23d047601a2047c953089a023a27ac0d101e1023e64f894d09ea0bdc6138c6112a222d44a982e70ba61c7463f87210ca2023c64288b512a60b9c2e987210ca214dc62e8bd916f60f9c2478bc2811f254c45a82e70a6e023c04b8a928473014c32c8238990b113c654893e89eb327c45a895305ce253464284f519ce16b40ea8cc509b1321628784fb190a10dc49f8d11889e33ce1d6842c89eb13d4673c4110ba113d62d684f5198b162c20885ce89eb12a445a895305ce253429b894709b213d40e88d169957162c26c4c9f85ee253445a87ad193e0c9468a8097016e2a1264fc31b1269319e0f082b898c3075426e4c5d916a254c1738aff011e2a4409f8b6098ab02dc04e4c3d83b61ba2047c22f0f5a1ea404780b7045201a40ed823b10cd304e5bb848f17812f665cc85b7179d1c6e17d832281d303a4075870f8bfa17fa384c4050b711c1e0138cf28dbf077436f4079808201e2381c46718b91c0616b8cc48df7175c5ec46f985c2344237bc46718cd1bd62d18caa8dd70b6460946e188ce339a36cc53118c103ce02180f28d970b5462a43df87be30f223bc46508ed037601480dc8923119c248417d805605f20bfc02b02fd05ee015817a861700b41854081804e0202041c02701050216013808481df00ec07741a1807a06820cfc03d033d0c7601f831c8927119c24946478e1e191a34cc70f0d311b0638786c08c171c6c30546bd8e361b2a34fc71b0d3d198638d866080171b84005468d8dc21a3231dc6e10c75185e37086168d231bec36c46418df61902314c6fb0c51187e37d861e8d131bec34846698d1219a2325c6890c9518be344862e8d4f1af4353469d8d7a1a72316c6bd0c591ba63758c9e8d771bac374469b8e061c0232fc7030cbd1a3e381869a8d0f1a1c34746598d761962321c6bb0c8518f635d863c8d171c2434546818e121a022fec7070bf918fe383863e8ae71be42b946ef8dee15ca308c6f50ae5182e377857280a7184402946098c16014a2ffc60900a5002e2ff800a9a1305e423d46b18e1e1ac4212447988ca11e223dc46508f533f60238d1298a7010c6294cf18baa33f2675c5d519e1329e0208ca6993b11b467546af8a4e1aba180c0470601323e2ea8c8e9933175464e4c478baa32620d3c1c7034d31060e281a48db711ac36d40318062311a24cc04709310ff602183fc987314e46374c318bb23102611c1c518712fae0e58c30835301140d441ad808a06b2191c04706450c9e02383268643011c190431f808e0c7a192c04706492f5e0238bd68bef17542fb45f58baa17d22fcc5d50bf117ce2ea85f28bf717542fd41ab808a06aa0c7c033031d10c62eb8430885f175c21742c78bb20b1a21ac5d7086910b62eb842c8867175c219417788e205da181c46f0605027e020809e894f11b425340f5808603d207cc04301f103de02180f6813b010404e409b8082026a071c03101c503c602180f0890f11ac243448988d61222252c46d0949128e23684a2894311b4250449f88da127a0c6c033031906560198194832300cc0c841938066064a188c03506210b062ec82c0891711ac2454a218066342238cc03517d51b7e166811f18462fa20ffc1ff03f6288227acc830e421bac36f87190e361afc233851708ee13d4182835306d93466173844b0ba5345e0ec81db0436)) (q (ReplayFast.packedGroup 6 0x18540404de989020c426f3c0050105379617d871b09820c426f1c071016a026a6f0c5670ade377e2f38c050561064610e821f039a0642636cc6d0bb531f601a8c7c9bbb1a6c2dd4ddb89c2179a6ecc60b0df91b0e3618476954f00a4016802b154d375e28d85dc9bab346c2ef4dd38b06161c1fc4dd183c208a238dc33f0e35373e34d871e9b9b05940bd4dcb8426063a6e4c5170a3621ea6e3c19d0df137162be8c808c4f037430e86269b8714ec2f64a678296299a6e0c1bd0c1d0b0e17482c29b7f0e8c6c242c385820b0c2c185050be936f606880f49b7709241464db983b635b26dbc505058d36d65f1808e9b6709243794db185ce17a26d6c2e71b5936be1658bfc9b5b14ec2f54dab8b2e1bca6d4c2db03c230326d3c0ab0109369608f82b69b47062c1404da186aa14f41c74d9f88e60c2a6cec19d1959366e3348572882b163c20a4d998bb619542f445098a1232026c0c4111b01365e2918d958b1e12120d1c58b0345364e277841c9aeb146c6ba46998d321a826c8c2e9057f17dc2fc8583057d363e2d485f69b1b16942cd89b49aff0ba46bf85f89b1716ac2534d518b1635426c0c5ad1b0136262d0859b137135ce1248d729b0f16a46c04d8581da360e20283da9ac709346b14d818b1a0a942e74d7f8a0a30c26bec11101e135ee1298c809af3062c2434d778b66128265cc5a5033a341465c828a9aeb0b3c2f04d7388ce16943794d7184a60b02142c2850de530f629e8c3c9adf07741668cb49adb025c29e82289ad7182c3854d69833a2dca6b3cb171995359607080689ac7092447e4d6181da32926afc0ed0b4e3292159c24d0565357608a80f69ab707240d5442186aa10826acc5750afa0afc2fa4d5783de2fd26a6c18b18ed352e129827e9a93062c292848a9a6b148c18847a986b62fca36bc401052616f2345c2530b1113162ca86d6884f1c7430085da84c3145c2ed40e983d630c2047c08f01d2321c4a9844d04c215ec07484271a4624fa213c08f01d2321c4a98261084e1ea2130c08f01d2321c4a9844d098a254469a893f011e03a464389530b2a14e42f2871f0e3a1a3c351869b0c02348c1d689350d16098269ac08f01d2321c4a984c50f5325442ca808f01d2321c4a984c78a723522262c5b5011e25442d584c501d21eb43d4845f08ba0e644e98c21098e17320d1c5ab0345321e2d785430be5109e2c58947086e109a5f9c527011a0dca5f8c4370daf2fc45f9841d0e3a1b5a3d5c2a50b991bbe64383da8daf13ac2f24427874a2fc428b871d0bb61c2c648841d09d6109a0f1c4a90626127a0d1c4c10db503a604786ef1a96254c0d18439089e03a20efc1eb02523202074c93518721c8c316871f0d361a8c39086510b3e15ec2ba85390f4e1eac1d186d712a210142dc85bd07b20f6c25481c306260c6418a849f094a140c0cb8433116a04741738097045a057411581df03c602bc07446d7926a0e8c2cf857b0b1a162c479894708ca34d46a989288347068c4a8808f0dde352c4a985390b2a10e42f2871f0d1e1a8c34d871d0c021b5c22782611269332e04b8a7e84c318044a385170bba11943d687a70f561ea420283a30b7216f41ec86f1199612a425a84b705260c4c123826106b60bdc479829904fe09f433880db01c2073430783cd01420c14034839506da13dc2938c2309451b5e4a8844f126a10e4345c473091a10141d185b90b7a0f641ed84a90662332c0e18313063203ac25e86d70c3a1a2c36d858108e61eb43d4835b0a460c2c2198485090e0f3418680dd1802049c09188670306009236dc49f094a13dc36d8d4c9aab19542ee4427884e17aa0b8c17103190b1609482c49aa70d6c09484328347352c4a986ef089e24d42cf85390872068c2f6842785ce22d20d1c6ef089e24d41d1808f0b5613146a589530b3e175c21c846d0f5a1ea438f86a31aa2251c23286f3048e16241d983b5084e0c0418885ab098a068c2e78463073230820d1c5ab083211641b7836d010e022c27b802500d2068c2534d518b5613042e585cd08020a9c1ec8313093e129427b8d4d834a05b42434d4b88a21bba69ec24b059634f26a1c2fb063d34f62ee8cb105651bbe21c808f127e0d546a1893508ae16bc2a18d3d0dde0d542c58d4d128d34f60478d4308ae150c2d7893f126a0d5421c8d4b0ddf2fb44a846a78d4e1bba5f6c59919e610145f683130d6634f424f4d4f86a2127a6a5c08f1a86115c2d7893f098a352c4a383550872353628b8bed086e181a262c417098a172a6a5c5430b5e13042e6849f0942072418f80230349350e49f843908a6254c29c8d4312a216546a4cd250bc9351e28b8c0e9a87114c49f84391a85351609b8aea9a8710444a98539116a025c1c58d418722118a694cb5916a60dfc537494d8396069211cc5170c0d05ae38a85da811f34a40b5808f00ca08e4224844d126a254c1d6840f188e16c4281894c9a5324fc2218238929b0fe427a8434847308e40b5cd29126a35044a8894d0636168c21c87a70f5610141d1816b07b224fc35184510e3e30e44a94d41811e105c1ca84629a7f1af437e4d3d8d3612a42dc4d3b96b62d4c1ea8ad69a73176c30086a09a6f148c18784849a6b0b7c12585ed0de21c72695c29304f92e0e30186ee811f2e0c047844d12a5023e5c1808f1a55346e30086fe811f) (q (ReplayFast.packedGroup 6 0x6a601c81a8867f0cfc2444e838692136a343c5af0d0d35262c78d4899fb0d0467e4c4182da310224cc33f0931308e0198c2298230b646088c569cbb077416c82b0998f16bc4a64427884e33b212bc2571cb931d663c8cc718e93a066aa8cec989331246b64e7f99761c5c2ef44cb899634da0f6c58f031631dc71f81ed03d2009412b80df0501377e11f86ae89c313842738dde9cfb025c29e82e7089a17b439086510d2608b4279838e999f074c6674e7b839a063273cc34f0ab639de0ea84de8cc71bc4331828a9ca7394c18845ff867202cc2ff4e75869a106a739c341064939c666684dc9cdf16cc25241038076040c3064d95831a36540c74e6d8b16121a30dc557042a0912185c0510096021430d830a9cd702e468f4e6988220fda733c1c31ccb043c30641c5984607142c78d369cc7005c18849e383aa278a03ec07d00f61432730c0bf03aa156c1224e5f8ab6318272ec25500491a2e2ec868a986b34c461a8125024231c203cc0b700f108a629882289817112c6054d359a6a0dca72dc3ad08aa10b2605cbe3181618b439146d18b4610143684e598a3e07542ad8c7d06d9395e0f086ea8d57183c355840c9cab14742434df381b237ca041c06d0146020a729c523090d394601683330c1d390e1a1806899c3170c2e380cc844333847214219843213f41104e4f804237a2726c11b0b920aaa725c34b0621392608d85c906a2106a723c345063d390e05680829c830d0c18f4e078c62058207ac0c901e937fe01f8dfe801f003c0098068801b003400880688e37184c38d427781c609c413b85889be30f941064de9869637a20e2c1c51c8136f60368080841b04546de42038406139c1064def869637c26bcc0530ce60a626a1c03d0662123c02986430341336e011801f062201940714cd381a2314a60ec1b102ca05fa5f5c1d7039e121a4f3c33f1a85278e05f8c1c93bf02b404249bd84ca041c06e483d84d23732017c033005e087a40fc60f0b6e19c414f406f80de02023f0c16519a51e1e05580b113791dfe30686090c2a1c6e30e8dee8e331c644f381b313c51c660e081b713bd1b8e28886e289b711ac2378310893b0d1c188449b8afe15e41a78cda8907019403184d88247049c091802488fb14b42ca85e687e7163c6bc41a9807606a452c42838686106a0d4c1a9007e2a1414183e715120fcc24d8a47093a2a0438c82fb0912163c23e84831525127624d8a47007e2a1414183e7078a2a2224dc3f3007e2a1414183e7151206a401e8a77006209e413b858d0b1e29c453d84891502126c54981cb09b5126e2db8475103d122617d831087e700fc542828307ce2a2419f8a8107822a32141c28300ca03da141c283151200fc542803d14ee2fac54983f301ea044452383c51a862a021f9c1a90042032452383f30906163c18883ec890706a401e8a771c0e29ec2db8787078a099c5408a7109060c421f9c03f150a1c641f6c3c515010a0e01f8a85007a29dc5f58a93035204541a180f5083603242c687190b8e162c5238a8114f60a0c538826708ea1dfa0d4c03d14ee00fc54289c7138a06a408a83e7068603d401080d5093a0c8a0d4c03d14ee00fc54289c7138a12241f683f30b1203540ba849b0352018c078449b807e2a141f78a91138a271c1f980d5151200f453b849b1c86321c549871b0b6e345453d471b889a20f2244c03d14ee00fc5428489093a27144e380d501f11226544803d14ee00fc542871b1502391c6148beb14e2122454984750fc2101440f4e4797d6391c08985d09c8f03d45f5801f0ba239160e481a89c87126c24e85ca806304440184e4182da06326abc2591aad2536253894d093d38fe291830d091538f6293821e9c7716a471a4e39817e0bd21b8c0bb017e0dc22aac5590aaa143263dc35b08611bee2c38c7a83e3142c0f781f10df538de1748c8e97e30e942208bf099db16842f345659aaa17922b1c56509ee158a5edc51f19d91bd623386f4858f161c2148bdb058d31362ed8c4d18b938d617485f49a37176c68d85b882d7180c289816a87eb12442dc831308020fd2368c52f08ce12bc3684e33822603da718c6bd0e1531ee21a836118f538be1d683f499bf183466f4e2d896616e2607c437181d384670884789c57113c6914e299c2216e2713c5b91a7e12421dec5e709da0ac2135c65f0d361bcc13583bd0b7938962dd869b0dcd388e25f853f0ab938862a08c469c3f11442f94e1d8492182a70dc1dd05613866254822f0a991b8e296859509661b8c2f34c0b85ca302a695c7210e3e1b1434d84790b7605e46954e178b0609f210dc18b0a4a086a360c6c10dc937766ee871e9c2b12cc23c8e110b75384e25984769c231b0437f4e0f97ce179a706c25701be09fa705c2cb0bb934261828d089b170eb45fd4d798a4a35e2371c6e30a9517162e285c10b11035606a80d30b110dde26c8d8b09bd0dbe1bb84fb06dd382612c81ef1901188e06e82990ce6188a703c11303920aaa702c4fd0a160dca609c27501c51a1e2a185fa8c371a1c30d4bd198262f42701c3450649380627b850306e531b62898c6c9bff0cc43064dfd89f6142c10d4dfb85420bba6fcc36306d214326fbc1bb005600ec080860e8c2332dc3084df583ea063a6f9c0d70b1137c624084de9bdf037400280809bdb18e430a80849bd7) (ReplayFast.packedGroup 6 0x371e0ed8dc69e9714747a544278a5a109a773c4b31dcd3d6e1df8e129c5307741668f3d19620ac2709c4b31c52384a7acc445182d3d5e0ce8ede982f0b5c12683a5023e3d5421284f309de305c6064ddb8de21bcc38e87111bb53d5616b824d023e2aca7a9c59519413c9638f8f250e393c2e1d18f0a9ea311b426a8a0a87930e8c1e4426f849609ba7a7c2e70bcd0b2616f82c899ab0e8c202860b19a9107637986b308393d3625984650b2a1c8438f86c50d363b9c3794f4b897e157a7a3ceeb0d692fa608f843717d219f465d86030e2e3d1a775c3551dd53d2611f82f49e8f17842728eb482b7102c2de810b0202056a005c161001618d2242c51d0909376e6ed85da886b049c1b084349e8b14e422685e49e8704745fd4c4f847e313a24ac5330929340e16681dd0a36340a645cc7f0c02322c75a4f418d66078e2cc840507461a8c34d83d903c61c2279fc69b0b2e12bc6d583b90b713cf61668dd69cff0b2c73f4cf3863633ca79dc5110dd1369660a8da49e7304c409a807302553cde16d8e869e6b378c0974f33987a1ad2646c71f19193cc65d58bb10b6e2e2a797c5031e5b0eb422a84349e57142c2194f2984d619e2793c26b0e2114262d985089e4b1bcc63f8d929d8f300c763443d887a131a791c53b0bcd3c862598e13078216e2707ce0f0e150ef633c871f077937862788de09cff39fc5fe4f1f94fa051c5a143f98b2a2fc21fbc06d014602021d7c3f907ee0ebc1904f1d80fa04aa78dc1291ae13c661ad8e5a9e2f16c422a85f69e2b10dc303c6071dc53c4e22a8c469df3025c53e4ec79df21bc261acec71ad9060612981eb186a31dc0c08c749e0710147814f1185121bca787ced506e938762cd8e1c9e1b150c24f4f0b8b3237643844f09829e0a32783c3b517f53c161cb87a89e070c6c1ec4d838746360a780c35b06e53bfe2cd892c9de316e41e084769b57119c6d543c9880a1c2477883c89dfb0dcc24ec49d06e9306e1268c1a9df7095c2c44c658746319277cc4f10ade0ac260dc3a318353bde21d8ca89deb10dc2104eb5886e3ad2779c33b0c193bc625483050909186633986188d570cd43554eef820e0f2a115c03d007208aa320c64103413bb61dc85bc9dd714f43744ee986fa12426a4c3a31a91306e2d38c1a9dcf16e41dd8e129dcb011402384a69dc710dc6424ee184d61c442ef4c85888632120c3c3a5030d09ae2cd824904d53b7e29584af0b2e124a76ec1291b1538be45183f311a1031606280dc879f00a401683ce9c0b12bc2cb85ba9813047c6044da38a5e1532632c46718c90976010802304b935262d386f28413146436286491a920824182807f06dd352628c84769877037c13d4415811a3814649434b889e38ba044c58f1a920fcc0c58da3082a2fac1a58219011230ea384c5990e113b6e032806309bd3b661c8836c98cb168c3794227844e3194249402f811a2abc0174e9384aa3a4a76bc5430b5e128267ac0cb01c52d7667a8d6c95671acc35c86f3197613c415c46d386361b4c37a4aaf81c234fa211cb5d155e2aca0c3c355084500be29385051c0238f401781870ced3a4e0f48e929dab13ec285821e9da7378c09943b7876e04aa768c12b019604d2767c45118f5360e2cc8d829d9b00840954ecb9be604aa6d1c58f1b45195e28f86569b67166c6d94ec99ada3024763cc7f0c992e360c0821e96bb2acc1e183c717192ac65358ad302ae2d72557caaf07822ac269fc08d026930261d2844306aa109237dc19d1a7d07c60f886fb19010dae2c78c0886cb0d941b5850c9d8b119c2d2819d0cc538562888e148d8314442598e130d821532761cd1501e2038413f4ec189ee3afe281836c9d7b0d241884ebb8a621532604c523090a30242434eb98b3210142de4eb7889236fa6a7c11901c52e3e2598b8e9727106c1418d4e971f12bc4d64ab397262acc1e28b8e9d6b0e942114eb3935210ec4ca4d3f8b2e14ac25784931a7e16ea758c36f06e600d463c4eaf8a6a3ab618d86d309290ede00e83b69d570e943784c09830a3022754ccb709293a9e11f85210ac13a960f0824d033a3a8e14582271d4319443334e178aea385a74fc6c50d7611e40fd854c9d3b29ec7198a5880ef2c5c04f807719013a6e71980f7022209fa74cc51708f1048e74b8123085e10c41da836100493a5e1d9835f08593a561ad808d0a4e0dd2749c18102ed34261cb808d1c0a0dbc6848c768cef0e6433b4e9181be04c2747c27b1bfa086409684329d1b17746588cb49bbb377423e4d01833a340470d4e8b895a3412744c4b31d0938ae1d68e2a8323149c0c84e259c4a15326e7c2e31d0a373c23e4d558c961c5a1cfcd550bcd0e761ce839e9d0f382c6588dae9c3712ac68242c984960b2470d42f1845e0a4c1784e85852a166c2dd4e7183aa39c2284c5d90a11109e28984269d03144c7404d43836e350a13bc11704ed188e08386228da7110c3694cf38b3233ca6c2c5a71b0930462d08c109ccf0cf47334e5d8b2a15926f0c4e91bc136fe2d38dbe99db093472e4cc78a86331a30dc52d19d907160ea861a806700cc0e2483d836220f26f2c34b1bc9397e1a78e5e81eb044407a4def83a237ba726c1d71c9937360d88dcc9c2714447094c13822e304a37ac5350de9388e28e8e229b9707346e54489889a2f8a1efc2fd07bd)))) (q (q (ReplayFast.packedGroup 6 0x106c0588f0b19aa041408d811502c20cec0148b9715fa18cc14b803b0c190ee60ad821b04d63d6c126859b0fda1fc46b58dd5131a242c0f683b911013d6e20089d9872e118a278c2d7057109ae7c4821b02b6166c1268f0709e20e8c4ca87ed0fe2144c7738f7104d6263444081ed121513c60ad859b049a35ac7ad87110e161bcc60a84f113b2273c7c0c24d05ae04dc15c4f5b8bb6177c5f2851305963e0a793c3a50746261a271c2cb09c50ee628d8f70843738ac1dc8f7b04352fe604b8a76921b26643fd87fd121a07b4442421b87723e042d8824d0436114c64385f30bee117c22e84f70a0a14a41698391069a104c7148bf90a263c9c46987fd110a3a1c017890c97f3200c40088870cb22fe279fcf5b1bb13c9e2578f3f0dce152a73fc2611c623a2a10dc3b91f0216c42cd824d08a6321c62385f70a0a14a41698e291cfe144c77385db0e261c4465b86bb0d363c9c2578f571d0a2344423821b11453c9e2898885133209ac10d890c9cff0934714880311aa221c73f802f121d184625786109bab166c14a82cb1baa16f21dcc3b91f020efe0ad824d055a0b5c7148f2711150ee60ad8f811352144c408880d077211944cf8f850e1630547c343b982b63e044d48513102220342cd824d1f123e341dc83bf1c26267c7c287110e161a6c60a85bd052a244c6b78f8a9f0b20444068e0b1e7a3e127c6c51310222034378860b0dfe1afc3858f211c163cf47c2899e9f1707b44454f8982b63e044d485130bb61c2c60a859b049a3b9c4cf8811101a3e1e6b7826b1f0b222c0f689129f073e0c4d84cf7849a33da7c1c837106a24740f688989f03166c2af4dd988ca37647164f7b88a638827b7c1e105613d26296854a9e5f14e42f34e19823a04ca0bec17d04d9086e1f98e19043517fe14982a1054617fa5f5cbeb055537861cb8e2282b73784156815a9e4f0bac7a44f0988363afe28f839706a20d2475f8bda9ddb0a8c1d44ea385460e72660cc031edd2ede29c84e1888e17b21cfc24d05b213842ee8f7b073d056e0ad8e2b05b209342cd85b51d463c241498e8105da10e44f98bb719821c7c34d8eed0de53c262f183a89d47178c39f4e8193d6046c22e4d3780be01741554ccb9a4627ac22e857b0b0e3cba4f5c45d1cea117a3a1c20f042a143239fc2eb05e917fe78485ba877b15342a585ff0b71056e0ad83bd05ca23ec3e0886f0b361d0c4b3823f0a72179c38f869b0e7e3a123e0c295059e30044f78f268e8723ec14a859b08fa3a04213871f059e1a6c43785bd011a34fc1dc81330196038c6d9811713d50ef617283bd12ce178c28f8397117a3df404f870f85d6332a1dec2e50a2614b43e087c30b3611f421387210e3e1b1435d869b0e1e3c8425489630b1e148c69b848703120ef417b8e0d045e0dac2a883911ef90ef6151827500d2022c09a41e7819e0bda0adc59b049a0b640ad83bd1c5221543a181e7121d2ed60658d4e8e8708fc17b82930a72179c38f869b0b761cfe2548661872e158a0adc15b1f02093416c8e290bc6166c1d482eb05260a8c1508b4505ea3d24330822f0e861cf439f8741108e16f41ce853b03c210242058bb51d4602c40cc8cde8cc30b6437e8be70bce13b43304f81849a0b64714888711aa14ec0f086eb1e9b047464a461188ce18446824f0989520e742b14e2f872e117a6b2c40108c5198616c824d0dfe1bf46018be70cc20ae47848cc087530bac179415b85b209347a68e2907520b64289859b0e1e12a416c847d0e3e09342138f3f1e9a097c0ad83f30fee266401785b3094238bc0cb81e10df11c3e23e87210d7614b46ee854d0db70a4c11782f6875332341d3c7d90fb626040f6887883cf0b64126847d0e3a300c71483bd10aa02344518f6f0265056e25482d908fa1c7c12684271e7e38a47a688850e861cf439f88830e8216cc2c785230db634dc24383130312056c08e81330262022c6b2415b889a12e425d82d908fa1c8c316871f0d361c84349852d049a166c375815b09e213cc0f381e50de60e3c1d483a701261c3a72bc53b1cad32361728c8c88d311a4127860a9eff08c46dc4f7d810e0d741b94f298a4631e479480249e5f0a8c08c827e9e530c341b642af8c02322c15785de9b43025c6d04dbb852a36ea65acf2f1e25138e14a826b09ce138c7948cb4873f13841cf4e0f874a383a7bdc70b09da305462b4bdd8ca22f727bcc1db0462081a7bbcb1715193dd62228db09e9714fc7a584bf0b66033c64e4d618b36101421f8d609ee707ec6b64f69826e2cb2649c0131ed10e6e11f8c930a0a0e6a069c0d301f13dc61668d6f1962178260bc3bf0de5157e2218c168a4310fc60b439b8a4208fc2af8ea7069e0e6c17b4e0f886e376e6ed84e309d2383c2ed4f6f823a1b2a646cf6108961a8c646426b852a0b2c7058e8d0e2213c41354ee78a26176c6b587130e221b1434d8ee69d0314b47404f0781f20ff47834f6d89663a7a1dec2cb0779181e28986068cc7119c0ce82e10cc53dae28985da9ed3015c0714f67887217ea7b2c05d04890e6e15182a1199a01a41cd85609ad711946b582609ec7166c5f84f59852a1bea6f0c5951eb10ef614a82d9049a16541de8de104d53d367a6847c9ec3112c6df4cf386aa33ca6c9c7110e161bcc6488d929d533aa43524f5f8a3a15727aec2cf073d) (q (ReplayFast.packedGroup 6 0x1c5615685790aee15d440c811f08421acc30181e30e2a2f94308887a90330ab42bc85770aea26040f1871117ca20563088882877f163c4a586c1055e20541df87110e161a8c6488ee31d6e228240ac825104610dc162899e877f2f942ed88930a1e144c4d8853f047e0efa409c57b0af215dc0178aaf1a7e184413c87a91d1e08ec33b47a38aae14323d0cc351dc517d621b8c8a870b00bc0c042238a6e119c21b8513095e249c2ed8c6d0e26088c77542af870a16545f882af0b1e17d43d087a3058a24ea2fac385119214ec2ca85f505a6179c3908cb7055e163c4098f5711b6266c40d88190589204e40a8813058a266246dc38511920abc2c788db12ca371c4cc49658af6354a46dc2af0b1e15ec6a98ddf11050e161c2858f12ca267c46d8c271ab60bda4b2c3850b1e0abc41288230589236e46483850b1e26b44a5819d086e2de22fac2af070a23242c78d570bea06b446d894b033a0b845b948db91920abc6ab81ad0bea236c15785f50b2e163c78d8bf1127517d615783851192163c4d685950a760b9c074888d0bce1c743008be51e3610dc4cc42af8b1e25941c2858f0bea25cc157897711920b9c2bd8d6717f5236e1718d688beb163c2fa83850d8117d646480db055e25dc2c782dd19061c743008f3d0f421e8c43182f504762abc33b87a8855f163c64d83850b1e17d42c788c9070a0abc36082dd11b50abe21b83a5135a25b42ca853b05ba376c15785e692ef0e14175495b805e184246dc5971c1e320c157c2af0e3917d64b983f912c50e16464858f0aea0e142fa85f31c3e0ba421c845312ee036c46d896300161a943498c6e870b163c282838508a217c4618895b086e326a4adc505070a17c4618845108a610e42a0858f12b625dc2898d3911b50e162c7858d0a8213542948503119215ec6bf895b1956259428985db0e2632dc2338597095e2f544938c6d04461ba41c28490995710dc2168c9b92c6036c49d45fb85d230c428285fa98df256418d8da092f30234293835891bf150470f48c98b1e23244bc88de981715ec2ba84511956387a4bcc58f1162036c3e588be92ef251449d8cf31261236e06d8dbf12b10abe21b82ae9193163c46d858f089a16542638caf11a21c7c3518e2b11920e8c78149758e162f9c16f85e892cb251406d800a92b725bc06d8946924f144c76f8e310bb5179629c84410bc91f2e1748d5881271c8438f86c50d36024a3e4c51109660ed2360c94b01b625ca1dac54d0d821b9c1e0869b1c590c662cd8942849f3d54212409588a238ba049c5951e41002e1da89791216256c225859f098e259461c871f0d460e8c3e587c9124e3c1c07689d107b60f7457e86f30802101c1e08319049e0944576800b08c60d9c70c400b81da0b9461c87230c5a112c605815f0126025400543b59216256c224890b12b625d44b283b908a20ed407c8c9b124d25d6485895b074610dc68c86ff189a143c289851712ea25b41cb85410aba12a4264870912ed242e715890b12ca0e9463789791ef625d42218513189931be7158965088a131c2d0892697ff14b4637432386860c8a5e3c07d1d9501d603a812a976f11345ff4a059bc629f24ffca91027e2bfa4f7c59f1941263612486f0931334942f5490b886e38ac4b24173838e05cc0d249058d260e3a3f0c1b10fc1240e07b80f10b5a0352450c99f1c562632440c8811c56222a43cc3ab087631723f8c51f077d195e2eb86568fdb167c5db44958b3a12523f2c45109ee13ec70f858108591f6e17b856105423a8a3ecc43b131909ae12683a301da09aa308c08d0a4e34fc09980cb1e39138e2d78f0c86b30e5c1b9836f1c020d647258bda877f0e5c2b043a783c22d7467b428d872e3bb4784846284d7366c146421b9ed22b7206dc26b074e037c06d821b086e138c2cd824d120611446438d231c5e241445083a10c22241a1d3c3a704d7112413543a781be086c0ad84e31215037e2da821b0fb210e406f826b880a0e8c10d859b049a0efa06fc24d0436036c13582ad0b6a1f6467c8451086e17543ed82d71c5221e41d3839b03da00bc04685271a7e260c09980df096604ac7a8807c8fb3117c4f58e811c5e0e640318aaf0797091417b43bf81da0f2a135c15b04360efc67c826b049a0ab43f882d71c52220474a87a9155e0d1c33b82eb0cb237ea353c0ed15d50efe06d84370436056c2cd824d1e4e261c20286a7077e26a2353c437101a20447c68f3f13de267c1668f8a879736fc35086f113fe35744e8426b81da16d41d1821b0b3609346658f07087227443538dbe81b7036c1d183cb074a086c3ec826b12051f663ec80db04d70e841dc826a8fb3036c1d183a504d6086c1268bad059a21e43ec89830a823a9c64f88c7012e2a323ecc7db0fb2166c77381ed13010f2e06d856d052a0b2c77043b988a2348a15cc54117b5036e50283b90b36093437986f10c1619e438886ff0d2e176c2de83cb09ce036c149824d05e60b4c15c811d02610ee6126859b043609ac2008405140a0ee22efc1391ba10ee66b586f30de21c4437f85df17ca176c1658513077215045ed84a90b760a4c17b855b08c50ee64c487e70fca21f40f68906852f16bc7a0426b82b6086c14b83a31e4e09ac12682d71c523c14440429784d63d6c1dc821b0b3616d41268397179a2f1c5028b5f1d7e) (ReplayFast.packedGroup 6 0x1b7608581610cde0a622c6c2df0b1a1c0401a815b0b2a060428b8d990bd2024c047458d806a16542f481810a2e366404982cd098e056c047803502b6218415685e3051b163414645ff8bfe0bda32ac97519fd082611787f0818f19542f540358b1a08240638035107e20ec36e839b11351b762c680c70412239c29e883f1076060428b846503b61b744bf82c513560d5462d8ee28dbb1634063820911ce076c166858d018e082447382db17d21f844d540c78dba1dbc06387ed0b1a1fdc7158489126d1fde01a85390302145c232858d1c5e10e42f685a1100e21a445b87f71951201e2c68940818f1f840638437100d031e2c680c6900f351c0c047f783b63d1a3fac8b705b2230a36ec1810e3a180413084370e3a18040c08cff0e4219443628517006a11942c687e11016201c1cd851f072e222446b81db0a760b9c36e835306da0c147b9847a8fc3082401a87df8b1a15ec6a9828d9c560a32276c5eb0bd213b465947db887215ca36fc1e11dd508263b7858d030200d42ba8c99087233ac1698f7b0a2e11943ed82090dbe14841aa887519523ccc46146df8dbe21fc201886884131dbc2c68181006a15d42a08e1f04111f6e3b7858d030200d42ba85411c3e10dc104c8890a4208244b4476f806a1c062c789788c5732a421b8c2484130b340ee85410a3e0e5c5ed8561095208bc104867b1ade2502313cab3084914861748cea8807169c29043bf818603f4313426b9d520f7201ac26b089a00d20aec4d517a900d61df858d006a201c405826b0c5614b40ae85eb0e42194420384031111101e2bc8577070a256a201cf7f11ad05761df858d006a09ac063c2e711ad00d6135862b0af6163401a80c71c562332063c52d1b5a0b9c04b87210e3a1c8c3288c030c5a2fec08e812902be057407f84030d9637446338235018e058466e80ee880738ac4af40358af6060461c871d0c021444296859f0aca100c18d84070aea16342c783130e42194438f846507461bcc6a980350e023cf474f84a9094a065c46182e70db11c062c68875049a21a2203c58d105a20ac162800b059a072c44a44038b1a30e438e86010302098438f86a30e421b14288859f07460f741ec83c108ee12ac076894f0302144461c87210d8a1c7430082610e3e1a8c2cf83a307b20f0423d8403080e0f7401d86930ca2163c2c6857b0aea3d0c12f87010ee21dbc16280351186212c38ac2df16ad1c06015852d1cfa0b9c04b8f7f0fc20e4c1c6462b8e021c2c5f3862a8e0316341df89a7106220bc162897b1e7a072c44b462b84d616342448950887b167c21e43bf8302145c607826a8453076c118822884d709ac0c083bf0b1a15ec31583b90a2e3c544b4462b8f960efa2b9c3a5086e3132135c1810a2e3c5413583bf0b1a15ec315439f83ba0b34746426b83c2060428b84650da615d42c68181077e0b6c0f0839f0af60ee404b89410e020934403880b055a11942c7871508a626141d185a704d615cc149860510263dfc444471588be321c64f84d5134612ac5474701901614f421c85f3190e00bc4d18889046234021cfc1e105b6025c1df858d0af6023c126839f134e0d6c6918bfb1cb610e408e85e713250e7e1d28437073d1b4e7a38ee28cf312ac37a462b8772235a2f3c0ed0c55143e2d186d2877f16344aa858d077e25fc47382e11372143c4d5883f10760e1444d81db04621e82287c58d077e25944bf43bf8b1a0efc166889b055a20fc41d85790aee072c4ad43bf8b1a20fc41d88e705b607845f489ab077e072c44d43bf8b1a255412682d70b1a0604232857b03ba35bc5f486791356348c2278d49132d0b0623284371dd61c4c13042af9dd2152a0c0c1810b1a163c4a481810b1e163446e858d0b1e0604160899d086e0e94157897103c20e7e2218700858316340c0858f055e25c42bd8c0b136623747a18e56855f06042c7858d055e25944ce42af8302163c2c688dd0afa15d421b82af01d230c416088910a0a04745f28c8b0e161c746488c891dea3d9c4d942af85d226cc13cc5a117e1077e2d0839e839702343d48e95068e04d413c80e10cb208620c0c1810b2a072c3858be703be14ec7a741df83961c2c5f381810b2a163c15782d303be22fc78d839997e22342157c5951e5d077e16f818083970abc2c785750a1e00d428781df03021654157858f0aea38ac0e588bf12b221c47a283bf05ce1c8429f86511efe25ba0e5c58f01b63cf443140358f523a545578395073200d419f8311002e00bc03484a70396127a287c1df030216542c7850f17e2258c79e88828a1f077c0c0859517e2163c3fb802f0af215dc30841df830216542c7857d0a1e077c5f887f50fee0e1629383848a1f163c0c08595055e15ec5f8850f1aa61fd43fb88d10a76076c17385e70e4219447bf8d6d133608bc29f851f0fb5143e4b28882877f30e422381e30e3d060615783bf190e15d415783bf0a86163c2288715030210dc71a896283031c541df845108a610e42ba82af0a863b942c787df1302258c3fa81e30e222f942ed88830a1e06023efc715077e114c21c8575055e150c772858f074a20544ac87df189a143c0c08dc8902b15d45f681e309ca1c442ed4715877e11442298439055e150c2c78715055a0efc228845308720abc2a1858f0af215dc2ba84371302078c3888f3d1029))) (q (ReplayFast.packedGroup 6 0xee40b4895701b624ba0b4c53109660e9421b86550b1e31b438987110e160c2418382330d8a1aec347869b19223a640b4825118122482128c4b318da145c232859b01b635ac23487bd04a20d5a23cca7b15c604fc59f4237846e036c0f089350da6237c497423792ba150464c88df0a7a025c21c895707161b4c1c881db1d4e21b20b3c003006a15d40b38ceb046e22b406d82e9117508de7bd800282cf059c11b43f581b6257211bc0030af60fd41dc88d483ef036c45e416782ce000c01a857b0aea0ee446388af08a6036c2fd88bc82cf060428880350966195438986c508f21aec21b846504be14bc1aa8c6d0a961ba40fb81b9072608dc0b344b78a82328a24fc4ad0de911de2938f0e83c7078c212415d990e05721dec4430779102e6058002877b047c1aa86df0cf61ad46d4857108490eee2cc831b0a6a17fa1a9c12905850a3604b80ed1d390a1607687e084c31f2c00141e38d7218bc0af41cb847e158a059c0db059a21aa001c261051a078c01a81810af6000c32a80b30396036c1428e2b06a6354c4b043538ff61c22142c59b0caa2044406849f070a222c1da88d883970604001865503c6250c0c0800319fe078c3fb82cd03c61ed43dc81cb10d502ce0f180350af6201c4d4400384c20a3401a87110e161a6c6488709050a14bc0c08517051a1c4c36280350e221a6c3848e990d761c2c0f184650a9a152c1178391077610dc00186b703ee105444040038302145c38986bb051a152c1c886c508ee0c141dd836f1bc600d4388869b078216fc21b854d01663a640dc80030b361c240f1825f06a60dec1b6852711023db436e8a64877700d438986bb051a060428b854d0a9602cc3628e990372000c2cd856908ee0c2401587110d361c243858c910d1e078c232825f02d20eec029863d02ce1adc1aa83bd03c6250a1dec1e31c5624e20b3c1b903ee059c0bd43bb8fde38ac642880e82d3102c77785be8007060428b828d0e261b1423b830706123a6401a87110d361aec38581e308ca097c77885b90b76102c1dd84b71ad605a42fa865718da152c05980030b72102c38483bd06ae38ac3f740038a2e152c25b800304a23944338858c877b16e42058c9106ae3b8c40743578a9602cc01583bd00a617f431e835702f607dc35b46578a5e17d601a87110d360a34384870b19220984142c1e3132a38ac77189a884c31f7c130850b0a0a147c14681e3006a060414288110a2e17d423b86c50e0a1c244c3839717b60dcc3f8808b1cb2104c4ec45f584c2142c28f83050f2d163e28b86c30ca90fd611c81808707145c2b9428584c2142c28f828d0302145c32a83970e261b1414284768633165c1fa42618302145c0f1865708ca163c2be826119023c541cb851f12d625e41ac888b1bc63cf40ee82cd14fa1c4c5d4837b07061ba2130c11d0302145c0f1828d0cae0e5c28f846506321c1437f86c50c0217d474c84771a12098467f8305078e222c1b6836f03f20d4c6f1812d0dd22af41c18a468633060401a81e3051a195c1cb88130d7e3244771846308020c642dc48138a2e0e5c74c847702f20c141b7812d04f60a4c7ad85be8caf15e432b853f051a078c01a81811c561ff4182851708ee1b1438287091322165c7ad85b890170d6c1b6449f8caa25aa19fc50b06d90a36254833f100600d40c084b303c620d441b828d1132254c06d838512f90a360f18035030212cc47281db03c600d40c084b311ca0a344d4851705810cfe1468181006a12b40f189a5047310dc11c8c84851b00d40c084ad0966078c2bd833f136e354c146433f83c600d40c084b30aea12a419f849f0a7e15ec403433f806a060425981e30af60cfc403cd53100325f406d8952867f163c19f87fd86b6147c3cbc39706d90ed628b84b30a621e5c11883b48ff70d6c37e869f085a10e46c180ed0fef24b43dc87b505891f8604b8a588f2f12cc298823118d9195621b826083c711340f145ff895a389a2c6c299096f12dc0dd8e98850b0c141b6409381263d4a0f1c0350302078c28b8595095a32bc390871f0e3a1b1434d86011de209820f1c58d0af60a143fb8285030200d42ca87970bd2145c6cc87210d8a1c7c34d8ef10952024c2c681e31c5615ec401865512b9078e01a85950bd21c7c34d86a30302145c6cc8093098e1634232857503c50a1601a85950b1a131c3cb81810a2e36642f480930e42194438f869b050a17fc3628ef109521f8440189668fc300d42ca858d098e1e5c0c085171b3217a404987210ca21c7c34d82850bfe14ec3628ef109521a4c232858f0aea200c04787e11002076c5f7898306a6025c37c8197094239bc27b8313067e3b641c645ff806a002c3fe87fb1342377c2ff8885045e36e2142c0350b2a1e5c263858d0af60a14005865511a50a160c080350b2a17a428b8d990e421b1438f869b1de212a43518093098e163423285751016201c0f1c3d10746360c75c828503c5202e40188d4900f38ac46588038a7e2f6a400c3d1191a078a3cbc0350b2a1e5c38f8be08f2f00d42ca84c70b1a06042ba88030e3a1804130809305ce20043cb82e51c5622ba3cbc2e503c7023c29f8ee503c624bc49087970589200e01a859517c1200617288b28fef195400547e19002200c1c288868edf38ac4ae465582523cac6bd458d8b1a00d42ca86550301) (q (ReplayFast.packedGroup 6 0x143e29a850e902b10fc6af46c581fa1b122f3c5b10bcd204e0018d4a8d17000c345481180063832140c003050109fe001827e8b23000c2c8442f88aa10ba407c0031a5520360018ec2900f144474f43598a3e0d623fec0031d351fee2ca8ddc8d8b030c06e415981621b120a4c149168a2d840ac8a6e829305245dc8145152105260a4814714fd0ac63008c030496382c27382b08fef2bf4546813f16bd1fbe09c8a5487f715d42bd83fa8fc3011c02183ad0b5a0fea1a0c10d021616f2180cd2306020d041a1845a8fbf0f946ae4113822603c407b83f101a91f5667c8c208f9f059460e84ad03411f2e08c80e30006304c1a4841b1c92170c72982fd04ed1f2630a808284fb000c13e47c7805637023e1ccf900d2333c0ea85cc8f7f33e405f89e3199e17323dec51d099239b23dcccf9008633923dac437184a3ad224ec01d06ba12747be47ab89ee341a3cec5131e6d1e6e28982d51d0d1e5e229831e8f0f2d94513820116fd1dbe2ca85bc8ceb0b3433a470d84921c3239cc0030f55189601d86248e1b1194379415382a6052c56a470194da053c52546fb963e09a459a46df9606299c56646db863631421bac50709f20dd2369c6d3015602944dd8c9f0f0d1b4e0528de31389156e1a7855a8d8b0cb430746c38662183a26dc9f71d06136a352c4710d4919be021866e8d6f0cbc66f44db93ee136c23146a5807e00f44f0455b88d611b42ad4695865e399226dc34709b5156e2ad8cc48bf7282c2fd89fc8d0f002c18d895e8cdf03246384007800e020232bc2011b9912ae25684ab01bd19562a68c6b0445191e2d2853705aa3a92238c46d08e23912059c89b016621da31ecce3059e0b3448046118afe15e42e745ff8b6e31122fec02b0376337a15cc50709f20ae22fdc54913d117d61a884d88bcf114c2fb45bf869a334224accaf18e612522ddc6470c99163e2d48e1e8ad31344269806887b30f6422484430f7e38ac3e143d980820f640218568870f2a1c1c38bbe8b1b2f245e1837f152115a64ff8b60894b0c6c234c449178510be2d883ad085d0f6621c845908d21f0c228844f0faa14e43df859f00ae011c022805b0802106c1d187a90e7215a41ec800b0b56130425243d98a72167c18d83d90d461c7c60f87928ad3146c0238045002e016402d87c706221ff440587cf09ee32841bb85650e42128c74f84ab001511a621b846889c3150c2d78ee489432c745b1446988b211a40238013002201042508a6b026e297c095844f0f7e03b43c944a1827e2d3c1bf8b5488d3011c020804315de2bd41bf8a54886307240d2442f8086011c1ff41f1885e10c42268439106e20d40f84431885e11344be442f885e112478c895c885f0ba421784390e1910be2248f1712b9109614381a0881703246be4407808e390a1fac2e505ce22da0f8c12903e10eee6568ea104590afe12685e681bf254415f84890e3a31fc06f8ee3134d0afe15f897b1372254416b80df134e047c1dd899308a6311c4718c870a52078404b86cb136a2f7433d43bb81be269c2218355057e25ec4a8811f0756109435c8cbb0d96238a15fc9b901be269c17482bf1986254422989b51b1a264c29a8ead033a238a1dac1d304890e3e28d8f5c85e3025c52740df871e26e41da844f01be25ec418882f0589037e4c985390b3e037c178871c85b30b6460d43b598f60e3c4dc812912f60b7c715899305e21c743f6438f871e140c2288e1f1e32321c2c08993136a2f5c217895106360ff41cfc44901da2bc21c7c4511d2e34442188993190e26d4193831b11c62c5c2248d2e86c31144091435786aa21e434a838e85e3300c4a888e303c21b2c08e8951180620c441785a1049a315c12882cb112e246c0f689af08ca1bc475583a117f6269a15fc687136a17e42fb88e30a52164c2d88951132606740b386d50c0a19a417882bf12f50bc616a824d18c60bc414543098b3e13820b3c5a302cd0c1e00185d70a0e0d8477d42ff8a360e7a160c4651e750ae6043837484c319bc0b04251859a33b211bc2d90c35088e28985dc8303129c25082ff1c8d05a6573813f14f9059e29a8c5e81bf0b7c22685ec811332c47b740358a4a0222001c18102ce000c32a870b19223bda001c03502ce10141d18599000606042bd83bb0892037c351869b07b216e471683130952138c1dc82b91341037e0018c0b030200d40b38405077605a4130800b01be24f20b4c0030a8615d471a81810a2e1c4400185430bba00d40b38449074615e42bb861102d21bf434f8d8510c20b344914169806a06040b384050b3216e471684a902d22f6c49f420983c2047c764416982ce112401a80ed1b061a9465b80db000606042ba816912ce230470f8e8b0a86002a0b4c0030aea059c224803501da360c352865101b6150446f8ceb117a0b4c380886f03b608246b6416782ce060428b822303c20b0420580350446036c0c0816702d2000c7bd857508a617ec6438251046e1e6c3ce83b5080e2182111c181006a059c0b480031ef615d422985fb190e09442f985290af6242c11183070772248a183c5971cfe1bec36d87c884a3023c06d876f01b6002c4b384371cfd08de2cb859b127905a6001857502d214840b481810a2e059c001803508ca15d42a3823682d300d4130816907ea24d20b4c0350302059c001825f0af6) (ReplayFast.packedGroup 6 0x36ac24883d30b7112ae14a859b0b79125613e8255034911ee06189bc85630b2c158441d89d613a420e446988d6162c2c4446185ba370a1e7c1cd04f90ebe4c6871c873f043c6bc434b84623aea180c08d1daa2fca144c027005a28d451485b7146509be1748cf084db1454468421d8b52237a105c44b01da1bbc23d41d9817609120e5c26f03960a241e7872d03b2082c410858b043a33a43f5421d8a261ecc13685a508ce0e8c10e426d84921dcc3c582e1033a0fcc3a688d10b761b6210ec02d0052182c32d869704da345c1e6420b8e5a00b426d80290baa16a4105858b0b96173420b8411054a356c1928469043a1d5c3ca82e1033a12541748aaa843b00a418d8aba841708743b087dd0746168c18d84490602361c2e8877d05261e7c124866283b30f3c39684a903b2208410e820b0fb908763b08d810bce1df43cf82e90f361f12105c5a306361bd4287844906021b343f98d870cba11443be8d8f04160ba43e241d9899e0d2c3d984a90e5a14ac2a3802d0ee615140d5809705c2067468286f70daa08bc11886050e9a08b429281d903c21f4c6348dfd043a12046f18a7284db00ac0148293054a09b43c5434b899a162c289872d0a5600b426d83af064a0e7c22885a90b1612a42658d870b9e0a4c25584610dea143c36687990cba0d2a230c79505c21182265c451087212a420085c909960ba417944cb88ce12ac265831b07461c0a265c7bb077a1f5a255c7570a1e1d6a1cfc5a90baa162c6c785f305d2141422e85c91aba12ac3ab875306360e7a255c4ab05ee117c6a68e60895700b426d802b005211a424a831b1552120455c44958f2a1de43cd87ba88d303346a744618f2a1de41248cb8875f16a42ea83ae879f1cb401684db079e17542d48461095211a42c584cd09921da404b8495075f104422983af1a16240a24ac72d004e0c943f1831b0892143c3ff84511476378c5414469902e3dec46f87dd0a1e1fca230c5a90e5a118440b8f7b11be14843ee87f30f8a1e7c2d1855e88c316a4396858b0b96173420b84111aba356c19284610a3a33ba230c769011e2b6c3f143cf90421ccc419858b0992198426588350832236a1a5c02b00520a4c15284ab0ef50a2613781cb0e5a0a24226834b0f3e122438f859d060214cc2ce802b0052197c36784910952174414982a509561df21a5c79f0b3a119c189831b0fba10446c0834b0efa1fcc124844107530e945c18ca8860300b4014840108221f741d18c510d320f32144c72d04de0c0418d844718720a242ce87270e3e1a8c1d18c510dc210041e742898e5a09bc180831b0b3a30e438f8447092a1a8c1d18c6505120f72171c2e310490c06180859d17e21f5c1d487791e8a1ca438f865f04160b143dd43a98b3a2fc43eb87290bc60a9416283a88603167420883010fc22fc43954301882216b46c08d0f0b16173c14985cb09520c0426682a9054e14cc0348469190632bc16984391c721182234c5130e421aec6a0854a860300ac01487a70f060924136865b17ce1222137c72d06021fa4234826f107111a62338f7b0bce1db406f82e90a261f441de846884df16743f4826f0d2e2f9c71585e5100909be3f4826f08d338ac402430183962074398872d0b460c6c180883917e230e4402871f0e3a197c30082c50fa2082c79e878503da1d2a180c6790d2e324477b880508a20c042344679874600b4014826f079a2014200864b88a211721a5c5ad069511ee2258c1e8397072c396802d0052145c23d86bf0d8e2f9c34e826f0c96100420883cd07420e8c3eb8d2308a210e433c464b8a2e11ec363869d04de1afc35e864a8cf31d5c3f5859d1b61192e39689d90c960f3c36487690eb638ac33c87568d9317442548d050f4e1e6471586790f29192e39687250e5e386c39344ab849209b21e7c2a9054e19dc231426f886e0f3a103c2a505ed072e396851708f61b2432586bf0d7a2f9c103874b0eda1ebc68284a909560e5c0e5420b805600a4165826e840f1cc4013802b0e8e082c10382cd045e1f44162880505ea1db43d782e90b4a3dd441c474783b61db21e7c3a5079d1cb641387470a361cb43b282cd001623742ed84370ff1237641387470eca0b34005872d0e16324477187f9858a1fe23b2c8270e8e146c013802b1bae1c4c324820b03b61d92413c827047e313c3f84827904e144c46e8f150ff123763b280970f52009c0168c9f15020d9c50a48db8552174223dc02b005a11ea468c02700563de241ec83d04d218ec464c6210d89228613286228cdf33e433745bf99f216fa2b4ccf90ad10d8667c8360860f33e4183440799f2101a1c2ccf907090e6e67c839a912f33e4794450999f21422091ccf902450dae67c836a8cef33e433b439d99f20e72442ccf918e907b667c81ec84af33e412b488199f2333a436ccf91ce10b1667c82c4907f33e44f142c799f20b1a1d8ccf90761196667c8658907733e4686483799f2274a41accf9199920c667c8c78905f33e4617402599f20092034ccf900d120960ce88248c33186414f41fd946207f45b547f58fea0b8c16e892a90573a1470e86fc904b059c63987ec87670ecc1d68326818f031c111482399f20d3465e481b9a2605540a28ad6857f0b5c15f45198a323db20acc03f02b120661708d9c8d2b00fc34a435788760d5a0c0c5030301))))) (q (q (q (ReplayFast.packedGroup 6 0xd7609a801d1bc60df41b3815706ba0e1e0a3814314b10df600e845e86bb055c2148bd3078e2afa0ffc1ff070e16320abcad716c2055c53743438bee17e42c18db682a704140858ab481af0df40a98063958e050c58d401d8eda018c09680630232007420d8e7501ad00763b680630196046400e80e283270d341b7401d8b52114422c841706de00741ae83df0d1604aa0b4c1691685018e09a8de30a8e018c1a1813500c2017472481928687018c2a38d3f00c20174122876d08b237c43bc4193811a0f2a06bc34906dd030634c8b6280c71db46f885d50b52114422c8417083204d40398de30ef61c0c0958e41003e030406c80d700c611a475e85fb068620441ae808b1a7e17140068193035e2a9c2b886ef0d92337a2b8caa70686018c5a58aa50df615c406e86210726183a2fdc0130b92171c2fd477b826a378c3b68df105d21caa3bcc74b0d321b1c2a486d48ee72c5c395474d814a02ac50a4429950204fc57643b788520eda1ddc2e1077517ee6f9874d0bf51b5636a8b588edb04c476980f50d991da659f8ad7050e2cb23b2c0f502a91d862a48bba8eaf03fc0858ae28ea72c04570854915ed03362e680cd04ed1d3605d87c2829b1d345848ad7029a2d123a6c74d162a0504563474d82763512370c13914fd1b3637086cd14c204fc56346cd827204dc52c42c78d9a0b1c3f78b048e9730b4599435d9d061d1a00ec36f003a0d7469a474789f2141c1b641a584fe069413d474584ae09fa35ec5990b36165c499406380761af2030c06700c50176030805d0835018e031841a8d9b0b1c56242fd86920bf4729465b968e1c1a286c11b0555085e0858c428423084410b850c86871b3432d432586860c92007c5111c2238b2006c00f001911d65b48ba708ea2e7a399c2cb10e91af601f86bc8cb7196c54a8101153d1cbe22a812a8e070074766457195462d241e38b5482ab15c40aa44fd8e0607ca19fc4fd067d0976237825c8df704b437d4039807600e236fc0b10676337a1c0c02d01621cca0aac6df0702296c0aa8ac08df71bec39746cd820a1b32399c33319bd00960928024807300f401c8a4c8e6301140e380688df71bec132826716411cbe5508a9f04c62a6a396cb0f166604dc570472b903629fc5a2813f15d502b605680a3150d19a60e186688e53006c381c01f02551b2605886c88cb7041c08280fd1595182e32d860a801b00340954701947a36f4543428b80820a2a37bc14b148915c61c08571028a050452442d785ae22e214dc28705351bbe3778bcb06622efa377c33b065a2f12370cb0914de052c56b46d5950e04fc57b46cd821603fc54b40b5808202d403446c9814a2a1a33cc6791549195628986548d8f29e4599813f15c11b0e1438d788d7f06e438346bd8072294a34ec0c301dd1a66580813f15251a5e19e8bc08cf32a6409f8a468ceb00fc3614669867a207a333c43f1089198e1f780f88cbb20440784273800609cc2c4465b836e070c592460b965606d459e45fd82da033a215c50d08562f1a2f9c10b0bf9179608a84068b7f070c77945bb8746082e2cf820a8b3b119c257882a8ae32b0c581813f14b90e061c081510276053452543818dbe04e409b8a5082a70df40a98137027a295a1bec37d02a61c021beca5b1582055c58341ff8b1a0e041be8a8483fb1e1c0ff81fc87770674224831b07750c0e0ce892680e30104038883106060092299c3ab17b221e2292c0bb0769107e1d5843f083d14860ee86748a3b07741668c108777025c29e8cad0776199c279890489d301042df44d580521dfa0d3c16d034e01142408c2310621d0a266c08f052a037a0a9c13902a5132e0318f64858f03945828137027e297a04cc24b01310a2e05b806884c3098414f426b80c2019c12241df85c20b6c173892c82eb231417288aa82cf1684145409f803a008c0f9409984922172010c021013e220a010c021099621c2010c2ad01320084175409990c60084449816702ea21c404c81de834b09540c74175813e220c431802111261d14172817517720b1c227887b01da2bac1fe8bfa82eb0084226889282cf218c01088931122056c438809f11063234266409f90c6008413c889281330b2c42b805f854a0bca010c8490042223404f888310c606741708097013221c41748b7300be29fa04fc863033a169429b81750872115443d80ed02ce0c6c13586d50ae219a440c402190c605d466182e910e2078412684d5062613a44418455034a21ec0cb809701da3b5c1a2831f003a008404f80f914b113a6431824d03c20b840ba8439181a19ec3498da089ab218c438824d03c2150c2d78cc7094e006c00f8197034a220c095811f00be025c53041a590c60b840ba845510f614f42744099833a14dc17081e1049a0264606405f813e027400d805f0349086e246819d1ab629dc58b809f013a2c3400c805d01e2086a0bac863190e22344248537033a05d444885a91b1e17cc16982e90a0621c404b81e1049a08b41dd864d10f6300c3658c0d023a3cb444141759092321c446819d0a6e05d471b8e21191e21c443d82d303c2093427441758b6a2124643888d033a223c26a84af1eae2df465b8d5b035a308c38281751d0a09f442b44e9812e0eea267c453188d0d7e0df8cde860f0d7c18344cd9dba21ea265c74505890f4e2cc86cf0d36) (ReplayFast.packedGroup 6 0x138406287b10f4a0104021805b059a1cdc66c87ad18c212bc06040c589c208bc06282910296036c3b8429181b620b20a5c1e1049a16940ce85370982193c326866518060a44633804500823e040a58a62818b138416582cd018a1d9c3a887350b4a361c66c876b003a10bc2af875e818b0b3416585a90b6a093402081e10bea1694323819d0a6e1304327864d0cca1b3c60182910926319c08084a903860a7c2e6866d0006187464980c5026e1bda2fac5a909c201643c087490006361c66c85cd105217d400e8473085e1e844864799808601040b445cb880216e2102c51b1bae355410244c185e60bdc1698c4a88db035407c441d883a11b20d1c58b0b5a13040d183e10b9511f62ca879908f91ee61728c4909111ed609981311bc6102c163450f895e143a24acc4109291e8e443801d11151dce16680b28793148c1e447479a420bda3a1c5631c920bda337c66f00c511062208eb289d70e8c40a820b0d4213ac69642d792ce260c4d0843b11a9077e0ef82d686430c6c19047198d16239a0fbc8af03ee235a012c121004917862cd8dba89e7047c12582cb0bc21ed438584f31b491bce22289888da714b44c444e98b4e13a2352c6f305ed1a7614987fa8d17231406d88b886870ba41a1466f9a3e055a0a2c2ed17e902f605e81448c2302f43d14109817a0422139c0bd04e5084605e8210819b02f4066442b817a10aa0d3c0bd034d044e05e811286cb02f41b2458d817a1d0a2c4c0bd178d01f605e807c80f302f403c4585817a1a2a2bfc0bd1be509de05e82768aab02f42aa40d5817a03522bcc0bd1bf1156e05e8c3e8a6702f45a84521817a1622283c5131e9113e6372855089e307845ef44e988ce366c40c44db812e078415f447187fa1dca0c3c18701bd11be0ce85c088db3c9460f446b833a1a7221dc24d07750ffe1fe872a830f26a449f815b12cd05ae0b5818686eb178c2c6437198aa1b3209dc2d30275034e06987fc814701fc051434d849a13c214dc10105350bf62bd82fc851b0f441464321887614ca15cc51b0a410a6e0da829a817b18441a68a070a0e13e4236846f064211642bf80bd09b60c142c283c71392046473a83ff057219ba1a6c4db140e0f0450042178376085a05ec0bd0afe15e41a685cd0ab618421a6c4f908d602f40e9811b09b60c1428383710e8e0d3427483378f720bb4395432388b2055a05ec2f7054a11ac26d83050e8e0d341ba80bd0646324c3ea432388d61724238871908da11bc20883230d4a0cdc4ed89c909b600b4369810519bd184626d83050e8d126e1f780f688d71844231857f0af2172c24d846b08da0e5c6994103867a040a3d1c5530f450546080810b15ad043e085810e828b175c619413b82a2051409d8a60821f04040878ad080cf019403382aa864330dc1904491892225aa33ac1b70ce91f163a680a3143d1f0e444823111ad0e1e1c388c485131e9c48841cb8512072a3dfc85110b2036c4274545892e15123ddc8c101b622d236dc5a30db51ebe00580db11e11e9e47d80db11d911864b5846112851106220844713050e4e2cf8392855f14bc25782ae8f3f146c61e4745872e147c1b946f39cc217421c9c5a1072512464d580db1285003e259800e8727165449b43178b2a3c8a0f2c4670a2612bc2cb82230caa1c4c3888cb70d761a6c76f84910a9638142dc81b3062e0e4c1bc810f00a61ba432181e103ca036c0cf446199ee23621e9c3d30e2109662d3824d0de507be16e846117f905de0f7825902ed13ee27d85030ab91526001827f0b06173227ec549178910c62bd85810b990ede21881e681471d340518a6e81b303641db407b80f613f20f9c8130e061d12084c011002a02340f98df881bb042406e4151961229bc0a88b448f3702ac0b086310c26369a3ccc4b3101d1e56109835c8f0f070c6ff478581560294509478381560294508477f9002037a3b0c5ab03011bee3b086fa8efb28ac50c828714450b5e16b81748cd3043c33445178a36145a183c27d1c2e161c18384328d4f3c1c353477b8c023cf20b7c16f039a36522b4c4d10ad1158627d85030ac11d8616f8760891f2bcc580848f15b91de652c822515b9064e1a48192866f136c19b832b13f11db600680d688c3301423045178a2e00823b0c2e7118115a62648e630ad11bee4be82db11c914462888e248ddf16c42fb4571956215c457d813f15150e1e118887682af055c1c389fe818f14b4063449d810e127228ace830f9506b66ad81ac869714541a5469d8b463aba34cc0fd0d3917ee1a687be8bf306dc3e7450b8a1622122e2ca8d16be04e458c45c1965a2b7409f8a768b1b0b9c16f81748ae3050c0a38a54820f2cbc0838a9c89ff2ef43b08b8088d30d442e0841a85ab1fd4234897f05aa2552234c7f511cd10a621484690882258c0ad893a88d31f644cf4429931610ec4ce41ad988206b412a827c86fb0aec175435d839a06520d2c5110a2a00820cac1a50329018e0318b0915ae053c5b041cf839e1432031c063026e04f457f401d803a0d741be811913d50df600e835d01ea10a4234812d06f911a6214801d1a3a14146c785a906ba0464643854705da04cc06580e30006105c22f85cd198a39843d5848118ed10a600e8d1d0baa0d7427f811905ee081c67080e2879704b4366435d9aba0d721becc5501ad)) (q (ReplayFast.packedGroup 6 0x1ef4109818d054a10c42e6822707b201fc166821e80ff0e5c23182d7082212dc28f855d0cc213ec3a2805906da005c75e87bd042600540c6845f054a10c41138549025a10cc2c585cd0b26017c1698179087201fc294822f043e146c101864517ce30542f6862b08c10b5e330839708c6106420b8834844f354c22b421f8b5616a42d6873b0e9e1cdc3a482e30e69084616b82f683ef14dc0ce822681ef29dc1438a58813f03140fb809f0b52163c228850308ba117c21684190af617ea04fc09f01ee093411782d3043e08440f08b5d1b51084610f81f70b52027c07b80c505da0ba4178838d0b9e174424d84630b1608fc1a78cc50422331c046872902650e3600e8419082e20d420188ca843f0b4c17680c5013e03dc0fb824d043e0bc446385a707460e3400e8419082e20d446a438d845e361c2e8849b08c6228c254823f07220b2c46a8ec7183214bc260421f85a6031404f80f703ee178c11782f1043e106420b88350cb21e8c16683a6843f07dc17685d103aa16a42e7858b0baa126c22e8463047e17c41a784d90422129c6208173043d0bc6208828588a61172104c0ed0bc107de0fb81810411093e00e864a841307dc104840b1e320eda104c20918aa055a104c20903ee03dc04f845518aa093c0b482cb120e0a14452424f887208fc366811d02d20b2c166839509b6214a104c1f718aa08242f881571c56034a104c1f718aa3c4c069845102ad07de07b809f05da0ba41698209049e0b341c682f10596144c62a81f703c208bc144842b01b6202440280971ada1814376853114f629bc53b8da30aa2042c0cc86de871b03dc04f823f01b62222127c2e918aa2d0c53e81690272102c58980d11e710826104823f013e047c07b824d045e0b4c7bd8c55081e0b341c6811f0cce21141aa85a70756093a207cb1307fa05a21cac2cb059a2102104c09f01ee0ba4169811f049a08bc104838d83c22d7463342f181b6037a104c2090483144c78a42098f76037a07bc38d013e08bc1698209047e3dec62a82f1087203dc45788ad1086047c1d5835503ba0b3466440f781ee090443040f783c2047c1ca82cd01ee217a1cac1e117d108260478395071a027c06285d5045e0b4c62a846b003a104c2d88453081e321c43682090006055c06ac0d518a50826289820902ae334c25084af11663a1c478446b872a0e3404f82ed05d20b4c22e85f10bde114c231846b045e10e424180bf18aa1754236846f04d6132c73087311e623b5c16688651ce6124a241c8b7128224dc0f0811f01ed11be23683710a4e1622235c4630722117421c808f0a260e541c6809f05d208bc16980030a5e154437282b10ae60a22104c8b70412250207bc3ab01ed087e293821e872b031417685d50b5211ac047829108ba173c2e88463093617c42c581d5072a149c26c821106ee31040b9821f8af2087a1c6c4511c560bc622e801d08be0e5c0474241859a3be207bcd6d06aa1ac4326409f818a0bb417482d301ee22ac04f89290a620904495829108ba118c04b843908a20e441c58922848324a445587910f1e08bc0c08923086e14c46368b5f172e1ed425d84b90216337c3a3809115190606228845d1e3200720a5c01d08b9027e121823f0482060449588ab10ba076c7bd89210a8208bc29e8097089235b4327865302961b3c65f82cf11d210ac04f800b06361bd424f838d095224941c88f5e829722ac04b8c5514f903de17682e9029611bc24a84830996315424d8411052203dc4ae88c110e623f407682cf05e1126e3528462890711bc0a585a9018a0bb411e823b106e11742e785d1107617c42c5883f069e126c24144c18dca153a24dc211198e129c0f48c4118ed12560a585a9018a0bb40018d870b9a075424a823d106d12560a582ed0b52000c2e68d8708de0ba411782d31cc2360400e88c110e6076c3d0845f08a2259a237c14b018a0bb4235c23f05af090c1208181906e1a9441d414b85d20b5c235800b0b5e321c62a8451092a052a04fc5af0a82175476b84a70302130c18f809f0c2111ae16b824305d23dec23588bb01da11bc3378d5d08b911be17488bb091a114424a837106361c0c1938af288d731542468c27033a2fe216bc2ed05d208bc2378c2700160b5c2d2846b033a230c46084af0a2614ac2a686e708ba1a6c2e5446b965a2dec09e8147161a1d1c53b42d785d211bc0058c2705da11ac229845108c6007416b446b9cbe327c23584958816114c1db446b8016114c22c8e730926125216bc8c112ba11ac16b44958016230c343819d012e29d2249c479018216dc5e8446f85d20bb46438c5508de138c76b81e7188205cc63b801f0cc6006c011826b09260c7a237c2e905da150c6438c5508de09ac26584c1092a079c0b9801f01e21b3405e8728892b16bc2a18c87094e126c24a86cc8983148c73b449588a21c0c3cb446f8a4e11ba249c72f0d9911be2378493068a39dc046836f06e6120476a449388de16bc2a184a718820c02237c34f1cf20844663818303d23162108c543190e17542298bf713ce08442c684768857071c24a43b787fa04c20a5c6cd047e150c64385d50e5201ec1db8ed7097e155c2c8842a818b0ba40218041008a1384062800b0eaa11bc3c940c585da0ba41698799018a052c16582cd0eee1cdc6c38cd90f5a0a46208801c8297) (q (ReplayFast.packedGroup 6 0x33a46c084a901c634fc09a8245031a0d9c1b482f509160b4c1bb852900b2015412280450082010c01c85c102d2012c2f582250e421dac39a88070ec5005e1018397001a011402080430072170440d872b002e0bb402582250ed61b4c3af40178082010c101872b057a1fdc1cb8055008e011401b801700b2016c17b8479048a043c0fa808d1a7e38f4649818b0622137c0ff825b14810316226800d84ce0aac062821d04de016402b805b00aa003406bc041043d031615580590b52175402a8013018a035c71d82e90a0a0bd41798bf5048a161c13b8d3e81af0a74270805700aa016402d800d08a2117414883d910521f9c3d6843b0ed5031602180411d9e035c0aa80c502110aae101839709c2015402c805b09ba0b5c122809f00ae005c02c805b011a04d417982ab07e609d4188847685af080c02b82d708ba0b8c2178e7485c7015402c8d9100ae0104021805b0ed90b5e22881098baa080c02b805500b2016c17a85f105d20034084813281930404064429d808e010c2298e6884d308c40254267808200e404b8774840701040238d290072010c36a813f06fe2bca0efc041012e00e20e8c2cb02d9072e0998bb5026906c600182570a4106be29d830883231d940984183859a213a0b6c183122205b447f819108a2321c45388f5122e078416d8537049a067404b83bb045a24243268cc1196906460c189111c56247c0b688ff05be24243f687210ca2229c0f0818f9ada08bc39f4183914e110c0b688ff03c223d40b688ff023e0d3433e86031de905b63c482c51222060c48f84451a4a05b20c1c78903060b144884183914e10dc17480970bce24246618917063614d41ab891108a23ddc1a1416d97c623d20acc10b015e0d7a082cb3f162204f45cc40fb86ea077a06ecb450dc22c5206ac3a50b42092420e40ad81aa0fa46ae408981121772051c46308be156c724403994fa29bc0238a850086296400a805901fe00e40518a71031a28840fa8473015a28543a680dd15020be41858047150a2a0419581f50086296407f81a90e0d03760238a85008a29dc0d48481152606dc1988706815b00e40518a7100b20054046818c8147010c52c80ff008e2a140228a77005606c40518a8101ba03ec52380ad0c420d9c0ac8a8681f7010c52c812d035d03760228a770072010c52c8a15040220f46498a468147011453b81b10086296407f8047150a06a419580a3142a1d3410087068147028c07d8a468073041452380390e9a1b241b38a8101470f1c546403984be010c52c8105148e1b14310868d0c2e187401480ff008e2a140228a77002e06a433a8a9302da29c40c186091bd22a0417c8d9f008a29dc0d9804b014629ec0238a85002a01640c78dcb03ea285401c80dd1cf217245444183808e2a1400b832b030505b612f804314b2041452386c50c4218ec01480ff008e2a140228a77035206c432b81590c1e2854543832b06ce2a02082c25f014629ec0228a7704ea29c408280fb142a08046f68656820b1d3407dc12d043d028e022804314b203dc0b68191014603ec52340a380862964051812d035e29ba051ca15004e05b40238a85002e028c0e5833106562a4c5408de91c9629c4239810483970644022804301ee29dc0da8a59020206a46bc41918396064452341cb84be324a0d7c13714c105b60218a59008e2a141ea83d715122a4422c816c8323099453e416d808629640238a8507aa2a241e8804501ee29dc0da810100ae016c0b68671083616d414e41839bd22a020b6c047150a2a1c022804301ee1c9c52c8a77036a04040ac8a6e820b011453b81b10086296408080f7020a291c649825f183a18dc3368298820b099c07dc3bf0d3103760d780dd036629ec025834f017e0cda06ec32f14de04140518027035206d430786090c42184c1e28a8101f629c41338de701b903ee0e884811bd2008c6fa8706819306d41438624815b09a4362404b80962cca042c4971c05012e02586c7162e1cb2032c3e113cd01460688d150e8d012e0258d1505ed012e0648aad00962e141e18b8680971f7c08a8b89027a13d45874039815a277c3804025804a006c0f58e0903ee149c0c885330d5e329c63b816d0306058c01181cd011a07d469f803101c6045c66d8d4f00ca03ec1b7839703963b6c26c85b50ec212341e880390f36012c59d8b3707822ce2025c04b00a229a45688b2901060a1c0da86410c2901462068051009a0cd40428b27159e1854143864080971ab435486430c2602141fb804b14c6109452540398b6a03ec50f8039144a28bc0da8203027e2852101ca19142e283401680a50d55072e03281cb063e35dc67e41cb81f600e40fa84a3039607fc50f820302c218cc16b825b1486399c51642d78efa28fc51c8d431445096e1e08a3684071e1405287830782283a0ffc0a3010a184c31881610c16196a0c8c1eb18ee00940c18023011a149c2818efc804b02340f58025032107de12d81211a6100962858c69011a1eac099830d004902d62d281f680ff2764101807f072e147c20c80b51016022c2b440b5840601fc26980b5011620da05ac227040601fc26984d1083202d4208839708ae011c0ff42278b521504675809f0fe1087e02186cc840701fc264835880ff19841cb84fb0e8a147c1b684b708be118c20882d700b2005c00a8ebd0b16) (ReplayFast.packedGroup 6 0x11444588c870a260ba404f892500963cdc11888ef004206b474980c483cb104422e40c7818e1114225893b1c5624c2063c1e512763c1406380470042047438a892483cb01fc4a48595098d06fe28981bf181e24ea0dfc52d037e011c0108203124906fe0238e2b1e0e178c3d48c9f05d61caa063c047124a362c226853912620b7c3f6871d1806325416f851700420b341648e5d018e23bc4a481e5128d02d60ed80b48367074c1e7413b8966144206ec13b01b9069e0e081b316f9060e4d48239136105a658b857082b3244c4a182951355050e0f884408283102c09a4117822e33d209ecd210fed00de08c8ebf006d03f62d083af183d03de165805081c7030c450400d8bae0032066c0f714f502c605882cf05962172058c18311d1028e45482cf109901d656c82011435019617382e112a9014e0468219060211dc1a3803880a301445d58053034d01465a1814100a22b9c0298ab701fa00a401d8169026e2c4c690804b0146337c5a1805115ce04dc58980751752050c5d7832d06662e940328ba0814706cc0dc8b7118822daa03ace6b00a205a2029c05115ce2d0c0df8053175601445738b4301fe00ec065812d1462009c05581691cd634845d4804b067205645c58c1316d607f435f40539686014457381bf01462e841a4813d08b22ea45a181410232014457380ff007627c409680cb07be28c40e5802704be01d428a841b1716038c2da80b108d2087c70b8bb118520cec5b880530ce60a6a058c3490232106c001805115ce27c406682731bca2dac5d2832d016101d609e80cb00a20f8c227858500ea05a2051cb4300a22b9c10b813d08b22ea4199802d168605040288ae701fe00ec4f88a310266072c065800302d234840258159171609c40518c13176207f40e08706842f04b40dfc137162504f60288ae71686050c5d74051968606fc5d78f1f027a014458941bf837e0ff40df80f516862c4c09c8f3514f9038e5c581bb01c506fe1f28bab0816069e55b83c31759038e0718b6a828302ac0528a051461038e5c589f1036a06fc0e18b7116fe2ec472781a6816300ac1a48b43016227c401d81410232106c2da81371626032c28a80e31716097c10b4141956e0d245a180ff007605e405889f104b6046c724841b17620bf42e185c70f8e394c2908621028204dc3628b9d1626097c15d825c84b72adc0bc8b8b19f637dc46440b1816202ac5d483671461095e01f832f02b1087e2d585b30835010e0ea8042841b286c50a813f143d077e16d83550886047c1de856d0ace15bc313418d886e13ca0bac131006205d206ac44501a900361d68435001905d676982c680c33ce42bf813080bb12b4257896e801f01744608175043e22ec20283a3041a000c2cc8061086e22f40ef800f117e01640c6825701c20a8c265813104fe07cc1be82ee831b000c1508189031a38fc13e812700ad095e034880b1e020c3c0458016801f37640078e13048e05e4182828104fa202c0708211854201a20efc20d000601744608061086e22f40ba821f117610142cc8523117e38b437e8be717fe1f9446240618a2605d410f88bb080a16647b58d1b0e2212cc347869b079222fa02ec20d043e05d42da89d9072e147c108805d00c23afc3a18f7d117a005c02a809b086e03840ef85c4842305d410f88bb1c5e11444628c8d11550836106821108a2082e4628539043e22ec0ba83a3080a082c4554211843e22f445d83ab087205d421b8c5d0d661a8c6b088aa841b083410f84491175083644f821f117605d42da8211117a31ec2028bcf00ba083433742119c5e087c45d83ab02ea230410888c5190e22ac2ce800a843f087c0ba859517e238ac45e421f918a114c2d8821f1182321c00582571ed610dc78c88bc84af05d42cb821f118212bc29785130e261c4465b86bb0d360abc18c8573075a22f210fce2b117a3dec462821187f205d6461817500fe23020bac211118a144c2268573117a38ac45d88ab05d605d43534211844e2304148852f042222f41aa85a9086e110c64286b50d260bc423188bb07220e24189831b0016150c4a687290f69087621b85da8423114478c88bb089216a470f8c870a06002c18d842d07662f0a0f4c1e917190816768813284070b7c15c41ff859a077410241f385ee027c17941e5854a0792087c10f0049004622985b1002107b62298c86836316541c7400d801a06c20f2c00d04210096006802483bf00340f9418d801a0c1a0c5c00d1d6105560068822824700341b0410f801a0e12086c00d07350426006889681af003428440c5801a048a053c00d06d501a60068676806b003401a402f801a00ba02dc00d0739016600681ec80af003412b4055801a2202023c00d05890116006883e8087003463e4041801a0ec201cc00d0cb100de0068834802f00340344015801a1f52009c52f03c9004617485f6801b080c1cb800d03be1daa006c00d0022167c062820307220104021852d0a26328439086bb0aa2152c0e08039014e004c39283230022011c01b80431a76005466f83150d2d005607f810d15f1004e0208039002203141018047008a010c3bc822516f62dd422c83d516ed004600881df0eb1004602180110082055a008c0d70872080c009801108b2113c095804700860fec101800d00ae01540228013002a016402d8397002e)))) (q (q (ReplayFast.packedGroup 6 0x3c662a80f0827b0d8c0e381730aaa0762078c7c502f61b2405289c7013e0bac07886cd06ce04f40968a81078e19e2078c363081604c415e84f50aaa132a000c6370c26098c1008001010100660bd801918aa29c40f580f119a62762078c21f14e10066265822514e202dc690809b1616006409b80f115b1089609f8ad909ea087e09c8b0a84331ccc0b6417b82f604120f5c13f15b105ee0f58c7682a70144591826305a21a0c31c81531b9a058c0f38b2c82e3098c16886830d0a18e430b8dcd010228920a9c263037605ea082c09f05d501be176806f145e2cfc0a981051bc629ec09c8b111be20bb45ca8153172e102c1e18ab4820b2cfc5cc8105028e0862037c2ed00de054e5718b3f08f204dc6908b1080df0bb40288b3f0156054c0b086310c2601bc1008b67039a07d431a8027013e102c0ca82eb1026310473d817116de006c00f8ca714f6087c0a38b98843f03e44f6866307d60fc45c885210cea11fc5cd415382a6102c3ab406f80de0204588806d0433348453d4217839a087a0cec19d011d084659f8b5b0cd22d8a105c11f194a25720efc44d03bd08160678e0905d5077e224899482430484748405980b2149c046849d040907261a086de836706d436e419188ca09ba0c5c2b10e3a0b2c2768cb1180d03de11786af00190396112828e801b003412087c2801b0194425804710ea135c298851301263a3400680b305d61bac08e8e2b0321003643a824d0f3a05b400680e9074613a444a8451190d019607b80650462239c45b852d0a3a082c07280f700ca08c44738279116d0606176804a82930b3c0b6406581ee01940fa81810096044e08982f2820306d408041138a8e0ed405b8d3713ea052439580030225060607b82eb00a2012c17681f5008e151c265818104d603dc03282cf02da094c215827d0366087c145820d08f217040ab81b50872062c4aa86d31281062e3b480cd0eae18640414181881613d4098406587ea019447340f781ba027c174804b046207f400740e98302257c0fe818112be03a407b816c830300444cb844d119a14ec173804713122612086c04b01e7027c06e40e990fe03cc0c0823b01d204340c540e9830208ec23180e9031720440c540e981be00744cb823d05da0154074893707260d244af82d50c36093421389f31766305c38f418185ee1054086c2a3042103ce086887e81bb179c06e80f3162e053206ec5e701b9004600882e908e20b0a06ec3ff01b904267be810882d721dc10c8513181e21ba0aec96102d610dc0ae416b92c2181c0aece2b12d5055608c8154824f0d4408d801681d7072428640e5808e235a04ac16d012a036c09388eb089205b404a80db01d603940ae812711d605ac0c0828911be11442d787af064a325a0c0c405070610dc12e80c71bc21eba0b5c16d01d60394093809501b623ac2028bcf08a22f3421b828882bb05b4093809501b623ac20280eb01ca23cc00e8513089215cc5e784510511025604a88fd0a2605b407580e5024e00740c0845d0fb60a2204ac12711f211240b688e9024e23e40768d830d4205b407580e51a320254144412782da03ac0728e2b1ef6114c1448c870f5e049c06d811f11e610dc0b5412791d2003c47e8437060503ae0b680eb11d2049c64688f8824f05b42ca812681d705b42ca80eb024f2fc4715828881d7178c0b680e502b623ac093843d05120e8c2028595089617a438f871d0d1e1a8c34d860107b61c2475c8f3d01d6070c3df86231d2a0c141e6412782da056c16e889c81cb240406d88f681b304cc09a80d902b9026664f8462812709cc0498867013221ac21b809510c1026613f885f0126219c1488c390e3e1a8c34d807f10d209fc42f84050e121b6c254880310c9024e1398093013209dc13f885f10d60a444f7871d0c02144c023885d1c16213c175805e8133024c13f885f0132089c4304099886e09ca049c51310d2024c4358099109e039442e812710ca16bc2a18e1f03bd049e13f86d110bd039613f82e908e235c204cc09310d621a4289827f10be0394432852b095e0264287835310c1026613f885f10ba02641e98e0a81cb16bc2a18cc31c6a0b4c4218e8710b9024e13f885f10d2166428982730a5a0a442b280930162011c13b40938126008413f885f052227bc38f869b0d4621a421e87091d72360c43084a90526039410b82f7024e0dc2049c8690522024c139429184fe111c42f427f84e638ac13bc43710c109ce3da8843012e3dda0efc86103be210a080c03b02021b0a138c239122909be1d18258801b1154006424f854e0aa40344227844e023c1e8824e84cf036c4b3425d8b460c8212dc0470bae0d6c0178aaf0e7e1634029421f842607620f4c95511360bfc4bf400d8b623a5c006418b955e149c046806903d2062a0c8ced30321086606f887301b6219a10bc811014d00e608c8038835b19b414f416f842607341b181d90aaa15641b3816e800b00146f5415d819609da063c1ad126205744a380c71ef6252a063c15d018e251a0fec2cd00a106b60ae8947018e252c0d68227129106b60ae8947018e252c2a081ad127606fe70f8581077106b621b843f080a16640ae8947018e252c2a083211dc60a5c4a2415d82ba090449d415d837e252c2a38451190e25140d68d8f0dde252449884af089205720d6c1bf1296) (q (ReplayFast.packedGroup 6 0x81c000805e800f090c00082f3072e118c75f8054800b052410c400198aa000400285fd00de014404f82ed0352001c004801905d6005c0568cd3041e371200cc001000a05044ec8216801317642eb89dd13ca042c0528139028e06d44ea8a0901a204ac6f88073140626fc0048027139603d41f786b713f5005e08a8c530cba005a004c2650012102413040098052337a003c06f000200145378007138e0734028809f05da006420582eb032a291c40982651cf6002400f8c53151100663e280310d91005e00f8e7a801300a40d48669152612041f6400780de29bc08581a9000a00040e6805103ea08f410987c5142a310453b81b5000e2a142f28a890816291c13284d50e3610240d6400780de00046208a77036a084c50a87c5047e07d4537810b00a2001c52382650e3619b40d484d5053e0cc419585b5152637bc54040078816001600081cd00de0144176801903ea08f4109802b001204fc00b8c55000a1f1410680c11882070c013803b02a2170406680e30cf2001c542803715120cf42ff40378232101a003c0270f0e350c30a8006802f271c6908cd6800b00ac004813f003208f43378001042608fc0fa806f02a2014404f82ed18aa1f14366820d1882170406681b501c619e401c804315122a140da802700760cbc1ea80c90c1a0012004c019047a19bc0158001042608fc0fa806f02a20734028809f05da277400b8a1f18aa009c3e286cd14de01b404086150d12187c314847b154a00dc5b1803916b600f4077800900862d4c1978695063a06d42468c291659010e2a280cb041e085403e80bd021e04aa01ec9dd07a234ec1a2808517ee163201cc351007100de01d81c30b7e040c5ac815516b500ae56b80010032084c50d80ab03ea01bc0a88c5514b201b401e8080803331540158ad70032286c055806f02a200dc01ec6131c0d00de0158a590032020c50d402b80023104037802b036a1704037802b036a070c5be89e50002073405b8245038a154c03c402b805601bc000803d184600dc14381370b823484586403780de000401e8ce704be00ac0e68043006e0912021c0a10db900f6015803b003201bc0a88001039a00f4265826b048a0a2c05080bf027e083436a802702c2054431986350b7e39440608481150100f60378001048600dc1438c41013a170201bc02b003201bc01b87c50dba01441678092806f090c04e402b803201bc0a8800105da005c62a800100de00ac0da8c41165900ae50f80270f8a00ac5ac8a6f00da00ec000803716c600f4196833316a62d3417d8de8807b009c110403796b2287c53787c5004e01bc2df87c8805700ec00081cd00de014417680bf1cc209145b181c301c62a9401b8b5b0ba60cf462240198032000403782ed042e378c015803d1882033402187cd0061010e052813f0352054456e81b515ee388c239854702c20e043198aed0d221204580833b097a1264247403d9bc6000410b801900de014401586cd025a00f4730803106ce15dc242403d8d92388c61486790b8209940d940319cc205ba015c2ed06ba00dc4ec401980020bb456b80171bc60f2c000821700de01441768aa50f2a030c45081c3036a2d8c59684bf1851005e2fe8768800301bc028809f05da05ec00c89dd1646098c0dd803d009a013c0008a1f002e2a94018802b15ae030c3118769038e05cc0d5813d03b214fc5ac836506662d32018c01905da027c037817b007a01340278001143e2d6c19c833516b20d9c5a6402b802e334c098401780320bb404f806f02f600f4026804f0002287c00b812d1bc600c4366401780320bb404f806f02f600f4026804f0002287c05d832904fa09540f3802b0ed2028c07081d5002d00ae00c82ed013e01bc0bd803d009a013c0008a1f0176012419480511646098c01580f50222005c0ea8b6304220cc41f38b5280032c8c0dd805104c60804000866d05320a7c2da8153055a056c059403d80320bb4035827d04f609540f3803d08161da201ec01905da01ac13e825503ce2cb401e858704f630ec0378b2303760144131802b02f6024c0708201143e02ec05181d5008a20bc021801716b201c41a88a6f16b602a41cf40a380320144176817b04fa094c13d8b23012609540f38b2d1c2e01bc0dd8263013e0b4c5b1873901460a64205815081470594335866d0c7e18dc0d0819f0bf214dc49582b912a901ae037801905da01ac0a982ad020901ae04f82eb00322c8c0288201143e01bc0bd809f045e378c537804700d6025c051406b80a22c8c13181f916be10dc0b888ec803301bc028810b0032098c078806b1a42041415680cf035202d42f940cf85a21a0470340b5820a0064028806b00de098c09780f10376042c04f8129040a16d436e80b503d6033c0ac816302c218c431b823902fd0816037810b04c102d60bb806f00a20064131812f00d604a404f8d2102f60b4c11785b503d6028c0ac80b512320814112821f04e10896028809f014608bc48e8531086e31b210fcf4b097e0ff40604205895212e425a891d122a32742ba8e54816b12c405a41eb80d604a47b181ea80d7027c102806a83d7014400c81f900de098c097822f02e31ee4451412f85da09f4129810480d701ac3668075881604c2035c09f05d60ab4078806f00a2006405b8de3013601ac0b88201143a04bc09b840b00e9) (ReplayFast.packedGroup 6 0x3b0401d802d006639246cb808d03fa008400b80928067023400e803300ca226a016c03b023639d420d8349067e094c0a2802c80670234724811b08360d246cb81a5050600741498401007e2e4c25185830b02164c01985bd05021bfc096860117f60874248403f8d7a2e3c2de87050dfe180411180b30ee61b04005852b100d00ee08d8067083500b672484ff06de022c20a8e49005a1d2c08d80150506106c194804b007602bc01f8e330ea603fc66f81a7037207040198b6c802b105c00a405b8a62144c118877b09f10156228801a809f08c4289806f04390106020837280330bd408780551a420064027872a80ab01d40a6404f9a4e13d402a82ee809b0b4c00c810f05a60bd4015805503a6013c02d828b0282206a00fc453003a010a00dce2b003e031400d809b0172117a00fc157018a007c07c401380221754009811f01ba114c22e82d300b201c42898d3d0129004e02685d5099e114c2a1845d00b201c403188a311a61d743ad82cb0025018e28980111e6e1e9a02cc157162e018a026c04d099e150c12088d71346025c0f9821b12810136074801d00220134495800f013200ac149828c809b01340088051059601640b6404d801a043201ec0070079010e0798043009901ce2ca8efe80e3000c056406981c201a2036c6bb0aa21944115864903b609b436c822900da0192004c52d0572024c0ad8009005d01be0ed859b0a2614c438987110ca21aec34d86d9045215342a8806d833207244eb837b0dd100e638c800d070e08c406d8092802f005c11b401980720062003c007003101ae2a3816a805300a400c405f80fe006202ec5610031016e2a3852480ab151c265404f8a8e09aa026c7f1003101264ec8018808b016c00c40438a820062020c51f003100f62b18018807713f45df4039800e0bd201bc44d002200dc2218edd11b100de008844d0892233a017c065109500a60038660804f075c09340258a460614084402388c61b5c01540198032023c01c8023005e00da00cc039004600dc01380290882006421b8009121e00ec01289668077167c16581ef11a9006600c808f0072008c0138029088200dc01d84eb0802115c22e403b8012243a00cc039011e03b40138019005638cc5724019804600dc04780d5005200e400c896701da0e8c0138441059e221c0fb80f911aa273c29d80fc8073023c0138023006e00a44c1843708820e9426280df01aa00244834029808e00a2017cc8d01bd00a60138023005225741d18143006e023c2d08db50e3e1a8c7b080df001223f46b9870d001635444b74029811e008c01b80290e3a1222014c08f004600dc2d08029004e3c1c465824d074603b44e886f08053008c01b802705ce00a4156802f074606bc38f82eb011e3c1c07689cd04b100be011802703be00a40138023006e00bc681887c805f00a4011803705ce009c0c5825b120d00a60138029008e2572014c023006e0b9c0148b1702521c3a014c047004600dc17381af0e4219441738c9510e6076c0c74023804e00a4008802f0072259c0f881231d9e11440118c87064e002c18d8b171a5e003a01cc02f0052009c01c88d5024611440118c87064e12944704039805200e408e8ecf007607f4443403b9e9a00e60f0802f0892025c15f808e805f004401480dd05a6009c4c1895d1d9e114408e8c871196263c29b81e1012e06fc017867b0ca20674116402f856a13c443e802f120d00a6013801100722574014808f120e036c00480de807300f421f8011074a10dc06e82d3004e32141aa800f011e1acc04b853d0b4e03b4351838b03c6082c1c88d64806f00e401b89a9086e009c22089950746034c01d403d8806023a01dc83311ca1ed404782e1023a169c076841f15d22b4c35986b900021994351862f15be20541ee815f04ae039201cc03713522474014897d086e009c22089950746023c2d382491b2635d40878898806f011c01b80090efd00de4be8027132a0e8c48e82cb04961bec4728daf197600dc38b8c190bb900de2d3808e8053047c0c682cb0496139c27282b70cfe3ad2013c08f004e00a401b803b03ca00e406f8d890afa036c5f8897d123a0924472807708860ea404b89c2807700a41d284371c56023c0138c850d66180c3918489030624746b989b702ea068c04780df1b66239458b8097138100e60148437011e009c0f28d8917e21dfc48e84cd0072116c01d840b028204c46938367084500ee6e980770ae100e60f280270052023c6c48bf1123a13341248e2b03060e94209802b01d639345f588e509ee0b847628d77136d00de014808f004e36046c48bf10efe043c44c851b1e2900a6715808f004e26a41728029006e360406f88d5062e1c7c391862d021e221c0ed803903b6094c00185a105ca113404b8dc70df226842d980d70b0a04741d08f1102bd00e6129800308ca119c4cd89a10b66035c2c2812500821be40c2819702ed00de0148e2b011e243c01a80df021e1f044434025921e01441678025110d00d6208803188c6093c015c2f700020bca014c08f1c56009c4d482e5030e259c6c0890f0596122438e8c0304a20acc7a68886804f114c64382f101be023c7158d8d011e036c00887bb04ce002c0798437190a0d5422184670d6a1e7c1d48cb710e6091c6b18d05006a017200cc2cb05b1005e0c8871e8013))) (q (ReplayFast.packedGroup 5 0x21546e785e109563a2414a82490972039c0b3860903360f0c31b817c8007144c129812108fa0084034800309521a72006c00505ce004438e8c030e4219442968065002601cc0068017008e002c444401780aa21d459885df0d95004e049810f00a607444954011976e001600280170a26004410e870b192210dc12981210f6a203408e8421087205a2008c00500320004023810f003e09a40094005803a005c021803b000a0904019801b00fa1a7c20286fd1c5a16f42dc8011052612a440880688037006c21c8dbf00f9007600e805f00b20184156851300ea01dc02a8531004a00e403d809303fe022432a8b410ef6016c0de856b0dfe0722012c053002d0076156801701b6014c03c4017804a005c02180f700320604015401780a20074023802d021e005c00c803d00c6013403580670002013a02bc2310b3614c428986bb00da0d2a028c01d008e043c026851300a20b3c04980130b36092410e8437074a1c443858db31b26199464884ef0bc2053c75a401d804a00ec03b801d00ae088c3888665041201f202bc07300e100961568095055a144c79b807e80072044001852300d212a47a48391004a3df413e8e3f00ad01a62918003014e121c0438f7d031201a409a4073811a014c69f8133022e00aa029cd3f01c2014c13a802a800b00140394039800a00e203fc0050e3101f6002815c80f700143b94079800a07a203bc00501f501d6002868a80e3001431e406f800a1cfa035c0050f19019e002878a80c7001447b4061800a255202fc0050f6d016600287b280ab00141754043800a25fa01fc00508ad00f600288a8807700144964033800a25aa016c0051225007e00288d8803b00144804017800a216a009c005111500460028972801714b4379400580860144002800b02950016002800b0006175414280ad00b1002e06e8055000a000c00885d50bde17c426781f3003e034c03080d901320f2a002c00b000a00442ea80dd029600ac2f7808d01b1002e1788005099e03cc1428501039e00aa002c011002e0bc471581ed00260254002800b01623d64007401780aa007400885d501ba052c231802b0bde17c464f8e330d9a01ec2bc80d8802b00ac00a805f002a046c7248e750079005600b82a5002a022c0e54017803a046c7248293080239d4141841b0692064c760808d0076365c01680330a5a0e4c00b803f02b6031c0498e15096638b409d81dd02f21c140fd82c108ea0de45d1403f8a5a1dbc38286ff0dfa18045f382231ea610e400d84290a3201aa00bc11b0836064c73a83491d8200ec01680330a5a100407480170b7624aa00bc0e90236106c0c98e750692) (q (ReplayFast.packedGroup 3 0x241ca400d809a0b7c007400b800a14b428980110e421c7435d86010aa2088c0058065109603dc02981d1001d002e00880050e421aec28384a90a5a1654371800b021e011c01b8013001a06c436988468027011c09080690731003600286d31145002e002852d001e080c0ad80730125000e00580730005002e00282e700221c743008223001a165438f869b0e421aec32886490a5a144c600826d04621b64114834b045615440db8091097207245988c2b00ae2cbc6bc8101020e102c564400380de001417380110e3a18041118f6b001a1c7c34d86650cbe1c8435d80470126012c001800b046608d417387410e7a) (ReplayFast.packedGroup 2 0x401480010056000c08d804880070004003802b03ae011402e8463004e00040458040800300040018e2b002a00c2001c001006a005401f845c800301cc004800300020014173811280130014006801100161c7c38e83910d3618041118009021e00bc2ca802280130014006800f00e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21576 : (runProg 6 (evenMask 217) (s21576,get4 s21576 0) p21576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h39 h42 h62 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u112 (R u102 (R u78 Z2389 78) 102) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s21576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4634,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1093,(R (R Z6686 u64 64) u128 128),Z1093,Z1093⟩,Z2242,Z3331⟩,⟨⟨(R Z249 u14 14),Z5164,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1339 u94 94),(R (R Z7015 u64 64) u128 128),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2602,Z3599⟩,⟨⟨(R u4 Z554 4),Z5339,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1700 65),(R (R Z7292 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2743 117),Z3860⟩,⟨⟨Z895,Z5790,Z895,Z895⟩,⟨(R u39 Z1986 39),(R (R Z7666 u64 64) u128 128),(R u39 Z1986 39),(R u39 Z1986 39)⟩,(R u121 Z2937 121),Z4296⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),(R (R Z6805 u64 64) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2319 u61 61),Z3417⟩,⟨⟨Z334,(R Z5199 u87 87),Z334,Z334⟩,⟨(R u96 Z1431 96),(R (R Z7072 u80 80) u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2661,Z3718⟩,⟨⟨(R u78 Z631 78),(R Z5422 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1814 u103 103),(R (R Z7401 u80 80) u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2783 117),Z3884⟩,⟨⟨Z941,Z5828,Z941,Z941⟩,⟨Z2083,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2083,Z2083⟩,(R u57 Z3012 57),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5057 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1226 96),(R (R Z6877 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u39 Z2415 39),Z3501⟩,⟨⟨Z387,(R Z5231 u87 87),Z387,Z387⟩,⟨(R Z1496 u94 94),(R Z7173 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2694,Z3776⟩,⟨⟨(R u15 Z711 15),(R Z5485 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1851 68),(R (R Z7444 u80 80) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2834 117),Z4159⟩,⟨⟨(R u4 Z989 4),(R Z6085 u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z2147 42),(R (R Z7826 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z3086,Z4390⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5094 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1289,(R (R Z6931 u64 64) u128 128),Z1289,Z1289⟩,(R (R u112 (R Z2505 u80 80) 112) u128 128),Z3572⟩,⟨⟨(R u78 Z478 78),(R Z5303 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u15 Z1570 15),(R (R Z7237 u64 64) u128 128),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2721 53),Z3823⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5558,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u117 Z1917 117),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2909 u128 128),(R Z4229 u87 87)⟩,⟨⟨(R u53 Z1038 53),Z6422,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2220,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4639,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R (R Z6708 u64 64) u128 128),Z1100,Z1100⟩,(R u42 Z2256 42),Z3351⟩,⟨⟨(R u78 Z268 78),Z5169,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1355,(R (R Z7030 u64 64) u128 128),Z1355,Z1355⟩,Z2610,Z3620⟩,⟨⟨(R u4 Z561 4),Z5387,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u42 Z1726 42),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u117 Z2748 117),Z3868⟩,⟨⟨Z905,Z5803,Z905,Z905⟩,⟨(R u39 Z1998 39),(R (R Z7686 u64 64) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u121 Z2945 121),Z4304⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4696,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,Z6831,Z1153,Z1153⟩,Z2334,Z3425⟩,⟨⟨(R u4 Z341 4),(R Z5207 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1439 96),Z7088,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2666,Z3726⟩,⟨⟨(R u78 Z635 78),(R Z5427 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1818,(R Z7418 u80 80),Z1818,Z1818⟩,Z2806,Z3938⟩,⟨⟨(R Z967 u91 91),Z5834,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u121 Z3026 121),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5067 u87 87),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1239 57),Z6901,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u39 (R u15 Z2419 15) 39),Z3531⟩,⟨⟨(R u65 Z415 65),(R Z5279 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1505,(R Z7190 u80 80),Z1505,Z1505⟩,Z2703,Z3783⟩,⟨⟨(R u15 Z715 15),(R Z5496 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1859 68),(R Z7462 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878,Z4172⟩,⟨⟨(R u68 Z1004 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u42 Z2157 42) u58 58),(R (R Z7841 u64 64) u128 128),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,Z3098,Z4401⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5099 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1305,(R Z6941 u80 80),Z1305,Z1305⟩,(R u57 (R u53 Z2525 53) 57),Z3579⟩,⟨⟨(R u15 Z500 15),(R Z5313 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1583 96),(R Z7261 u110 110),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2726 53),Z3829⟩,⟨⟨(R u1 Z819 1),Z5563,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1966 102),(R Z7525 u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u57 Z2921 57),(R Z4237 u87 87)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6490 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2225,(R (R Z3234 u61 61) u64 64),Z4609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,Z6726,Z1105,Z1105⟩,(R u112 Z2274 112),Z3357⟩,⟨⟨(R u15 Z289 15),Z5180,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1367,(R (R Z7035 u64 64) u128 128),Z1367,Z1367⟩,Z2634,Z3645⟩,⟨⟨(R u68 Z574 68),Z5394,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1762 u106 106),(R (R Z7352 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2754 53),Z3876⟩,⟨⟨Z914,Z5810,Z914,Z914⟩,⟨Z2030,(R (R Z7717 u64 64) u128 128),Z2030,Z2030⟩,(R (R Z2998 u106 106) u126 126),(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4712,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1186,(R (R (R Z6847 u64 64) u94 94) u128 128),Z1186,Z1186⟩,(R Z2345 u110 110),Z3470⟩,⟨⟨(R u4 Z352 4),(R (R Z5216 u87 87) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u61 61),Z7123,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2674,Z3735⟩,⟨⟨(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R Z5475 u91 91),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z701 78) u80 80) u94 94) u110 110)⟩,⟨(R u4 Z1828 4),(R Z7425 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2810 53),Z3962⟩,⟨⟨(R u4 Z973 4),Z5859,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121),(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5074,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1251 57),Z6908,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u112 Z2430 112),Z3540⟩,⟨⟨(R u65 Z424 65),(R Z5286 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7197 u80 80),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2709,Z3789⟩,⟨⟨(R u15 Z719 15),(R Z5503 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1864 68),(R Z7472 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2883 u64 64),(R Z4192 u87 87)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6229 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R (R Z7848 u64 64) u128 128),Z2189,Z2189⟩,(R Z3103 u128 128),Z4409⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5109,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1317,(R (R Z6958 u64 64) u128 128),Z1317,Z1317⟩,(R u121 (R u117 Z2551 117) 121),Z3585⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5322 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7275,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u53 Z2732 53),Z3835⟩,⟨⟨(R u65 Z845 65),Z5574,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1973 102),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u57 Z2928 57),(R Z4244 u87 87)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2234,Z3257,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4678,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),Z6759,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u112 Z2287 112),Z3378⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5189,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1415 u32 32),(R (R Z7052 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2646,Z3708⟩,⟨⟨(R u68 Z587 68),Z5411,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u39 Z1776 39),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u39 Z1776 39),(R u39 Z1776 39)⟩,(R u53 Z2760 53),Z3880⟩,⟨⟨Z922,Z5823,Z922,Z922⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z7731 u64 64) u128 128),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,(R u57 Z3002 57),(R Z4337 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4725,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1208 u32 32),Z6864,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2401,Z3491⟩,⟨⟨(R u68 Z367 68),(R (R Z5221 u87 87) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1473 u61 61),Z7145,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2683,Z3741⟩,⟨⟨(R u15 Z707 15),(R Z5480 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1836 4),(R Z7439 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 (R u39 Z2820 39) 53),Z4136⟩,⟨⟨(R u4 Z982 4),Z5870,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z2137 42),(R (R Z7795 u64 64) u128 128),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R (R Z3073 u58 58) u64 64),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5085,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),(R (R Z6916 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2485 112),Z3550⟩,⟨⟨(R u65 Z431 65),(R Z5291 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,(R (R Z7214 u64 64) u128 128),Z1566,Z1566⟩,Z2715,Z3795⟩,⟨⟨(R u15 Z725 15),Z5553,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z2901,(R Z4220 u87 87)⟩,⟨⟨Z1023,(R (R Z6333 u80 80) u110 110),Z1023,Z1023⟩,Z2210,(R u121 (R u117 Z3149 117) 121),Z4590⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5157,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1334,(R (R Z6981 u64 64) u128 128),Z1334,Z1334⟩,(R Z2582 u58 58),Z3593⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5331,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z7286 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2738 117),Z3841⟩,⟨⟨Z864,Z5580,Z864,Z864⟩,⟨(R u39 Z1978 39),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u121 Z2932 121),Z4277⟩,⟨⟨Z1081,Z6646,Z1081,Z1081⟩,Z2238,(R Z3261 u128 128),Z4629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4636,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1097,(R (R Z6688 u64 64) u128 128),Z1097,Z1097⟩,(R u42 Z2244 42),Z3337⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z5166,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1340 u94 94),Z7019,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2606,Z3601⟩,⟨⟨(R u4 Z555 4),Z5382,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R Z7298 u80 80),Z1706,Z1706⟩,(R u117 Z2744 117),Z3861⟩,⟨⟨Z897,Z5792,Z897,Z897⟩,⟨(R u39 Z1987 39),(R (R Z7672 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u121 Z2938 121),Z4297⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,Z6813,Z1130,Z1130⟩,(R Z2320 u61 61),Z3418⟩,⟨⟨(R u4 Z335 4),(R Z5200 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1432 96),(R Z7076 u80 80),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2662,Z3719⟩,⟨⟨(R u78 Z632 78),(R Z5423 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1815,(R (R (R Z7410 u64 64) u80 80) u128 128),Z1815,Z1815⟩,(R u117 (R u102 Z2785 102) 117),Z3885⟩,⟨⟨Z947,Z5829,Z947,Z947⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7752 u94 94),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z3013 57),(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5058 u87 87) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1228 96),(R Z6879 u110 110),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u39 (R u15 Z2416 15) 39),Z3505⟩,⟨⟨(R u1 Z389 1),(R Z5232 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u94 94),Z7179,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2698,Z3778⟩,⟨⟨(R u15 Z712 15),(R Z5487 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2843 117),Z4160⟩,⟨⟨(R u4 Z990 4),Z6089,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z2149 42),(R (R Z7831 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3088,Z4392⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5096 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1299,(R Z6933 u80 80),Z1299,Z1299⟩,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z3574⟩,⟨⟨(R Z490 u106 106),(R Z5307 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1571,(R (R Z7247 u64 64) u128 128),Z1571,Z1571⟩,(R u53 Z2722 53),Z3826⟩,⟨⟨Z811,Z5560,Z811,Z811⟩,⟨(R u102 Z1954 102),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z2910 u128 128),(R Z4232 u87 87)⟩,⟨⟨(R u53 Z1039 53),Z6442,(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2221,Z3211,Z4605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4640,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z6710 u64 64) u128 128),Z1101,Z1101⟩,(R u42 Z2258 42),Z3352⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z5171,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1363,(R Z7031 u110 110),Z1363,Z1363⟩,Z2611,Z3633⟩,⟨⟨(R u4 Z563 4),Z5389,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1735 u38 38),(R (R Z7319 u64 64) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u117 Z2751 117),Z3873⟩,⟨⟨Z908,Z5804,Z908,Z908⟩,⟨(R u39 Z2001 39),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u121 Z2974 121),Z4309⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4698,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1154,Z6834,Z1154,Z1154⟩,Z2336,Z3462⟩,⟨⟨(R u4 Z345 4),(R (R Z5208 u87 87) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1444 u91 91),Z7098,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2667,Z3729⟩,⟨⟨(R Z651 u79 79),(R Z5428 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1822 4),(R Z7421 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53),Z3942⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z5836,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2095 57),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3027 121),(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5070 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1242 57),(R Z6902 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u15 Z2420 15),Z3534⟩,⟨⟨(R u65 Z418 65),(R Z5281 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1507 62),(R Z7191 u80 80),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2704,Z3784⟩,⟨⟨(R u15 Z716 15),(R Z5498 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1860 68),(R Z7466 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64),Z4177⟩,⟨⟨(R u68 Z1006 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z7842 u64 64) u128 128),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R Z3099 u128 128),Z4403⟩⟩,⟨⟨⟨Z175,(R Z5101 u91 91),Z175,Z175⟩,⟨(R Z1311 u58 58),(R (R Z6942 u80 80) u110 110),(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u121 (R u117 Z2538 117) 121),Z3581⟩,⟨⟨(R u15 Z506 15),(R Z5318 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z7264 u64 64) u128 128),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨(R u1 Z825 1),Z5565,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1969 102),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z2922 57),(R Z4240 u87 87)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6529 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2228,(R (R Z3235 u61 61) u64 64),Z4617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z6727 u110 110),Z1114,Z1114⟩,(R u112 Z2275 112),Z3373⟩,⟨⟨(R u39 (R u15 Z290 15) 39),Z5182,(R u39 (R u15 Z290 15) 39),(R u39 (R u15 Z290 15) 39)⟩,⟨Z1394,(R (R Z7036 u64 64) u128 128),Z1394,Z1394⟩,Z2635,Z3684⟩,⟨⟨(R u68 Z580 68),Z5396,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1765,(R (R (R Z7361 u64 64) u94 94) u128 128),Z1765,Z1765⟩,(R u62 (R u53 Z2755 53) 62),Z3877⟩,⟨⟨Z915,Z5811,Z915,Z915⟩,⟨(R u39 Z2040 39),(R Z7723 u110 110),(R u39 Z2040 39),(R u39 Z2040 39)⟩,Z2999,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4717,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1189,Z6858,Z1189,Z1189⟩,(R Z2346 u110 110),Z3471⟩,⟨⟨(R u4 Z353 4),(R (R Z5217 u87 87) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1470 u61 61),(R Z7124 u110 110),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2677,Z3737⟩,⟨⟨(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R Z5476 u91 91),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z702 78) u80 80) u94 94) u110 110)⟩,⟨(R u4 Z1831 4),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2817 53),Z3970⟩,⟨⟨(R u4 Z976 4),Z5861,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3039 121),(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5079,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z6910,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 Z2433 112),Z3542⟩,⟨⟨(R u65 Z427 65),(R Z5287 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z7198 u80 80) u110 110),Z1553,Z1553⟩,Z2710,Z3791⟩,⟨⟨(R u15 Z720 15),(R Z5505 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1871,(R (R (R Z7473 u64 64) u80 80) u128 128),Z1871,Z1871⟩,Z2892,(R (R Z4193 u87 87) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2191,(R (R (R Z7850 u64 64) u110 110) u128 128),Z2191,Z2191⟩,(R Z3104 u128 128),Z4417⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5111,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1322,Z6963,Z1322,Z1322⟩,Z2560,Z3586⟩,⟨⟨(R Z541 u79 79),(R Z5323 u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z7277 u64 64) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,(R u53 Z2735 53),Z3837⟩,⟨⟨(R u65 Z849 65),Z5576,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z7604 u64 64) u128 128),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4249 u87 87)⟩,⟨⟨(R Z1070 u87 87),(R (R Z6597 u64 64) u128 128),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2235,(R Z3258 u128 128),Z4625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),(R (R Z6763 u64 64) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2292 u106 106),Z3380⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5191,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1418,(R Z7068 u80 80),Z1418,Z1418⟩,Z2649,Z3710⟩,⟨⟨(R u68 Z592 68),Z5412,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u39 Z1782 39),(R (R Z7396 u64 64) u128 128),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u62 (R u53 Z2762 53) 62),Z3881⟩,⟨⟨Z928,Z5824,Z928,Z928⟩,⟨(R u102 Z2072 102),(R (R Z7732 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3003 57),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4726,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1219 96),Z6866,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u39 Z2412 39),Z3493⟩,⟨⟨(R u68 Z372 68),(R Z5226 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1485,(R (R Z7157 u64 64) u128 128),Z1485,Z1485⟩,Z2684,Z3756⟩,⟨⟨(R u15 Z708 15),(R Z5482 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1837 4),(R (R Z7440 u80 80) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2821 53),Z4156⟩,⟨⟨(R u4 Z984 4),Z5954,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z2138 42),(R (R Z7807 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R (R Z3074 u58 58) u64 64),Z4385⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5087,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),(R Z6917 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 (R (R Z2502 u80 80) u110 110) 112),Z3563⟩,⟨⟨Z440,(R Z5298 u87 87),Z440,Z440⟩,⟨(R u15 Z1567 15),Z7220,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2716,Z3801⟩,⟨⟨(R u15 Z728 15),Z5554,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z2904,(R Z4221 u87 87)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2212,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4592⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5159,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1335 u94 94),(R (R Z6991 u64 64) u128 128),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R Z2585 u58 58),Z3594⟩,⟨⟨Z546,Z5332,Z546,Z546⟩,⟨(R u65 Z1689 65),(R Z7287 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2740 117),Z3854⟩,⟨⟨Z885,Z5581,Z885,Z885⟩,⟨(R u39 Z1981 39),(R (R Z7631 u64 64) u128 128),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u121 Z2933 121),Z4281⟩,⟨⟨Z1087,(R (R Z6652 u64 64) u128 128),Z1087,Z1087⟩,Z2239,Z3263,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R (R (R Z6697 u64 64) u110 110) u128 128),Z1098,Z1098⟩,(R u42 Z2245 42),Z3339⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z5167,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1344,(R (R Z7021 u64 64) u128 128),Z1344,Z1344⟩,Z2607,Z3602⟩,⟨⟨(R u4 Z557 4),Z5385,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R (R Z7303 u80 80) u110 110),Z1712,Z1712⟩,(R u117 Z2745 117),Z3862⟩,⟨⟨Z899,Z5793,Z899,Z899⟩,⟨(R u39 Z1988 39),(R (R Z7681 u64 64) u128 128),(R u39 Z1988 39),(R u39 Z1988 39)⟩,(R u121 Z2942 121),Z4301⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R (R Z6817 u64 64) u128 128),Z1135,Z1135⟩,(R Z2321 u61 61),Z3422⟩,⟨⟨(R u4 Z339 4),(R Z5204 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2663,Z3721⟩,⟨⟨(R u78 Z633 78),(R Z5425 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1816 u103 103),(R Z7412 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2786 117),(R Z3906 u87 87)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5831,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z3014 57),(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5064 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1231 u87 87),(R Z6886 u80 80),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u15 Z2417 15),Z3527⟩,⟨⟨(R u1 Z392 1),(R Z5234 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u94 94),(R Z7184 u110 110),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2700,Z3780⟩,⟨⟨(R u15 Z713 15),(R Z5494 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1854 68),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z2857 u87 87) u103 103),Z4168⟩,⟨⟨(R u68 Z999 68),(R (R Z6098 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z2151 42),(R (R Z7832 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3092,Z4397⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5097 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1300,(R (R Z6936 u80 80) u94 94),Z1300,Z1300⟩,(R u57 (R u53 Z2512 53) 57),Z3575⟩,⟨⟨Z493,(R Z5309 u87 87),Z493,Z493⟩,⟨(R u15 Z1572 15),(R (R Z7253 u94 94) u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2724 53),Z3827⟩,⟨⟨(R u1 Z814 1),Z5561,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1957 102),(R (R Z7511 u64 64) u128 128),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2911 u128 128),(R Z4233 u87 87)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6448 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2222,(R (R Z3232 u61 61) u64 64),Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4646,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z6714,Z1102,Z1102⟩,(R Z2267 u48 48),Z3353⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z5178,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1364,(R (R (R Z7033 u64 64) u110 110) u128 128),Z1364,Z1364⟩,Z2613,Z3637⟩,⟨⟨(R u4 Z564 4),Z5392,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u102 Z1744 102),(R (R Z7331 u64 64) u128 128),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u117 Z2752 117),Z3874⟩,⟨⟨Z911,Z5806,Z911,Z911⟩,⟨(R u39 Z2002 39),Z7707,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u121 Z2976 121),Z4311⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4700,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,(R Z6835 u110 110),Z1155,Z1155⟩,(R Z2342 u110 110),Z3465⟩,⟨⟨(R u4 Z347 4),(R (R Z5213 u87 87) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,(R (R Z7117 u64 64) u128 128),Z1447,Z1447⟩,Z2668,Z3730⟩,⟨⟨(R u78 Z683 78),(R Z5430 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1825 4),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2808 53),Z3954⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5856,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3028 121),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5072 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),Z6904,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u39 (R u15 Z2421 15) 39),Z3538⟩,⟨⟨(R u65 Z421 65),(R Z5282 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),(R Z7193 u80 80),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2706,Z3786⟩,⟨⟨(R u15 Z717 15),(R Z5499 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u68 Z1862 68),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64),Z4185⟩,⟨⟨(R u68 Z1008 68),Z6197,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R (R Z7845 u64 64) u110 110) u128 128),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R Z3100 u128 128),Z4404⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5106,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1312 u58 58),(R Z6943 u80 80),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u121 (R u117 Z2544 117) 121),Z3582⟩,⟨⟨(R u15 Z512 15),(R Z5319 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1637 96),(R (R Z7271 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2729 53),Z3832⟩,⟨⟨(R u65 Z840 65),Z5572,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z7566 u64 64) u128 128),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u57 Z2926 57),(R Z4241 u87 87)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2230,(R Z3237 u61 61),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R (R Z6730 u64 64) u128 128),Z1115,Z1115⟩,Z2278,Z3375⟩,⟨⟨(R u39 (R u15 Z296 15) 39),Z5184,(R u39 (R u15 Z296 15) 39),(R u39 (R u15 Z296 15) 39)⟩,⟨Z1398,(R Z7038 u80 80),Z1398,Z1398⟩,Z2639,Z3686⟩,⟨⟨(R u68 Z581 68),Z5407,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u39 Z1770 39),(R (R Z7369 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u53 Z2757 53),Z3878⟩,⟨⟨Z916,Z5813,Z916,Z916⟩,⟨(R u112 (R u102 Z2067 102) 112),(R (R Z7726 u64 64) u128 128),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,(R u57 Z3000 57),(R Z4333 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4718,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1192,Z6861,Z1192,Z1192⟩,Z2347,Z3472⟩,⟨⟨(R u68 Z361 68),(R (R Z5218 u87 87) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1471 u61 61),(R (R Z7127 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2680,Z3738⟩,⟨⟨(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R Z5477 u91 91),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z704 78) u80 80) u94 94) u110 110)⟩,⟨(R u4 Z1833 4),(R (R Z7434 u80 80) u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 (R u39 Z2818 39) 53),(R Z4124 u87 87)⟩,⟨⟨(R u4 Z978 4),Z5863,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2128 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3052,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5080,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R Z6913 u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2439,Z3543⟩,⟨⟨(R u65 Z428 65),(R Z5288 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1564,(R Z7199 u80 80),Z1564,Z1564⟩,Z2713,Z3792⟩,⟨⟨(R u15 Z722 15),(R Z5507 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R (R Z7475 u80 80) u110 110),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,Z2895,(R Z4200 u87 87)⟩,⟨⟨(R u68 Z1015 68),(R (R Z6292 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2198,(R (R Z7852 u64 64) u128 128),Z2198,Z2198⟩,(R u121 (R u117 Z3142 117) 121),Z4420⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5112,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,Z6964,Z1328,Z1328⟩,Z2576,Z3589⟩,⟨⟨(R Z543 u91 91),(R Z5324 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z7279 u110 110),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,(R (R u53 Z2736 53) u61 61),Z3839⟩,⟨⟨(R u65 Z851 65),Z5577,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7617 u64 64) u128 128),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u121 Z2930 121),(R Z4252 u87 87)⟩,⟨⟨Z1076,(R (R Z6600 u64 64) u128 128),Z1076,Z1076⟩,Z2236,(R Z3259 u128 128),Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4681,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u94 94),(R (R Z6778 u64 64) u128 128),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2316 u61 61),Z3413⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z5193 u87 87) u91 91),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1419 u32 32),(R Z7070 u80 80),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2659,Z3713⟩,⟨⟨Z599,Z5414,Z599,Z599⟩,⟨Z1789,(R (R Z7397 u64 64) u128 128),Z1789,Z1789⟩,(R u117 Z2780 117),Z3882⟩,⟨⟨Z935,Z5825,Z935,Z935⟩,⟨(R u112 Z2073 112),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z3010 57),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4727,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1222 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2413,Z3495⟩,⟨⟨(R u68 Z373 68),(R Z5227 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1487,(R (R Z7162 u64 64) u128 128),Z1487,Z1487⟩,Z2689,Z3763⟩,⟨⟨(R u15 Z709 15),(R Z5483 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1838 4),(R Z7442 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 (R u39 Z2822 39) 53),Z4157⟩,⟨⟨(R u4 Z986 4),Z6006,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z2140 42),(R (R Z7817 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R (R Z3075 u58 58) u64 64),Z4387⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5088 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1282 u91 91),Z6923,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z3564⟩,⟨⟨(R Z461 u14 14),(R Z5300 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1568,(R (R Z7226 u64 64) u128 128),Z1568,Z1568⟩,Z2717,Z3803⟩,⟨⟨(R u15 Z729 15),Z5555,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z7483 u80 80) u110 110),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R Z2906 u128 128),(R Z4223 u87 87)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2215,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4597⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5161,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2600,Z3595⟩,⟨⟨(R u4 Z548 4),Z5336,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2741 117),Z3858⟩,⟨⟨Z887,Z5583,Z887,Z887⟩,⟨(R u39 Z1982 39),(R (R Z7632 u64 64) u128 128),(R u39 Z1982 39),(R u39 Z1982 39)⟩,(R u121 Z2934 121),Z4289⟩,⟨⟨Z1088,(R (R Z6670 u64 64) u128 128),Z1088,Z1088⟩,Z2240,Z3317,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4638,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1099,(R (R (R Z6698 u64 64) u110 110) u128 128),Z1099,Z1099⟩,(R u42 Z2246 42),Z3341⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z5168,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1349,(R (R Z7026 u64 64) u128 128),Z1349,Z1349⟩,Z2608,Z3613⟩,⟨⟨(R u4 Z560 4),Z5386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u42 Z1720 42),(R Z7304 u80 80),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u117 Z2747 117),Z3866⟩,⟨⟨Z901,Z5795,Z901,Z901⟩,⟨(R u39 Z1995 39),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u121 Z2944 121),Z4303⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4693,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R (R Z6828 u64 64) u128 128),Z1151,Z1151⟩,Z2332,Z3424⟩,⟨⟨(R u4 Z340 4),(R Z5205 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1438 96),Z7087,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2665,Z3722⟩,⟨⟨(R u78 Z634 78),(R Z5426 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1817 u103 103),(R Z7415 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 (R u102 Z2789 102) 117),(R Z3914 u91 91)⟩,⟨⟨(R Z966 u87 87),Z5832,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z7757 u94 94),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u57 Z3015 57),(R Z4353 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5065 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R (R Z6900 u64 64) u128 128),Z1235,Z1235⟩,(R u39 Z2418 39),Z3528⟩,⟨⟨(R u1 Z401 1),(R Z5277 u87 87),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1499,(R (R Z7187 u64 64) u128 128),Z1499,Z1499⟩,Z2701,Z3782⟩,⟨⟨(R u15 Z714 15),(R Z5495 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1857 68),(R Z7461 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859,Z4169⟩,⟨⟨(R u68 Z1002 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z2154 42),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3094,Z4400⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5098 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,(R Z6937 u80 80),Z1302,Z1302⟩,(R u57 (R u53 Z2518 53) 57),Z3577⟩,⟨⟨(R u15 Z499 15),(R Z5311 u87 87),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u15 Z1573 15),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2725 53),Z3828⟩,⟨⟨(R u1 Z817 1),Z5562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1963 102),(R (R Z7521 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z2920 57),(R Z4236 u87 87)⟩,⟨⟨(R u53 Z1043 53),Z6486,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2224,(R (R Z3233 u61 61) u64 64),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z6723,Z1103,Z1103⟩,(R u112 Z2273 112),Z3355⟩,⟨⟨Z281,Z5179,Z281,Z281⟩,⟨Z1366,Z7034,Z1366,Z1366⟩,Z2623,Z3641⟩,⟨⟨(R u4 Z566 4),Z5393,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u102 Z1750 102),(R (R Z7342 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2753,Z3875⟩,⟨⟨Z913,Z5807,Z913,Z913⟩,⟨(R u39 Z2003 39),(R Z7708 u110 110),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u121 Z2981 121),(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4710,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,(R (R Z6838 u64 64) u128 128),Z1182,Z1182⟩,(R Z2344 u110 110),Z3467⟩,⟨⟨(R u4 Z351 4),(R (R Z5214 u87 87) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1453,Z7120,Z1453,Z1453⟩,Z2671,Z3733⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5473 u91 91),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u4 Z1827 4),(R Z7423 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 (R u39 Z2809 39) 53),Z3958⟩,⟨⟨Z970,Z5857,Z970,Z970⟩,⟨(R u121 Z2123 121),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3036 121),(R Z4357 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5073 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1250 57),(R Z6907 u94 94),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u112 Z2428 112),Z3539⟩,⟨⟨(R u65 Z422 65),(R Z5284 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1518 62),(R Z7194 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2707,Z3787⟩,⟨⟨(R u15 Z718 15),(R Z5500 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1863 68),(R (R Z7470 u80 80) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2882,Z4188⟩,⟨⟨(R u68 Z1010 68),(R Z6217 u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u42 Z2161 42) u58 58),(R (R Z7847 u64 64) u128 128),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R Z3101 u128 128),Z4408⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5107,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1313 u58 58),(R (R (R Z6945 u64 64) u80 80) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R u121 (R u117 Z2550 117) 121),Z3583⟩,⟨⟨Z517,(R Z5321 u91 91),Z517,Z517⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z7274 u110 110),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,(R u53 Z2731 53),Z3833⟩,⟨⟨(R u65 Z843 65),Z5573,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7587 u64 64) u128 128),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z2927 57),(R Z4242 u87 87)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2233,Z3256,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,Z6756,Z1118,Z1118⟩,(R u112 Z2285 112),Z3376⟩,⟨⟨(R u39 (R u15 Z301 15) 39),Z5187,(R u39 (R u15 Z301 15) 39),(R u39 (R u15 Z301 15) 39)⟩,⟨Z1403,Z7042,Z1403,Z1403⟩,Z2645,Z3707⟩,⟨⟨(R u68 Z586 68),Z5409,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u39 Z1771 39),(R (R Z7382 u64 64) u128 128),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u62 (R u53 Z2758 53) 62),Z3879⟩,⟨⟨Z917,Z5815,Z917,Z917⟩,⟨(R u112 (R u102 Z2070 102) 112),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,(R u57 Z3001 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨Z88,Z4720,Z88,Z88⟩,⟨(R Z1203 u32 32),(R (R Z6862 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u62 (R u42 Z2354 42) 62),Z3489⟩,⟨⟨(R u68 Z366 68),(R (R Z5219 u87 87) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1472 u61 61),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2681,Z3739⟩,⟨⟨(R u15 Z706 15),(R Z5478 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1834 4),(R Z7436 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2819 53),(R Z4132 u91 91)⟩,⟨⟨(R u4 Z980 4),Z5865,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2131 u106 106),(R (R (R Z7793 u64 64) u110 110) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3072,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5082,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),Z6914,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2453 u79 79) u103 103),Z3546⟩,⟨⟨(R u65 Z430 65),(R Z5289 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u15 Z1565 15),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2714,Z3794⟩,⟨⟨(R u15 Z723 15),Z5551,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z7477 u80 80),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,Z2898,(R Z4217 u87 87)⟩,⟨⟨(R u68 Z1016 68),(R Z6301 u80 80),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2207,(R u121 (R u117 Z3148 117) 121),Z4589⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5114,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1330,(R (R Z6970 u64 64) u128 128),Z1330,Z1330⟩,(R Z2581 u58 58),Z3591⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5326 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z7282 u64 64) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,(R u117 Z2737 117),Z3840⟩,⟨⟨Z859,Z5578,Z859,Z859⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7626 u64 64) u128 128),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u121 Z2931 121),(R Z4256 u91 91)⟩,⟨⟨Z1077,(R (R Z6626 u64 64) u128 128),Z1077,Z1077⟩,Z2237,(R Z3260 u128 128),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2318 u61 61),Z3415⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5194 u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R Z1420 u32 32),(R Z7071 u80 80),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2660,Z3716⟩,⟨⟨(R u15 Z615 15),Z5416,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1813 u103 103),(R Z7400 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 (R u102 Z2782 102) 117),Z3883⟩,⟨⟨Z938,Z5827,Z938,Z938⟩,⟨(R u112 Z2076 112),(R Z7742 u94 94),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z3011 57),(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4728,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1223 96),Z6876,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u15 Z2414 15),Z3498⟩,⟨⟨(R u68 Z379 68),(R Z5229 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1495 u94 94),(R (R Z7171 u64 64) u128 128),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2693,Z3775⟩,⟨⟨(R u15 Z710 15),(R Z5484 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1848 68),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2833 117),Z4158⟩,⟨⟨(R u4 Z987 4),(R (R Z6028 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z2141 42),(R (R Z7822 u64 64) u128 128),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R (R Z3078 u58 58) u64 64),Z4388⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5093 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1288,(R Z6928 u110 110),Z1288,Z1288⟩,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z3566⟩,⟨⟨(R u78 Z472 78),(R Z5302 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1569 15),(R Z7234 u110 110),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2718,Z3806⟩,⟨⟨(R u15 Z731 15),Z5556,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u117 Z1914 117),(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2907 u128 128),(R Z4224 u87 87)⟩,⟨⟨(R u53 Z1036 53),Z6402,(R u53 Z1036 53),(R u53 Z1036 53)⟩,Z2216,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4598⟩⟩,⟨⟨⟨Z228,Z5162,Z228,Z228⟩,⟨(R Z1337 u94 94),(R (R Z7008 u64 64) u128 128),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2601,Z3596⟩,⟨⟨(R u4 Z551 4),Z5337,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1698 65),(R (R Z7291 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2742 117),Z3859⟩,⟨⟨Z888,Z5585,Z888,Z888⟩,⟨(R u39 Z1984 39),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u121 Z2936 121),Z4291⟩,⟨⟨Z1090,(R (R Z6685 u64 64) u128 128),Z1090,Z1090⟩,Z2241,Z3323,Z4633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21576 ok21576)
