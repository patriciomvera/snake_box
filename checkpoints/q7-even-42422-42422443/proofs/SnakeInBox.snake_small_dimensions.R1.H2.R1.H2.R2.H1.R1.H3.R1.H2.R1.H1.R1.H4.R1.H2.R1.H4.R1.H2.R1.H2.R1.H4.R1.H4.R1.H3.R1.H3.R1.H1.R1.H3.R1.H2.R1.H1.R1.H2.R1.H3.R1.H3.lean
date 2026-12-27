import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 107764756545596) (lf 90117)) (node (lf 1384489) (lf 112159246417996) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 1135009369000935482) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 6936669403027247153164) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379454317793767374980) (lf 3522881) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 1144039658604183652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1144050653250650196) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 8191237152325639897102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 3539307) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 126457528238156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092016033906830) (lf 1022435872601735188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941709) (lf 118757188632596) (lf 1941709) (lf 1941709))) (node (node (lf 2214764557) (lf 16643981317) (lf 2214764557) (lf 2214764557)) (node (lf 103916399583387) (lf 9371954890327439704108) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917328870719638) (lf 1022438073504071728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852564533) (lf 107762877497376) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597575) (lf 3178773) (lf 8117459209618201296958) (lf 1597575)) (node (lf 11879653541) (lf 1008919575289135182) (lf 11879653541) (lf 11879653541)) (node (lf 125907840311491) (lf 9371873843126332932172) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800657) (lf 90169349013516) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5167489035) (lf 3457357) (lf 5167489035) (lf 5167489035)) (node (lf 97318524510351) (lf 102266124582956) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 9371981940512506298464) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755017) (lf 82473304375316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 810731505810817156) (lf 3219847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 16643981396) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1022405086678351898) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089199) (lf 114359276273686) (lf 2089199) (lf 2089199))) (node (node (lf 270353) (lf 94563637493765) (lf 270353) (lf 270353)) (node (lf 4094124085) (lf 9150503890549486485550) (lf 4094124085) (lf 4094124085)) (node (lf 123709622509721) (lf 1022424880303865918) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 91270471270436) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1613957) (lf 3178789) (lf 114362497499206) (lf 1613957)) (node (lf 12550791339) (lf 136347495596039) (lf 12550791339) (lf 12550791339)) (node (lf 7896134315035445444742) (lf 9371972922318135263308) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961569) (lf 8117459182130410602508) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9961593105863934074886) (lf 3424599) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719405) (lf 117659421818926) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016041) (lf 7231844334202947633172) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214797333) (lf 98964972404743) (lf 2214797333) (lf 2214797333)) (node (lf 12819161239) (lf 138553766936676) (lf 12819161239) (lf 12819161239)) (node (lf 1728659) (lf 1022420480244023328) (lf 1728659) (lf 1728659)) (node (lf 130857723298000) (lf 7010609509406131847194) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 8338730055520019054755) (lf 1008901983103090734) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 9371972905825460846638) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967005339) (lf 15235416144) (lf 14967005339) (lf 14967005339)) (node (lf 1040507) (lf 8117423167627042734118) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598057) (lf 3457327) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1144031962157006934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512069) (lf 9298194954321929224270) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 7674566188674247294990) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945547) (lf 1022431474152505358) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 7969822183543728963604) (lf 1958115) (lf 1958115))) (node (node (lf 7969822190145161576596) (lf 688133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 8412553061706957799468) (lf 16711622825) (lf 16711622825)) (node (lf 52232641372183) (lf 1044959919126413348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 91270202834976) (lf 2007267) (lf 2007267))) (node (node (lf 8412526037914533249156) (lf 1116991672560844852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866543) (lf 1144013269855010868) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369941) (lf 8117206980551277395980) (lf 8389369941) (lf 8389369941)) (node (lf 69826438225983) (lf 7969876246530466807864) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 108864268189756) (lf 155659)) (node (lf 7046766631) (lf 1026932874152804428) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 8559982881516640485388) (lf 14967038159) (lf 14967038159))) (node (node (lf 1812062219) (lf 3227973) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 1135033558861054054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198019) (lf 9298167937122211463254) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563297027211302) (lf 114358739402766) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013723795) (lf 3391859) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 13825114190) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 15234924564) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 7305604289999667413014) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241394701) (lf 16912449541) (lf 6241394701) (lf 6241394701)) (node (lf 102816351084699) (lf 9372062976718496792620) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106603545) (lf 1022420481854636088) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114357) (lf 108862389141536) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335443) (lf 3162391) (lf 120959030493246) (lf 1335443)) (node (lf 15637815465) (lf 1144027564110495822) (lf 15637815465) (lf 15637815465)) (node (lf 1026930679425286276) (lf 1035940071327039564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600517712) (lf 8117360102938608271372) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3211601) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 117659287601196) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 9371981942711529554020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757367775272) (lf 6936669407425293664276) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1252013892092182534) (lf 3441021) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002839869819446395028) (lf 125358687682646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432081) (lf 1022420479841370138) (lf 14027432081) (lf 14027432081)) (node (lf 16040911055) (lf 6936696432321592819738) (lf 16040911055) (lf 16040911055))) (node (node (lf 123156108083344) (lf 1026915281966759980) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930329) (lf 1022425980218163268) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 96768029491236) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 581639) (lf 3211559) (lf 122059079008326) (lf 581639)) (node (lf 6862972516324592599178) (lf 139646903238740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466157489704943750) (lf 9372081008709192351820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8302034753247350751392) (lf 118756651761676) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7600842263877932630150) (lf 3277145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 136351119769646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 1022424876948422668) (lf 1695823) (lf 1695823)) (node (lf 893003) (lf 8560009907512451268628) (lf 893003) (lf 893003))) (node (node (lf 5972959257) (lf 11678048302) (lf 5972959257) (lf 5972959257)) (node (lf 104465954029718) (lf 139653412798566) (lf 104465954029718) (lf 104465954029718)) (node (lf 51133264076821) (lf 1022435873407041568) (lf 51133264076821) (lf 51133264076821)) (node (lf 130857454665904) (lf 103364428267546) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 55528357437477) (lf 1135002772535476270) (lf 55528357437477) (lf 55528357437477)) (node (lf 1135011022429913260) (lf 9372062977818008420398) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122060556288154) (lf 14496325720) (lf 122060556288154) (lf 122060556288154)) (node (lf 14020088513050675347516) (lf 103365904662576) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3473717) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 1035951068658057312) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 1008923970718318676) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 8117315068041846112270) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11879456911) (lf 3457381) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945487) (lf 15234875406) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859755) (lf 7305757411287486660628) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 14362001415) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 8486421102795223040044) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610110882003) (lf 1022424878693253158) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 6936804522011184791584) (lf 1859763) (lf 1859763))) (node (node (lf 56628003282983) (lf 1144013270459334708) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228358177) (lf 8486511179185817124916) (lf 4228358177) (lf 4228358177)) (node (lf 16980353229) (lf 6124985642184786214924) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544365527102) (lf 114361557975096) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 8117540273311982485564) (lf 548899)) (node (lf 3825606697) (lf 1117004866834595916) (lf 3825606697) (lf 3825606697)) (node (lf 14161633475) (lf 8486529196882861523002) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621446862) (lf 7010483400919983849484) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 1144040757645852679) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663115) (lf 9371972927815693402198) (lf 1663115) (lf 1663115)) (node (lf 131407143297191) (lf 120955809267726) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 126457662455886) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632368042000) (lf 1022420479572934678) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1957999) (lf 87970996813846) (lf 1957999) (lf 1957999))) (node (node (lf 6241624085) (lf 17046683653) (lf 6241624085) (lf 6241624085)) (node (lf 846779546229620890) (lf 837765193840148526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332377) (lf 1022424880169648188) (lf 53332287332377) (lf 53332287332377)) (node (lf 1135043461982748852) (lf 114359947362336) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1089541) (lf 3293463) (lf 8191246189211708604484) (lf 1089541)) (node (lf 3959791659) (lf 123154228576340) (lf 3959791659) (lf 3959791659)) (node (lf 47834058006599) (lf 9298122895628379537484) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944727638820388896) (lf 7305757406889440149516) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 136350985551916) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 9372081023002843512934) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016103) (lf 8559982885914686996500) (lf 16712016103) (lf 16712016103))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 12416606375) (lf 139652339056726) (lf 12416606375) (lf 12416606375)) (node (lf 1728595) (lf 1022438072027676698) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 8117288053041151606810) (lf 16040714415) (lf 16040714415))) (node (node (lf 123156108083344) (lf 1144008872278605868) (lf 123156108083344) (lf 123156108083344)) (node (lf 499757) (lf 1116988373153251374) (lf 499757) (lf 499757)) (node (lf 1117012018962432152) (lf 1022438074980466758) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 103365099356196) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1630343) (lf 3457321) (lf 8191345275000580702288) (lf 1630343)) (node (lf 33538393350181) (lf 1026938371710943318) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 8265105228598277226574) (lf 5973286983) (lf 5973286983)) (node (lf 1013430876934635680) (lf 6493920524759159963662) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1140973581) (lf 3277151) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 112162266251316) (lf 11879702697) (lf 11879702697)) (node (lf 44535523106831) (lf 1022438071088152588) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 90169885884436) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 12483338298) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 8264925065921484406828) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 15235022880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958515) (lf 8117504225823265783834) (lf 958515) (lf 958515))) (node (node (lf 88255274378863047984037892) (lf 918833288956182580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551150149804) (lf 8265060178308352278580) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555767885) (lf 14764761180) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664395965) (lf 108863462883376) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1384581) (lf 3391803) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 1144037459715145824) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1135024762163740756) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 8117360104038119899150) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14026940557) (lf 3424615) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491847) (lf 1022407285298987028) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389501029) (lf 104463537258516) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093911067) (lf 15033171975) (lf 4093911067) (lf 4093911067)) (node (lf 94905178124558541550665770) (lf 1008900880974118956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 7305757417884556427296) (lf 8389599349) (lf 8389599349))) (node (node (lf 10847144904496058220550) (lf 1008908580038639674) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4094107697) (lf 9371981916323250487348) (lf 4094107697) (lf 4094107697)) (node (lf 53332690001999) (lf 7305577262904345001996) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114579134) (lf 122058139484216) (lf 17114579134) (lf 17114579134))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 122058407919676) (lf 1335429)) (node (lf 11342766245) (lf 1144026464464650316) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 7896134317226884448332) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051105) (lf 7969714092754625363980) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 11476885643) (lf 3342663) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1144052852743716988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 8486529217773582450784) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071983720075411622) (lf 6936651393026784149524) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5704687637) (lf 3449251) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025301) (lf 14362001492) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 1022438071759241238) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 7969840199041750106134) (lf 8523735119) (lf 8523735119))) (node (node (lf 10478164998019837231116) (lf 783720902088310828) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4094124077) (lf 7600977388355065577518) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297584074776) (lf 1022438074309378108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 8191345248612301635616) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3391773) (lf 114362363281476) (lf 565253)) (node (lf 11611234467) (lf 125353386082388) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 9150593979034708475980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 8117423153333391573004) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 43433863553039) (lf 3490133) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1022401787203895308) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241481) (lf 6493974571253223391252) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3473791) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 138553498501216) (lf 12416508055) (lf 12416508055)) (node (lf 1761491) (lf 1022407286104293408) (lf 1761491) (lf 1761491)) (node (lf 15906709713) (lf 91269800181786) (lf 15906709713) (lf 15906709713))) (node (node (lf 11208532131) (lf 918829990421299246) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 8412724199592309817390) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087307) (lf 1022435876628267088) (lf 14967087307) (lf 14967087307)) (node (lf 136905573990584) (lf 8117360117232259432486) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 598021) (lf 3440941) (lf 120960775323736) (lf 598021)) (node (lf 90671650296583557193433100) (lf 1117010364258517078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 8412724217184495861838) (lf 7047028805) (lf 7047028805)) (node (lf 1876195) (lf 82472901722126) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3408225) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232104501263) (lf 1022399588314824718) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958125) (lf 7010555462912068419604) (lf 1958125) (lf 1958125))) (node (node (lf 14563877013) (lf 13825064965) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8264952087519248678956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1761367) (lf 1022420480512458788) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 122056126218266) (lf 1007667) (lf 1007667))) (node (node (lf 125905692598437) (lf 1008905281503756340) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 9371873829932193398836) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 15571116136) (lf 6510321741) (lf 6510321741)) (node (lf 139104597278908) (lf 122057602613296) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1646737) (lf 3522875) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 1117018059967332359) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996995) (lf 1144037459110920276) (lf 5167996995) (lf 5167996995)) (node (lf 9003074085041039229092) (lf 8117423154432903200782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 13690896460) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 1022420479438716948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389500973) (lf 8191246162823429537812) (lf 8389500973) (lf 8389500973))) (node (node (lf 6241345557) (lf 15435874309) (lf 6241345557) (lf 6241345557)) (node (lf 105016045559987) (lf 9371909854331165917228) (lf 105016045559987) (lf 105016045559987)) (node (lf 999917878962176198) (lf 1022424879364341808) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389566565) (lf 8191201133424225517600) (lf 8389566565) (lf 8389566565))) (node (node (lf 11745419427) (lf 1144016568860000314) (lf 11745419427) (lf 11745419427)) (node (lf 1441185969646010416) (lf 8412634134196832010298) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1576312652513853518) (lf 81373255860236) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3227907) (lf 7674701321951836094524) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7969885255928744820796) (lf 155653)) (node (lf 2751782949) (lf 963882479369502796) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 1144016568389894202) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 7010456379322219577356) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1144039658134208519) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1144052852273938516) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 107761669537806) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 136353133035596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1022438071625023508) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 120956211920916) (lf 1941677) (lf 1941677))) (node (node (lf 4093911061) (lf 16644087928) (lf 4093911061) (lf 4093911061)) (node (lf 105015911276715) (lf 9371972904725949218860) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 1022439173015715888) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 7674737335355692335136) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204363) (lf 3195157) (lf 8117504245614475083838) (lf 1204363)) (node (lf 12416524453) (lf 1026933973664432206) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 963882476215369804) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 8117315066942334484492) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5167521805) (lf 3490125) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155303) (lf 112161729380396) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 9372063005305799114848) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500754985) (lf 5903651739295679725588) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 98966046916740) (lf 3375485) (lf 98966046916740) (lf 98966046916740)) (node (lf 6936804533563976614036) (lf 16912449620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1022407285701640218) (lf 14027432137) (lf 14027432137)) (node (lf 1958095) (lf 122055857782806) (lf 1958095) (lf 1958095))) (node (node (lf 794657) (lf 94566926155820) (lf 794657) (lf 794657)) (node (lf 68723570860085) (lf 9298077843139431333934) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043081) (lf 1022431477373730878) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 6936768495413189017636) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 122887) (lf 3195173) (lf 118760544075846) (lf 122887)) (node (lf 11745452171) (lf 136348502523988) (lf 11745452171) (lf 11745452171)) (node (lf 8486430125394151096454) (lf 9298194953222417596492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890896033) (lf 8191246158425383026700) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113811198697611) (lf 3473751) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719401) (lf 123156980039726) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 1022418279878557708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 7305631310497920057364) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3825410069) (lf 11543814188) (lf 3825410069) (lf 3825410069)) (node (lf 104465954128038) (lf 139653278580836) (lf 104465954128038) (lf 104465954128038)) (node (lf 48933972369477) (lf 1022424878290599968) (lf 48933972369477) (lf 48933972369477)) (node (lf 130857723297968) (lf 7305757414586021543962) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1351717) (lf 1026916381478387758) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 9150620984139798331438) (lf 139100906021037) (lf 139100906021037)) (node (lf 14966939803) (lf 1022438076188426328) (lf 14966939803) (lf 14966939803)) (node (lf 1007675) (lf 8191291208715307974694) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3309873) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1026943867054456837) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 9371981930616901648462) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 8191075022739054264334) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219409) (lf 3375461) (lf 5436219409) (lf 5436219409)) (node (lf 1482931) (lf 112162668904506) (lf 1482931) (lf 1482931)) (node (lf 114912858300559) (lf 1022435872199081998) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958091) (lf 8117396136133673811988) (lf 1958091) (lf 1958091))) (node (node (lf 1269787) (lf 1089620) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9297996777246626889772) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 15235055652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 8412526040113556504708) (lf 1116991671687872519) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 8265105214304626065460) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 78074720927756) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 8117450199120411656248) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 7969930291925018607676) (lf 286731)) (node (lf 3288670245) (lf 1035940073407561804) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 17114587351) (lf 84671790792716) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1135033558995271782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695947) (lf 9371954913417183887446) (lf 1695947) (lf 1695947)) (node (lf 131407277777095) (lf 8117540248023215046670) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 117661569302606) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553310987325458780586000) (lf 1022405086409916438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 84672461881366) (lf 16980484301) (lf 16980484301))) (node (node (lf 6241624097) (lf 16912523388) (lf 6241624097) (lf 6241624097)) (node (lf 855787295844221098) (lf 9372080991117006307372) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 7969930276531855818784) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597587) (lf 3211543) (lf 122058542137406) (lf 1597587)) (node (lf 15637881001) (lf 117653516222469) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878448541828) (lf 1117004865827668044) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738600517664) (lf 96766418878476) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 123156845821996) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301387) (lf 9372063007504822370404) (lf 121510062301387) (lf 121510062301387)) (node (lf 13282196222757233557544) (lf 7010456383720266088468) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10256777027746147745798) (lf 3473789) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857884217955877012) (lf 126458199326806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 1022425977399590938) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 15033704600) (lf 1035922481221517356) (lf 15033704600) (lf 15033704600)) (node (lf 4094074925) (lf 8412643134799017001006) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570696) (lf 15235317828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496542763149099064) (lf 6936804524210208047140) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1171591) (lf 3227943) (lf 8117540284307098763344) (lf 1171591)) (node (lf 1417261) (lf 139647037456468) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 963883575726997582) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764448) (lf 120955675049996) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 927837190414786694) (lf 3293529) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526761) (lf 138550143057966) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784587) (lf 1022425976460066828) (lf 52232238784587) (lf 52232238784587)) (node (lf 892971) (lf 87970862596116) (lf 892971) (lf 892971))) (node (node (lf 5973155865) (lf 12080021509) (lf 5973155865) (lf 5973155865)) (node (lf 104465551376534) (lf 138555109113976) (lf 104465551376534) (lf 104465551376534)) (node (lf 48933972254741) (lf 1022438072430329888) (lf 48933972254741) (lf 48933972254741)) (node (lf 129757943038128) (lf 104463939911706) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 55528894308389) (lf 1144009971790233646) (lf 55528894308389) (lf 55528894308389)) (node (lf 138551150198964) (lf 9372080992216517935150) (lf 138551150198964) (lf 138551150198964)) (node (lf 120960373571738) (lf 15235481688) (lf 120960373571738) (lf 120960373571738)) (node (lf 14020088513050675216444) (lf 8117423173124600873008) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1646727) (lf 3522869) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 1117015861816655968) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1026938369496236116) (lf 14564270277) (lf 14564270277)) (node (lf 107598678058756990325784612) (lf 91268994875406) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14026940559) (lf 3506533) (lf 14026940559) (lf 14026940559)) (node (lf 1532083) (lf 123157785346106) (lf 1532083) (lf 1532083)) (node (lf 131405666967695) (lf 1022399588717477908) (lf 131405666967695) (lf 131405666967695)) (node (lf 1663147) (lf 7969840197942238478356) (lf 1663147) (lf 1663147))) (node (node (lf 102264984453258) (lf 14362402902) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9298077842039919706156) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 1022425978204897318) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 101165807632416) (lf 1728691) (lf 1728691))) (node (node (lf 56628003266595) (lf 918836587491065914) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228325425) (lf 9298167918430513791028) (lf 4228325425) (lf 4228325425)) (node (lf 139103322218701) (lf 6493920523659648335884) (lf 139103322218701) (lf 139103322218701)) (node (lf 115457101795695841518534718) (lf 8117540271112959230008) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8191327249606954909756) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 1135019264605519877) (lf 7046832169) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3227975) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1144040758250029158) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 9298194958719975735382) (lf 1679437) (lf 1679437)) (node (lf 1071984270166999238) (lf 122055320911886) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 136353267253326) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573325) (lf 1022425977131155478) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 96767089967126) (lf 8523735143) (lf 8523735143))) (node (node (lf 6241624077) (lf 17046741118) (lf 6241624077) (lf 6241624077)) (node (lf 855786745484361882) (lf 8264979110216524578862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 1022425979681292348) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523817079) (lf 8117540257918819696672) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 106501) (lf 3326231) (lf 108864805060676) (lf 106501)) (node (lf 3959808043) (lf 123154362794068) (lf 3959808043) (lf 3959808043)) (node (lf 56630687948871) (lf 9371909871923351961676) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025212121) (lf 7969840193544191967244) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 138550008840236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 84672327663636) (lf 15638257865) (lf 15638257865))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 12416606359) (lf 125359358771296) (lf 12416606359) (lf 12416606359)) (node (lf 5839167571) (lf 1022439171539320858) (lf 5839167571) (lf 5839167571)) (node (lf 16040927441) (lf 8560009910810986151962) (lf 16040927441) (lf 16040927441))) (node (node (lf 2617548835) (lf 1144008872412823596) (lf 2617548835) (lf 2617548835)) (node (lf 8389107757) (lf 1144009971320127534) (lf 8389107757) (lf 8389107757)) (node (lf 9150593986187843141784) (lf 1022439174492110918) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 8117423166527531106340) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 139271) (lf 3244331) (lf 120960238452816) (lf 139271)) (node (lf 26941055082509) (lf 1026938371845161046) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 8412679181188222074958) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 8117234003248553295886) (lf 827491) (lf 827491))) (node (node (lf 2214731791) (lf 3318163) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 113261777895476) (lf 11879702673) (lf 11879702673)) (node (lf 52232238784527) (lf 1022439170599796748) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 6494001592850987663380) (lf 811051) (lf 811051))) (node (node (lf 14563877015) (lf 12483354682) (lf 14563877015) (lf 14563877015)) (node (lf 8120639541) (lf 8412499018511429255212) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 1022408385884373028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 114359544709146) (lf 974947) (lf 974947))) (node (node (lf 99517413499043) (lf 98964972666932) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 8486421107193269551156) (lf 1564735) (lf 1564735)) (node (lf 68725987057749) (lf 15235514460) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104127525053) (lf 114361021104176) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1646725) (lf 3440955) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 1035953267547095140) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 1026943867054456916) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 96766553096206) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (node (lf 122609439662223) (lf 1022408384810631188) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 8117450179329202356244) (lf 7315693645) (lf 7315693645))) (node (node (lf 6241394715) (lf 15033491552) (lf 6241394715) (lf 6241394715)) (node (lf 94905178124558541550665754) (lf 1144008871808499756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 15235072038) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 7674692299359418548256) (lf 8121131109) (lf 8121131109))) (node (node (lf 10847144907794660253702) (lf 1026922978548154426) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4094107681) (lf 9372062981116543303732) (lf 4094107681) (lf 4094107681)) (node (lf 69825498701911) (lf 7969660049559096819724) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203706269886) (lf 127555697705016) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 127555966140476) (lf 1597573)) (node (lf 11879653543) (lf 1144026464598868044) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 8265069198701746569292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 8117288045344570212364) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624369291) (lf 3375437) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1144052852877934716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 9298185957018279116896) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 7305586274501646270484) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3473785) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 15033172052) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206735) (lf 1022439171270885398) (lf 15101206735) (lf 15101206735)) (node (lf 8523735087) (lf 8117414151631694954518) (lf 8523735087) (lf 8523735087))) (node (node (lf 10478164998020239884300) (lf 810742499852582956) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 499771) (lf 8265060175009817395246) (lf 499771) (lf 499771)) (node (lf 103972048137830297449857048) (lf 1044959920737026108) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800663) (lf 120957017227296) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3440925) (lf 118760409858116) (lf 1155205)) (node (lf 12550774955) (lf 126452763508820) (lf 12550774955) (lf 12550774955)) (node (lf 118211393151171) (lf 9298167931624653324364) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179297) (lf 104463000387596) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9961448974183116652550) (lf 3539285) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 1022405085738827788) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241449) (lf 6789122476433113088020) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214797335) (lf 3506559) (lf 2214797335) (lf 2214797335)) (node (lf 12819259559) (lf 139653010145376) (lf 12819259559) (lf 12819259559)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 15906709681) (lf 8117360110635189665818) (lf 15906709681) (lf 15906709681))) (node (node (lf 11476967587) (lf 95663149137925) (lf 11476967587) (lf 11476967587)) (node (lf 8389107765) (lf 9150593962542034059310) (lf 8389107765) (lf 8389107765)) (node (lf 14967087259) (lf 1022438075651555408) (lf 14967087259) (lf 14967087259)) (node (lf 1121530463204868280) (lf 96768163708966) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 204817) (lf 3457325) (lf 122060286967896) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1117010364392734806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 9150611994532729618510) (lf 5973352521) (lf 5973352521)) (node (lf 1892579) (lf 8117261024846317568014) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1022405085873045518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941731) (lf 8117360107336654782484) (lf 1941731) (lf 1941731))) (node (node (lf 12416458905) (lf 13825515598) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 9297969755648862617644) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 1022421580024102948) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 6789140497428692369440) (lf 811059) (lf 811059))) (node (node (lf 125906229502117) (lf 1026919680013271092) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705583) (lf 1008905279020630068) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402717) (lf 5903597691702104670220) (lf 8389402717) (lf 8389402717)) (node (lf 139104060407996) (lf 127555160834096) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1384601) (lf 3350935) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 1135032459349426276) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 1135032458745249876) (lf 5167996939) (lf 5167996939)) (node (lf 8707908163813707907236) (lf 104463134605326) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 1022424877485293588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 108861583835156) (lf 7315497005) (lf 7315497005))) (node (node (lf 4093861901) (lf 15436128358) (lf 4093861901) (lf 4093861901)) (node (lf 105016045559979) (lf 8412724198492798189612) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917878962176150) (lf 1022425978875985968) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 15503515811) (lf 1144016568994218042) (lf 15503515811) (lf 15503515811)) (node (lf 1441185969646010400) (lf 9371864826031473524794) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 12913288357932668993614) (lf 82472767504396) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3326211) (lf 7969849227131725791292) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8117459208518689669180) (lf 286725)) (node (lf 3288670247) (lf 963882479503720524) (lf 3288670247) (lf 3288670247)) (node (lf 97322144410151951708749891) (lf 8265105217603160948794) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862871) (lf 7969687071156861091852) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1812045835) (lf 3359043) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1144039658738401380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 8412724221582542372950) (lf 1679563) (lf 1679563)) (node (lf 108203214782563847118798886) (lf 8117459183229922230286) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 138552156323916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412365) (lf 1022439171136667668) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 122055723565076) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241394709) (lf 16643981319) (lf 6241394709) (lf 6241394709)) (node (lf 105015911276699) (lf 9150620983040286703660) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348821) (lf 1044959919931719728) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980582645) (lf 8117459193125526880288) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335435) (lf 3227925) (lf 114361960628286) (lf 1335435)) (node (lf 15637749925) (lf 1035941172919189582) (lf 15637749925) (lf 15637749925)) (node (lf 918844288368394372) (lf 1008918473160163404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555735073) (lf 91268860657676) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5167751181) (lf 3457359) (lf 5167751181) (lf 5167751181)) (node (lf 97318524477583) (lf 113261241024556) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9372081019704308629600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738633) (lf 6125012668180596998164) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 98966248267908) (lf 3391869) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424759972) (lf 17046683732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1022413882771505178) (lf 15101206733) (lf 15101206733)) (node (lf 1958063) (lf 6125039693076896153626) (lf 1958063) (lf 1958063))) (node (node (lf 6509830169) (lf 1008900883457245228) (lf 6509830169) (lf 6509830169)) (node (lf 4094124077) (lf 9371864819434403758126) (lf 4094124077) (lf 4094124077)) (node (lf 136903762043033) (lf 1044959920871243838) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 7010555471708161441828) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 188423) (lf 3227941) (lf 8191345269503022563398) (lf 188423)) (node (lf 12550758563) (lf 138547391594580) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 9371981929517390020684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622460577) (lf 8117504218126684389388) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3178841) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719377) (lf 125356003328046) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 1022420478901846028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 7969714097152671875092) (lf 909421) (lf 909421))) (node (node (lf 5972893717) (lf 11543830572) (lf 5972893717) (lf 5972893717)) (node (lf 104465954128022) (lf 136354877866086) (lf 104465954128022) (lf 104465954128022)) (node (lf 48933972369429) (lf 1022425977802244128) (lf 48933972369429) (lf 48933972369429)) (node (lf 1071986469257216176) (lf 7969840201240773361690) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 55528357404707) (lf 1035923580733145134) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100905971885) (lf 9298194936729743179822) (lf 139100905971885) (lf 139100905971885)) (node (lf 122060556353738) (lf 1022439175700070488) (lf 122060556353738) (lf 122060556353738)) (node (lf 2072701) (lf 8117396151526836600880) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187975) (lf 3375413) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 1026943867054456839) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 9372062995410194464846) (lf 14564270279) (lf 14564270279)) (node (lf 59930162274341) (lf 87970459942926) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9731956877) (lf 3391845) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 113262180548666) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945543) (lf 1022439170734014478) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958059) (lf 101165002326036) (lf 1958059) (lf 1958059))) (node (node (lf 1270046982567772170) (lf 1106004) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614280873) (lf 9371783753541599313964) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038939215151126) (lf 1022413883576811558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 8117360113933724549152) (lf 2007219) (lf 2007219))) (node (node (lf 8412526040113757855876) (lf 1135006071070359604) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044462) (lf 9371909858729212428340) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305037) (lf 5682263784414951669772) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 107764488110136) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 8191291220809935880252) (lf 548875)) (node (lf 3825541157) (lf 1035940073541779532) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 9298167921729048674362) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 6125039685380314759180) (lf 17114587343) (lf 17114587343))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 1144040757645852677) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 8486529212276024311894) (lf 13893197963) (lf 13893197963)) (node (lf 131407277777063) (lf 118756785979406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 123159127523406) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396576851988690042896) (lf 1022407285433204758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484269) (lf 7305631311597431685142) (lf 16980484269) (lf 16980484269))) (node (node (lf 4093812749) (lf 16912449543) (lf 4093812749) (lf 4093812749)) (node (lf 855787295844221082) (lf 8264952088618760306734) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426882073) (lf 1044959920468590648) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549813) (lf 8117504229121800667168) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597603) (lf 3227927) (lf 127556100358206) (lf 1597603)) (node (lf 1400875) (lf 117656670355540) (lf 1400875) (lf 1400875)) (node (lf 1026932878649892996) (lf 1144026463994544204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600452128) (lf 101164465455116) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 774698310208405636) (lf 3260753) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904807) (lf 125355869110316) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 9372081021903331885156) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 7969687075554907602964) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268893331) (lf 3506557) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424645268) (lf 136353804124246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206673) (lf 1022431474957811738) (lf 15101206673) (lf 15101206673)) (node (lf 17114718415) (lf 7231844337501482516506) (lf 17114718415) (lf 17114718415))) (node (node (lf 15033704592) (lf 1116987274514333740) (lf 15033704592) (lf 15033704592)) (node (lf 499765) (lf 9150512897748741242926) (lf 499765) (lf 499765)) (node (lf 1008925627905540248) (lf 1022431477910601798) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 8117396144929766834212) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1237127) (lf 3260711) (lf 8191327260602071187536) (lf 1237127)) (node (lf 26941055131685) (lf 1008923973201428566) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 1008919572671791182) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714698912) (lf 122055186694156) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 927837190347636870) (lf 3162463) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524526737) (lf 139649654702126) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523139599) (lf 1022431474018287628) (lf 44535523139599) (lf 44535523139599)) (node (lf 909411) (lf 7231862348601457147924) (lf 909411) (lf 909411))) (node (node (lf 10268893333) (lf 12080685108) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 1022439171941974048) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 8117450182627737239578) (lf 974965) (lf 974965))) (node (node (lf 55528894341157) (lf 1144009971924451374) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198956) (lf 8264979113515059462196) (lf 138551150198956) (lf 138551150198956)) (node (lf 122059885199514) (lf 1022439175968505948) (lf 122059885199514) (lf 122059885199514)) (node (lf 14020088513050138345532) (lf 104465416306736) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1187973) (lf 3309881) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 1135030260460388448) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012101) (lf 1035945568885194836) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 6936768483318561112078) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715085) (lf 3359079) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 125356808634426) (lf 1466531) (lf 1466531)) (node (lf 122609439695047) (lf 1022401787740766228) (lf 122609439695047) (lf 122609439695047)) (node (lf 1071986468854513834) (lf 8117414150532183326740) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 2214813717) (lf 15033171973) (lf 2214813717) (lf 2214813717)) (node (lf 34638710399003) (lf 9371864818334892130348) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 134155586912434) (lf 7010609512704666730528) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10846892702916925472774) (lf 927843786745823290) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4228325409) (lf 9371954894725486215220) (lf 4228325409) (lf 4228325409)) (node (lf 138553499295948) (lf 6936642381429482881036) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114710238) (lf 118759604551736) (lf 17114710238) (lf 17114710238))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 118759872987196) (lf 1138821)) (node (lf 7046897705) (lf 1135019265209892940) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 53332690051161) (lf 7305631306099873546252) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 1135043454465704056) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458688581) (lf 9371981935014948159574) (lf 51132458688581) (lf 51132458688581)) (node (lf 1071984270166999206) (lf 127552879132686) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 46730922074131) (lf 3408249) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 138552290541646) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 1022431474689376278) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 101165136543766) (lf 7449927759) (lf 7449927759))) (node (node (lf 10478164998020239933460) (lf 17046683655) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1548349) (lf 8412553062806469427246) (lf 1548349) (lf 1548349)) (node (lf 66526426865689) (lf 1022431477239513148) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147495) (lf 8191327234213792120864) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 172037) (lf 3162395) (lf 8117504248913009967172) (lf 172037)) (node (lf 90067113590792198824411146) (lf 125351037140997) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 8412724216084984234060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212113) (lf 8117414146134136815628) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 139649520484396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 1022398488668962828) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257833) (lf 6051252713483388846100) (lf 15638257833) (lf 15638257833))) (node (node (lf 963853893275631750) (lf 3408255) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819308711) (lf 126458870415456) (lf 12819308711) (lf 12819308711)) (node (lf 5704933443) (lf 1044959918455324698) (lf 5704933443) (lf 5704933443)) (node (lf 16040927409) (lf 87971265249306) (lf 16040927409) (lf 16040927409))) (node (node (lf 2885984291) (lf 810743599364210734) (lf 2885984291) (lf 2885984291)) (node (lf 1024061) (lf 8265105211006091182126) (lf 1024061) (lf 1024061)) (node (lf 1117015867454455960) (lf 1044959921408114758) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905574121688) (lf 108862657576996) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 204805) (lf 3375405) (lf 122059750096976) (lf 204805)) (node (lf 33538393350157) (lf 1035945570965700694) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 9150548944137946316878) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 81373390077966) (lf 843875) (lf 843875))) (node (node (lf 3288473615) (lf 3342687) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 12080283700) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534087) (lf 1044959917515800588) (lf 52232104534087) (lf 52232104534087)) (node (lf 614443) (lf 8117315071340380995604) (lf 614443) (lf 614443))) (node (node (lf 10805780629) (lf 13691297868) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 9371729710346070769708) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726246480931749908) (lf 1022413883442593828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 118757591285786) (lf 974931) (lf 974931))) (node (node (lf 125905692565667) (lf 98961684070407) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 6510321749) (lf 1044959923018727518) (lf 6510321749) (lf 6510321749)) (node (lf 139104597410012) (lf 118759067680816) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1253521) (lf 3473723) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1035953267681312868) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1035951066443415636) (lf 1663051) (lf 1663051)) (node (lf 134705543946405) (lf 101164599672846) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14027071633) (lf 3228009) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 139650460008506) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 1022413882368851988) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693613) (lf 107762072190996) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111373) (lf 15301910628) (lf 1812111373) (lf 1812111373)) (node (lf 94905178124558541550600218) (lf 8265105209906579554348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 1022418282294476848) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 7969840204539308245024) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745435815) (lf 1116994971095728186) (lf 11745435815) (lf 11745435815)) (node (lf 4094042145) (lf 9372080995515052818484) (lf 4094042145) (lf 4094042145)) (node (lf 69825498701903) (lf 8117234002149041668108) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 7231979464182001549372) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 8117450202418946539582) (lf 1138823)) (node (lf 12416524455) (lf 113255335444485) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 8486430127586663841868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 8560009903114404757516) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 95669054717996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 9371972933313251541088) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755045) (lf 7969669061156398088212) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810731505810817156) (lf 3506553) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 15301640276) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085573265) (lf 1044959918186889238) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 8191201127926667378710) (lf 7449731119) (lf 7449731119))) (node (node (lf 1318945) (lf 837764097616855084) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 8412634127599762243630) (lf 8389107771) (lf 8389107771)) (node (lf 123709622509769) (lf 12617277500) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 122056528871456) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3473693) (lf 120959433146436) (lf 1220741)) (node (lf 11611234443) (lf 126452897726548) (lf 11611234443) (lf 11611234443)) (node (lf 127007486173379) (lf 9371954907919625748556) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025113761) (lf 8117450174931155845132) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9961593089371192508422) (lf 3359063) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 113261375242286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1022407284762116108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 6936696429023057936404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3825410071) (lf 3539327) (lf 3825410071) (lf 3825410071)) (node (lf 12819259543) (lf 126459138850916) (lf 12819259543) (lf 12819259543)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 96767358402586) (lf 15906513073) (lf 15906513073))) (node (node (lf 12013838499) (lf 95666437783598) (lf 12013838499) (lf 12013838499)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 14832787611) (lf 1022439175163199568) (lf 14832787611) (lf 14832787611)) (node (lf 136904768684216) (lf 101166210285606) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 335889) (lf 3522861) (lf 122060555403356) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1135024762163740677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 9371972923417646891086) (lf 7047094345) (lf 7047094345)) (node (lf 1859779) (lf 84671925010446) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3473761) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1022413881966198798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941707) (lf 96766955749396) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 13825064967) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 52232775720983) (lf 1022424878559035428) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 6936714450018637217824) (lf 679987) (lf 679987))) (node (node (lf 6641602578041397330052) (lf 1026919677798285319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 1026919677798547508) (lf 12819325103) (lf 12819325103)) (node (lf 68725718556749) (lf 6936615359831718608908) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139544861982818492) (lf 103366441533496) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1646745) (lf 3375425) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 1135032459483644004) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214723) (lf 1135033558256894036) (lf 5302214723) (lf 5302214723)) (node (lf 9003074083391570215076) (lf 7305793436785970806798) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 1022425976996937748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941733) (lf 8117504222524730900500) (lf 1941733) (lf 1941733))) (node (node (lf 6241345549) (lf 15435874311) (lf 6241345549) (lf 6241345549)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 1022431476434206768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 8191210140623480274976) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503581351) (lf 112155823800325) (lf 15503581351) (lf 15503581351)) (node (lf 1441185969645944864) (lf 8412643141396086767674) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101321431) (lf 5903651734897633214476) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 8191210156016643063868) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 8191246184813662093372) (lf 548869)) (node (lf 3825541159) (lf 1008918475777507404) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 8412679170193105797178) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 8117261023746805940236) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 2885787659) (lf 3195205) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 1117019160351539302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 8486511197877514797142) (lf 13758980235) (lf 13758980235)) (node (lf 108203214755541699262988326) (lf 108861181181966) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 139651667968076) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 1044959918052671508) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 127553281785876) (lf 15906676941) (lf 15906676941))) (node (node (lf 4093911053) (lf 16644104312) (lf 4093911053) (lf 4093911053)) (node (lf 105015911211163) (lf 9371981911925203976236) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 15235153968) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 8191246169420499304480) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597579) (lf 3277077) (lf 118760007204926) (lf 1597579)) (node (lf 12416589993) (lf 1117005966212005966) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 6936768482219049484300) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 11543412780) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 9298194966416557129828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738601) (lf 6493947549655459119124) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1022418280818081818) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 6493974574551758274586) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805772432) (lf 1008900883591462956) (lf 10805772432) (lf 10805772432)) (node (lf 68723570860077) (lf 927837186387722286) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930377) (lf 15235268670) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 8117360116132747804708) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 319495) (lf 3162407) (lf 120959567364166) (lf 319495)) (node (lf 12550758539) (lf 139646433132549) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 9372062994310682837068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013431976714764496) (lf 114358605185036) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927820697673220230) (lf 3227993) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288702993) (lf 126455514972206) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1022421578413490188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893027) (lf 8117288049742616723476) (lf 893027) (lf 893027))) (node (node (lf 3825475609) (lf 11678031918) (lf 3825475609) (lf 3825475609)) (node (lf 101167016493206) (lf 138553901154406) (lf 101167016493206) (lf 101167016493206)) (node (lf 51133264076869) (lf 1022431475360464928) (lf 51133264076869) (lf 51133264076869)) (node (lf 130857723101360) (lf 8117414153830718210074) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 55528894275619) (lf 1116988374025961518) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916332548268) (lf 9371981913024715604014) (lf 103916332548268) (lf 103916332548268)) (node (lf 122060556353690) (lf 1044959922616074328) (lf 122060556353690) (lf 122060556353690)) (node (lf 14020088513050675347548) (lf 101166881374256) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253511) (lf 3424565) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1026943869403299936) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 9372081009808703979598) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 90169483231246) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715087) (lf 3424613) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 12482936890) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 1044959917650018318) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 7010609506107596963860) (lf 1859787) (lf 1859787))) (node (node (lf 12550627475) (lf 14362386518) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280857) (lf 8265060173910305767468) (lf 136901614280857) (lf 136901614280857)) (node (lf 103367511405016791359471638) (lf 1022418281623388198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 96767761055776) (lf 1859795) (lf 1859795))) (node (node (lf 1368103) (lf 1144013270325116980) (lf 1368103) (lf 1368103)) (node (lf 4228358201) (lf 8412724202890844700724) (lf 4228358201) (lf 4228358201)) (node (lf 16980386013) (lf 5903624713299868942348) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 108863999754296) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 114361826410556) (lf 286739)) (node (lf 7046766629) (lf 1117004866700378188) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 6936696424625011425292) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 1144040758115811430) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663171) (lf 9298185951520720978006) (lf 1663171) (lf 1663171)) (node (lf 128108608413863) (lf 8191345238716696985614) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161240211) (lf 3506547) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 125358150811726) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502259728) (lf 1022413882503069718) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906480301) (lf 7969714098252183502870) (lf 15906480301) (lf 15906480301))) (node (node (lf 6241296397) (lf 16912539772) (lf 6241296397) (lf 6241296397)) (node (lf 855787295844155546) (lf 9371756733043346669614) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 15235219512) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 8191291205416773091360) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 3277079) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 117656804573268) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8486466156383682871372) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 7010609501709550452748) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918813498284261508) (lf 3342673) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 126455380754476) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 9372063008604333998182) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835916005) (lf 8117261028144852451348) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 118207768879251) (lf 3539325) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308723) (lf 138552827412566) (lf 12819308723) (lf 12819308723)) (node (lf 8265082710607389065360) (lf 1022435873004388378) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718383) (lf 7969714100451206758426) (lf 17114718383) (lf 17114718383))) (node (node (lf 123156108083344) (lf 1135001673023848492) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 1117015867454570648) (lf 1022435875957178438) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 101166076067876) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1368199) (lf 3309863) (lf 118761215164496) (lf 1368199)) (node (lf 24741897609229) (lf 1008923973335646294) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 1144027563506171982) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976446263456) (lf 127552744914956) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 102266661453876) (lf 11879702701) (lf 11879702701)) (node (lf 52232238784583) (lf 1022435872064864268) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 8117306064141126238228) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 12080701492) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 139654889193596) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632900) (lf 1044959918857977888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 8117459189826991996954) (lf 958547) (lf 958547))) (node (node (lf 88253503491431971867082756) (lf 837768495663366196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 9297996781644673400884) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810525) (lf 1044959922884509788) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 107763951239216) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1253509) (lf 3359035) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1144037459580928096) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564335817) (lf 1117010363385823316) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644037) (lf 7674638246268285353998) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11879456909) (lf 3408231) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 126456320278586) (lf 1466515) (lf 1466515)) (node (lf 113813078204559) (lf 1022405086275698708) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 103364025614356) (lf 1941613) (lf 1941613))) (node (node (lf 2214813709) (lf 15033475168) (lf 2214813709) (lf 2214813709)) (node (lf 34638576115755) (lf 9371873825534146887724) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610110881943) (lf 1022438072832983078) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7231970441589584003104) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 102263507550266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228259873) (lf 9371972909123995729972) (lf 4228259873) (lf 4228259873)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 17114710206) (lf 120958627840056) (lf 17114710206) (lf 17114710206))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 120958896275516) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 1135019264605519879) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 55531042021443) (lf 927853679062138956) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051153) (lf 7674566187574735667212) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1144050653720461432) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 9372081014206750490710) (lf 42336231399437) (lf 42336231399437)) (node (lf 1044962122311188646) (lf 5903633724897170210836) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5704458261) (lf 3424633) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025317) (lf 139651802185806) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085573321) (lf 1022435872735952918) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 7305757412386998288406) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478164998020239933452) (lf 17046757502) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 4094124085) (lf 9297996778346138517550) (lf 4094124085) (lf 4094124085)) (node (lf 103971162662587912732344344) (lf 1022435875286089788) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147479) (lf 118757993938976) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 303109) (lf 3195163) (lf 8191291225207982391364) (lf 303109)) (node (lf 11745468587) (lf 125353251864660) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 8486511192379956658252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212065) (lf 103363488743436) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 98967723868206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 1022399588180606988) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016101) (lf 6125039689778361270292) (lf 16712016101) (lf 16712016101))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 12819308695) (lf 136354475212896) (lf 12819308695) (lf 12819308695)) (node (lf 5704933395) (lf 15234973722) (lf 5704933395) (lf 5704933395)) (node (lf 16040730801) (lf 8117315074638915878938) (lf 16040730801) (lf 16040730801))) (node (node (lf 3422871587) (lf 837765197128482862) (lf 3422871587) (lf 3422871587)) (node (lf 4094074925) (lf 9298122879135705120814) (lf 4094074925) (lf 4094074925)) (node (lf 14967087315) (lf 15235334214) (lf 14967087315) (lf 14967087315)) (node (lf 136905574121656) (lf 120957285662756) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 335877) (lf 3391789) (lf 8191345279398627213400) (lf 335877)) (node (lf 33538124849165) (lf 1035945571099918422) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 8117243010447808053262) (lf 811075) (lf 811075))) (node (node (lf 5435957263) (lf 3375457) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 117659824472116) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534031) (lf 15234859020) (lf 52232104534031) (lf 52232104534031)) (node (lf 109412288176133264657432618) (lf 91269397528596) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416393365) (lf 13691314252) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 1022418281489170468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 120956614574106) (lf 974899) (lf 974899))) (node (node (lf 99517413531813) (lf 963869285229969460) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 8265069185507607035956) (lf 8523341883) (lf 8523341883)) (node (lf 68725987057741) (lf 15235530846) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104597409980) (lf 120958090969136) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1384593) (lf 3506491) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1117018060839911524) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1117015860944044116) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 103363622961166) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14027202705) (lf 3309929) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 113263388508236) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 1022418280415428628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 8117459186528457113620) (lf 8389501005) (lf 8389501005))) (node (node (lf 4093861909) (lf 15301927012) (lf 4093861909) (lf 4093861909)) (node (lf 94905178115550791936065562) (lf 9298122878036193493036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 1022420481317765168) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 8117414157129253093408) (lf 8121131061) (lf 8121131061))) (node (node (lf 15503532199) (lf 1135009369605242938) (lf 15503532199) (lf 15503532199)) (node (lf 3825606689) (lf 8265060181606887161914) (lf 3825606689) (lf 3825606689)) (node (lf 69825364418639) (lf 8559955859918876213260) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 7305766440476973973564) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 107764890763326) (lf 1204359)) (node (lf 15637749927) (lf 963883578881130574) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943860034904068) (lf 9298086866831360507980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 87970325725196) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3440973) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 98967589650476) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 9150621011627589025888) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498665) (lf 8117243013746342936596) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83572884127876) (lf 3187075) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702859460757) (lf 15435874388) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448465) (lf 15234940950) (lf 14027448465) (lf 14027448465)) (node (lf 1958119) (lf 103364159832086) (lf 1958119) (lf 1958119))) (node (node (lf 270361) (lf 918828890909671468) (lf 270361) (lf 270361)) (node (lf 33539064504365) (lf 8486421103894734667822) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930391) (lf 15235252284) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 127554087092256) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1351813) (lf 3490077) (lf 122058944790596) (lf 1351813)) (node (lf 11745452195) (lf 136348368306260) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 8486529206778466173004) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961617) (lf 107761535320076) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81605370723237347941498886) (lf 3408215) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 11677630510) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 1022408384273760268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016073) (lf 7010483405318030360596) (lf 16712016073) (lf 16712016073))) (node (node (lf 5972893719) (lf 1089543) (lf 5972893719) (lf 5972893719)) (node (lf 12013854871) (lf 136354743648356) (lf 12013854871) (lf 12013854871)) (node (lf 1728707) (lf 1022418281220735008) (lf 1728707) (lf 1728707)) (node (lf 15638077617) (lf 101165404979226) (lf 15638077617) (lf 15638077617))) (node (node (lf 11476983971) (lf 1008901982968873006) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 9371954891426951331886) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832722075) (lf 1044959922079203408) (lf 14832722075) (lf 14832722075)) (node (lf 1024123) (lf 103365233573926) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598033) (lf 3359023) (lf 127558247841886) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1144031962022789206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 9150621001731984375886) (lf 7047159881) (lf 7047159881)) (node (lf 1859747) (lf 6493974567954688507918) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3490145) (lf 3288604689) (lf 3288604689)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (node (lf 114912858300615) (lf 1022425976594284558) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 7231952420594004721684) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 13825531982) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 8264979109117012951084) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 90170691190816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8412490009117514285188) (lf 1035926879268028468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 1135006070466052148) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 7674485122781442850828) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 104465953177656) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646761) (lf 3408193) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 1144039658134208517) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 1144040757645852756) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 7674728318260832927758) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3506539) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 125358016593996) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 1022431474555158548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072813) (lf 114359142055956) (lf 2072813) (lf 2072813))) (node (node (lf 6241624091) (lf 15436144742) (lf 6241624091) (lf 6241624091)) (node (lf 103916399648923) (lf 9298167914032467279916) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962077846) (lf 1022435874480783408) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7852564565) (lf 104464342564896) (lf 7852564565) (lf 7852564565))) (node (node (lf 8486285992611741450374) (lf 112159112200268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441184869865881632) (lf 1008908577555513402) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15101321423) (lf 6125012663782550487052) (lf 15101321423) (lf 15101321423)) (node (lf 3449251) (lf 104466221613116) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a240ac043123e205405e51df8e261a0a405c9111016018a8eec50f235746ac03151af80c646bc0e751db91ce246449451d982a202028ebc2a303fd46e68dd91b90f7147564628829923e20a28e9c5a9010146e60ad91b89213249c484875e9047248441151d1902620228e7c0fb025547362228500a39714b40404b9787b22e5a8e4c04d009e0d2a8e3c3ad07622d6a485c91912161d7a463c911118d471648f8814a3871e64389857d0af617bc21787eb22361a0a8e0c79d0ac6230c34151bf9152204e4908812a37b0f941a151bb82ba46e60798080a36f01340278346a36b11bc3da51b381ea02028d8c4150a9d46be42188088b37166c406c063101a23228d5d1ab101546b646391ab922222aa8d4c2d7010121164888844a34f2a045428080a34b03ac04051a3a0e20fe28d0c15f0101467e13a83cca33b08c41d38374a3370b3c39282b8a33314e42078440a32f0d2c1a1810702a204d28cac72d0fe5464e8bb85cb0dda150429f823d047200ba8c8c1a3076a3dda8c7c6f907661f32897c72f225d463639387ee91832464460518b82be089c8c4c0f7010121e6441887891e7241447951038dae440c43a5187887e1a4a8c2c93110de1f963e087e50eae0dc28c1d0b51245460688c86eca2ff06ac6a8489d913a45f649388d8a20b1954882517b8f321c4c3f1517981d2031a8bbc6e70ece172a8bac4330d0542c62ec86fb014a42c28b9c22706d145c60528419094d45be2bb834aa2db145427d516b876645a616083fca2cf120425e516588da0202835d065072241ac17882f3224d20d648f8834a2c7203403150658dd60914123906490db234c43651618d1e1b0a402c80510a9457e3808740a2bb1c943a348fd91fa1b5a8adc7210fd945663819157891644fa8aac7630b89454e3df879b0fcd448e3b582f105e6448c2e647fd8ffa24928a8c2410dd942be0b48491215e453a3f4c7c10fd1453e12381690721453603c807d0351452e21f81aca2931c643f4514783563e728a2c925124e21fa46fc72321bd200640088dea26316142b245af8df244c43f145ab8b5601f42d7514387be1fca8a0c70307a144fe39186eca27b1234244802ea2771f043e39139a21244de3e087990e261f92344c6550d1144d632d8729087e1a62899c481222144c688487cca25f0f843f7512d87c61fba895c65b0cbe07fa47cc80511f21b5a894c7cf0dae248c49988f8a1c31c0c8708283059e07fa893c4912245449604d81672247123c0175121890e120c017511f81361044087802ea23b0f0c3868282a23723c449b51198cba197c01751178f3617dc3f151159256228648288a0a22717ac38587daa2231c3c86f510f8f821f92886cf7f1de2060471d510b8cb21c2486f5109a1fa24c287dc7c121f523c648c88f0a20f08cc14c48fb91f61b5a882c4330d11230e4798905118543ee11783d905821fac87d8298a207241447e51018a66158a3f1c7c10fc543fe0af8368a1fb24cc4914861920a218287dc861120a24e2406c903101943e6177876d02160d1287bc40708850a9e027868d054e07fa196c03f043206e40f0432386461d9419650f581e606c2056c03b04ea02b2879c5390b8d040e08281030ed943c6172838aa1df1c9405a80ad0e02024412186eca1db0b8c1a250eb807a1e2409245698ad21db27c1c45108b63e0a874c03d02ae0202348c65b0d221bb2873c1b903bd4396028840d09021102871c04f046e08e40ff50e18436086414142ad855a0e1c0df824889db13b48308447088a139420384bca0c3118423184bc89db13b483050df84761bb286ec72921b71204376411d8202047286cc16b070e170c37650d78202055c08e50d5846e1c3c869c4850dd943460ad81a6a19f01442338080a19b09e486250cba18a02bc3878282a1930df40b550c781da069a862c03b0159210e4908842911f056c0d747ff923e223a1dbc1cd076e1ffa861c7050f161f5a860c47101011b1e3bd87c10f3614cc36387cf12462014437890706e21b4c3af46c78d8e1b2c3af8371217f242c48c8872a13303fc091489f8bfe42623ffc5df08321dfc05286530cda239c3ff8859113e422e84590bd8daa129a85dc0750b5942e645186d7100223fa85bc7310a0141f629c907d0b9a123c22150b5926621ba859d09d0c5142c62828477094942be3b585cca0c7418c2e650ad8a0a18b2836c2c120d9422e37d908aa107194c3c086f5210542ae172832aa153196433b50a7890a172a852c70b090a1f74851c7630b95220649e83fd1007200c44050a188d61ed284fc2eb0ed9427683788d6a13714e430490998916171284bc5390c12425624585cca1271df437c83b90f914236175838aa0ff1f048468805124641fc43887fd126a1f9c3f4874d0d8a1f2283fc3730ea241fa848c935211f249c438508d8f8221bc49883730eae1f9a845c0a504bd422616e8370a10f0bac842c2410715420e0e6866ca1031414314507f86ea1b2c3e4507d891614e42e6507b8f821c6c11787e50dae24d447dc92711f541e62c5879720ef1ddc1a987a6a0eb101c2308787085141ce160871b07b20fe43f2907190fa41be4998930a0db068c1d883fca0d7172c3b58390a0d30ec40528196a0cf17442a750658b96418e29f8541005d06b632d872b03fa1a620d5c1ab00ea06b2830c40d0891) (ReplayFast.packedGroup 6 0x196433d467d8cb219f292ec04b24b9478e37e91e2a40f1c0c903512b809e44aa83ac04120e949b612a82511c411fd63fa8012812f031404a80970dd9103e222865d081e1db2932c76d02224992935c6e9048e09143b692698a7614f401752679ef6403c3139014a4cb1ba4373809d2231498e7bd8fdd07ee3f22930c4e10c6a14ba92fc7130d09497607584e324b1496e3b087b4a4b3025c063525784820f7415c52558096013c15b51f98cb607f48fc5253962a17dc59752518f0e1adc3da524f890a17341c386eca49b1bd40e6825aa30f1c8c32d86b1230d48de91b924b80a215fa924c65f0dd2078414252478ca61954653524585ae3c1a921cff107ee3e72920c7990f36324a8bec36322f919de3c390a10ced48fe79e816f1c5548f6772816d1e7d48ee2bd92398ec61ee28e6c027091a473291bc57f0af6103c2215235a3a61942919c15d036148be232846b0825474e2d391d2a45305b40c08e06a44b054c0a887b8a41b16942be520b8e46120427e517d86c20202897c6c106c21eda7a6cef31e9a05d471e502d83462ce2792c7230a2a1d1a783c7230a3e1d1a6d0c7230d7e14643a04d5ba0de238a4e2c6f10ef226d611983db136924968be8924936b1c6c437c7bf20592016402886e92631de437887c98f7e1f2224ac65b23f10a8e4da804123c60a8c8fe89da8547262c24a9207138a36843df86f10ef21f24491893323fa24c44c58d5b092a481c4e28da1136a273c1e483d705463ffa6adc495136a47f46ad4da187660e744ce4d5b8e4a44b44f349c5a3fa262c24a89b5225e27141208f250f7e01048f189db0ef21bc43e48923126624c490382a305d6482a151c3d3226e277c32d82a2938b47f44f349b585ea1254903898b075e27144da83c91b3d27164c582f5092a481c4da83c9075e481c392804123c644b44e28d5b150227cc1eb8ffe9ab70ebc01f8d5b1f623ffc0e683d7133921a6434885b920a216a4e2c3af0efa481c02091e307a60a8c4e283af0efa00fc3788d5b22723ec40e689aa9ab700fc91489b0938b2a0491289a885471c943588695054648824e1cfb11dde0bf47ee49b5892a090417a9207241921c601d80410a4a131a24ad22d128e262c1d789b51e0e196c02091e3007e21c48f989c3151e27e41ea8d5b1b422a04331849493870f646d348719e0e1ba401f803b136a0bd44c583af13860f2414282bf0efa1efc02091e3007a0f4c6848d6305fa0fe443f8927124a21c43e48eb70de227ca4e1c6e10dd201b401e803b007e01040388d9119f20a244e282d90e8635dc3d982c11b2e152c4d149b59e0e1ba432d898b138626d290dc1751a413c9601d803f072a0ecc9178f24936b01048f1803b007e47f487e89db136a277c4f386f10ef20f6489c839507663c96144899a938b00f401f8cf91ab20bf46c449c393160ebc3be8f070cb601048f190fd13263c941ec89c3138a1bc490d4f25875e1df432d89751e4a25ea918c4331b653c1e783922ca45f00f401f8789215548b68fe894ca11341c41fd4f258de244e23e5c7bf0f953ade11990889c1b3c9470681751d6d48ae76581751c3d47e635891ee9e0f47e402091e31e0e25d2912c6f9227229ca911c1e7057e0a628c2cecb1c3e05d479a4f0793161df417a806d00e21bc478382d9244246141e492230de2194c01f9225077248a60e68fb0a44b006400a82490f7e26c44ce899913561c841ce823305ba0f5438b86ed06e211d4881518580da01c416c86f10efa43f48c29223a4460ee40e69224a44f1c8c28d8746a44b00fc7af8fa905820fbc89c89c4a4471df44cc89ab075e0f6489c52218d62487e38f8742a30b01b403882d9007e272c4d882c1039a3ea287ec3df23e53c1e7838f2d807a00ec01f8f5f1da206047104f0793163c1c90f8f2ca05b1f2480fd0fd23093cb68f9803d00763cb43588a8f138a0f648864f2d80824884796902d0cc6407a910d1f31325229648288a4a43f0ebc8f9877d243d26de1ec83d7136d487e3788993243744e4796c3d9128d3c1e7838f2d0d6225ea796c3d313161bc43be82f5075e44e479683cb075e00f401d8017002a05ac90d921d9d523af40b78deca437005c00a816b075e00ec90cd2131c1e05d4794521382da060470044958de2194c3be87bf007601044fc9213139608cc16e837108ea21bc49988e31246199c3e785cf092a131450c4f2d87be264a709c03d007601047608e1302ea3cb2783c98b2436198c8f882bf07a61bc401e83af0efa1efc90c8f06a43747c415f83d30de200f402083af0efa1efc77a92198f920bf490bc92f242b200c1fc51398f7e44e43e4521393f2272c11982dd06e21c5c8814859839a2162908c2dd0601483e32090f491d323a44828868a41b0bac1ee920b87a20e2a904c3cd0655481e01d803f059e08dc14248598f02194c37a82c1045e0eac334825b11ce246442c520593ca47f63c491fca3d30b048f452038dca1d1a900c3cb051142fe85f875ea3ff180c32751fd807a00fc17191fc90bf24cc42f51fd86be0ca28fdc2031ae147468e88062a3f301bc03681a6a3ef1c9412083dd057947d6036807105b147ce39087eea3e300ec01f87430dca0a128f7c71f0d2947b67f98faf0cc63f928f5d0b510f947a61178298a3cf068c7ce51e58b3e1ed28f1c6590f0e1adc33b51e1920a)) (q (ReplayFast.packedGroup 6 0x4c761da8f7aa6370df479a5319a27a1bb28c7c78f231d4c5e3e391090fcd22ce4598934a5cb1ca497243b98efa1be41dc5315811600ba989c6f90f8d4ae63be92b8a623161c2a7530f83b619e21dcc3b90f9d464638e9190a61b0eec985c77d0f954c2603f807b0b6944c62999130a4fb1dc493e53078dd60a1a8c0c16902ce0e1c8c05305877e0a1a981c2e5064d4c0613d86eca5a30eec96852b78a664ada97fc1db0e1219f297ec39904620dd297dc7310dd94be6299854ea5ef1e6c2c287e725eb427431545af877a16ba979c23b07154bc63bd85850f96249431542f7916a234c485855305ee1e9a977c45d042a46ae8d5850ca5db1bc43bc87c6812b025406652eb847643c2974c08f21894b9e0ad8080a453121491452e5887e13da971c77b0f361614970c8d90c554b7e2058424a5bb1c9c3f652db8df20ecc3e452d98b1618aa46cc8d911ae1ff483792d78f8e1b143f152d583563dfa969c69b085e1a4a968c11903293f9e7f3855f1e294b3e34d92cd8b061e8a965d1090f914b260de81dca58f04641dd85550f9e4b1645c892ca587101c22052498bae49f4282924912594b063e4918306e54afe37985850efe14cc2e884190a9e128495ec8a1116d4aee2f5928ea5730eec3e7488d8836223403152b78b0e158a95ac7050f161f52959c46508ce1ed2958c7a30d7b238448946778d7a19da957c707084642a2956c34d06494aae04980c4a5531e1490984730f714a9e3fe8914a25311dc89452a58056110a951c15f0b694a863b9869d0f494a7e0ab8120a53b024c066529b8d3a473637991cca31f076c192505fa31e417a94cc6f90f9d4a5e20c903ca0cf10642c285330efe419a94ac789064d4a4e09588290ff54a463c590a8a51f1c2c3ea528d8126031a945c6dd0fa94a26083816aa50f144c24084f6a50b1a6c2c187bca5071cbc3f652818cce49fe2a788b911d549f62eb927b8dee1f1a93cc70b0bd21f5293bc48b0bce171293ac0eb019549ce38587d6a4c303d40d4525f8ada16ca924c8010c5148a62f285c4a2531efc11983a92251484e3c287b6a3bf1dd42c787a2a3af1bdc2eb913aa39f17f429c85c4a39b106433351c38de21f3a8e0c58b0f45467639687eca32f03a40655191845e235227cc6e309f1463e7f887a120b545d62038444a1f71a743d150ef8fea1fea870c5870f45432e3e091c28b5f1efc2d740978096025a864c659249141f600e91cca0e719548e04eb7a392465a499c04f21c1249e01d90ee924300ec865491f8f8241ca33bc6590ced24663ce9174922f176c8c849118e3643ea276c05109d9243e028907c921b12ac93049078caa497a482c1852451240e0c1921292031f0c75b48ff808a473a47ec65523bd23de02791d691eb1f0c8ce48ed8f7e463a473c08d21911a1e32a868686eb1f0c1ba46678ca6199a341c6550d05074601b81d0839f00dc0e7441d8072107220dc0390835029e01980a6825701140954129808a04a208dc035023502ee02180ba817f010c05f40bd808602f2060c043018107be02381ee83e3011c0f841ed808e07b220fc039083d07ce02381f2886f012421b4439809210e221ac04908691f9e3e087e68d0b19543424857924e215a41cc927107122ce49388b291cb249c472481192662042202c9330809238649988ec917b24cc45e488b9206222a426c9031099206e481881a915b240c4564895920622523fcc9110ff1224e48888f491132444444484b9222212a416c91110592096488882491072444449486b910621aa42ec88310b922e647088b891472384451483f91c220fa46ac90511f9085e482821691a7246448b48679232219a45ac9191169233648c88e690f721ec46a488d90f62232457c87b115d226643d8898910f234c47b486391a6218a427c8d3109d1fde49087f6910b24844434837924220da3fac91f0fe9214e48f88cc908f247c423475f921e1d7a428c90d0ebd2046483875e8daf240436b480f91fe1b5a202c885080908d64298234842f214410b40639022018a404c80f00c5201e40480628ff7201c03140138ff6004a3fcc7f900251fde3fb8012a4e31064379877f094e027c14481c30cd945263e0914886e31f0c1b843738f860dca1bbc7c306ed1f1e3df87c68f9f1efc3e747cd8f7e1f323f5c7c10fd519a632986688cd7194c335466d8ca619b21dbc6fb076d49660259258a48b1c0c922522f8cba48ba8bcc04b22f147be32d91eea41714549054f258e023c92438c70110e146660289198a33708dc8cd51958c1a4652153c21b054d02b607780aca1ef014487b511d8476447288bc719222d439e10c90e6855b026415650d7807a435a08ec03d023949be04690cc83ff013c0ff444580a21112224c0510891110e028844288830144220444780a2111a0efc03f03bd42962f490a4816700ec05940af807602ba0e0c65f0381104e32e8412824700f4091411f807a047a064c04b0191033602580cc8d33196c34c5099807a426209ac04d0269032e02580ca818b012c06240c78096031a058c03b016102d601d80b4824300f40904125807a049233cc6590cf11a5e32d86968d2b196c34a46938cb61a4a0eec03f03b9079601f81e483c300fc0f041e3807e078a213c041084d10960208424885701042154429808210a2216c0410859424e3df90928cf7) (q (ReplayFast.packedGroup 6 0x39524eec1530ae2275623285b08ceb011c73583391cea43e40248e872132395433a8e8d02a615c423285b120ea1e1c3d68e83065a277474a4675a13239540238e6b067239d487c80491d0e27542a58e8308c219d24eac0471cd6275417e8e67065a19c43c38e950f42290233ad0991caa43e40248e8720ea101c4f1866f0cea3a528b0c21f22c129e63d0866314f1278e20384289117222c4644675a1f2011c73583391cea1e8452089e30a960bf47418e670cea10a24eece6705fa198c4ee548b891613f287cd48d1cca053c0238e6b00923a1c6748341067e0ce487c948b026952360238e6b06820ce473d83ed1ce9522e2ba876c8d1f1a3c3da548983720772a43c0ef21891a5e10d82290d2d5216175834487170bc4122838aa90719f411290a8a90303bc07b84c0a847163c3c994230c5551fe07392aaa8fb1cf439b86eca8f72af42fa8ac2a8f316ac7ca5477890a17942e451238ed6448aa3ac6eb048a091c8315427a84e244aa39c4850b89513e24a922128e2086ca27534b8f0a4d2aa38c71f0d621d02956c69d25594cce37f83c1266551be96587e28e970fb43d347498e961b643a4546d8e0214943a049198caa2462a35c14f026941963b585b70b8241941c9460f8c1e4672a34d2a70f45519e30587f2a8cb446484f54638f0a49e2891c5cd0922448aa30c1d32865517e21f8578a1bb196c86e545d882a199aa2dd06f22f551662fe90f2a8af122c27b545584420b62a29c5fd2451239647287a2a8a31e8c35e8682a89f03dc16c544da21e1b441b8454590ce234c48583030a8a1e9a908c3532421512e356871f0e8151263d0854ea88f23e442a485191aa2142303c60725b9511696f8425080e15e2a21c6670942510645188eaa14310b423690a0a87f18043f6543d88da10b2a1dd29f0f7147ae8f583f8a87308c41b851678a26459aa1bc3b512614ab649c893723c2234c33487a503864ab2a1ac5fd0af150ce17290ab064a055c08f48e591ca2452a18c15d24c150be837910ea85b0a2c14381d3047a00baa15c12721d950a61af90eca84f41bc3f154258efa0e8c3e45423a13a1f8aa10c1590b594c3e384930ea83f174c3bd87c6821304240a981350ad60cf49c4541d8d820a8c04041098212042c9c4c7ad0ed904be0148023025e4e22a0dc10328114d7e222844121ca4d7aa0cc10b02121db2a0bc08b01ca431405793bf018a4fbe240873127dd505644c881ea827039c0d3541181f6046aa07c6d90dc61302263c4c70dba12faa06c4bb095e1bb2a05c2f1048a0e42a04c155023d501e42381ed051a0312a02c03301ba1fea8b2c15b01ce4592409c813110a029c20f824b0cc20792a01c63f0e8d50063c7867ca1b7119c347870121b6110a27fc899106513e627c84fea7ff1c9c3f953fd9012218c16453fb8c4e416a9fcc0750b654fde03f807b0b594fd6094800f03d94fce2338446a7e31b6437184c2a7df1c3c99253ed8c2606aa9f5c87d07f54fa629c8578902b022440a53e781fe047a9f2d371023e16d43c48102a7c70b8c1a153e18e5607f434a53df8e1a1e343ee53dd895a12dc37653db841a00dc022813d22c54f669d588aaa7af04343b653d585c61db29e9c1bd03c14f4631f85aca79f040408f53cd86661db29e5c67308514f2604680aea78f101c8ba86af0851205e4098816a78b101c21253c385de00ba05fc083017d4f065618abd0bea2b329dfc08b01ca031a3f2d06f216a1f929dec87f10fa423c83787e4a7771da41a353b98f861d4c46a887512721f923a9c7530eb64ede88793b5a1220dc29d9c22103c14ec611181dea75f1dec2e987caa75b03cc44753ab905a04aa8b2c04122c94ea629c857aa74f2d7c1d98c0ca017404c805861f1ee94e96362910ea17f42fc48053a39022244a42bc85707f14e868ed8666a73f1d5c1b84f6381aa034c7b1539d82ae0c441b44e5f81c2035c72f4ecd806a00e401b8ecca7371c6c119886ea733116c6df53979b5e35b43408dc6a72b035c9c9c809110e1aaa9c8c2a901894e3e651869d19394e3637c877b0f914e2e43d8832a71349a42bd52c78efa4b1a9c3c799226e446c47e429b84660a6a9c2c08b018945d62309174a7070b3c1f253818366073a9bfc27103bd4df668382ff1ac14abe85492af22e94dee1d9839d075e2d5a9bcc041007613029bbc7e9213a18b29bac3ad07f54dce37c87cca6e30564092536f84760e3a9b6c0a503354d3e175934ea6d70bcc1c843f187e23daa9b4d1090f954d9e2c281190a66154a9b2c0ed01694d8e39481fb0d314d86411882aa6bf1ca4376535d81ca02d29adc71b0fd54d663c683c105ca1f5c36f839090af215c43f535782320c0a9aac7710f954a661de877b25314d1617583df268a4d1a9a9c2eb07be0e329a8c6f326450dce16e839706e54d3e1ee824107254d363c987e6a6971c341e187d6a37f46fc0535349820e04d294ac35f25294d1e1ef87eea68b1b941c9532d8f124cb29a1c793262d4d0603a811ea67f0b94089834d064d4cf6394843f0d254cee0e687810cd14ce63ab87eaa66f1c6c3f4529585c64a5299ac77b0f954cce3c687d6a25b1cbc89653318f0a1ee2997c2ed03fd4cb61af87b8a6570b8c1af8324a65308dc14353278f1e1db2992c2370dd94c8e20c866ca643076c195531f86fe1db298dd31b1efd) (ReplayFast.packedGroup 6 0x4a32a8fc52f0e021312860c0f72181547618c94989207240c6f281711bd9546e3c6878b03c15416a82818702e232e2a8cc283051203bc0574d1d8abe3472a8bc35f293137566e3861d1ba95456091811f062a05643dd5513812644629d9cd2f0c4e34b274ad4e11d29355e37493b299f333e46ab8d8905fe33daa88c0d319c1543e83787e6a7670a249d98286aa1b0d7ca4b550b99de05146a451fb827203ec0944d539aa647ec6b0550982920504680550781ca4e12a82cd2902de3312a81c03f00760a22a7dc6e90ed2196432f8761050e0a0c87c94faa767196432f93b2aa0305642da54ff823e0c9aa7ec0e301aa3382a7dc32703c14f9e0a693e6a9f303cca7bc155036133e6a7b8cf905f233c2a7bc2fb05fa3562a7ac15529e703b40d841a18e1a1d840d087d6a9e336543138d96a9df12d405754ed87220f92a75c6590cba538a6a9c20f0412354a8d7c1b3235d53a6a74818302e233b2a74ccf902da34a2a73c157279d539606c80e11999538e25c842aa9b7536c662818119f1536e0c194daa9c3007403280ae98971d9c2bc86e10dce13dc6778d471a8a3524a5c8c4b1a99537e18a9496a99f533c08f40c981160322a6ed3bf056d536e0c38cb4a9b353646c282051ae1536610982091ac915b6232856c9b8b37146a48d4d0c36351a6e2cdc51b7218746de4dc58c4e187c6e254d79a02189c67f54d582be11942da54d3905e04aaa68ccfd0abe33aaa5ac1811979529e03b807506d145fe03e807f06d1312e267855b189506860d087610e1a3b362f387d49857053c0d34c2982aa0492613cc2b18521a746134a65825647542cb4a638202048a510c11d00ce43e20d0c1a122fd0b2e23494b083d7196432d822b0d8601f41b441a194420b2c3cf83c50dd2196432d865f0e1a092ca6894a7033e06845319497050a089c9ce836900fa52c476694b50d3a1a843518be714ca31cc40382cf0232210c0ff8bb919e233cc0f581d0a96b196c5f494b518e9525e32c865f292d298e1658a21294e06840cf94d1033a0f1432d94c3291e4dc41378a6317d20d4c661818119ed298e32c865b0cbe092c34e86a10d462f9c5328a63100e0b541678353108607fc5dc8d5703a207ac6b354a7a94e3762a68d4a70e1a09d4a60c6e10e85219685a8864a94f2884165879f078a1b8437386590cb61c34a5386c300fa11c423683690e8e09d426094d129822f42a68cdc11b56126c66b54cf804602baa66c6631a85532e09d812aa99301240228d12a98f02bc011812098db05447464c6b8cb2196c636869d18d53a363b3865b0cba15f42bd84e508852886165879f078a196432d870d295a2884a4e8e8d246606c403e807b0d8653166ec94c39b961e846c754c186a6363aa5fd4bf0c4e18946e154bf9b76188c6dc54bd8cb2197c11281e0a5031bcc20c9280a97736ac2a58dcaa973350c2a58d48a96f13a49df54b582323422a59c2d70e8d52c632c865d085115b632d865d0ada1112a57c0f10e8d52b60d18d50a9570d341fc54a99b9637043138d50a94f01dc03d82d5045606c4a4754a5896211a421342cb8596528e0d1917ea9431b842dd87eca36f1da48db50f9807a43e26c6cd611a0e0bf46c6549d80da01bc0d8549982ae0492918cdcf1a9e05cc0c282cd1a6a341c033811c85972cdc1659230a927524466881811a0552460c281891969523632c865d22c311ac2144a21a91a056c03681b0859b373c0b991608597524c16583d71b4d0b2e1e286e90cb2197c38682cd29320b2c0f082cf05090b363ef83c307ca09d437086e924aa288438683c503560b34a4742cb8dd21c34a4882cb04460a12a4dc3350f6d52663ef83c307c94ace078852e944328843b0870d0faa1f7c1e183c500d601cc03e92a9256646d419b94990f6a168c09286110dc21b9c3b3876909f616ec1f2811101864462a4cc3c500fe4aa419b86590cbe07848da92b300f228843b0870d0faa1f7c1e186e10dce1d9c37487b30afa526427d83e50552030c2f480af050952663ef861094431b843738a2129324aa419b949d256646d427b949aa93f1afc3a051b58ec211c48da52b38ec24acaa4ec7670b4615eaa4dcdd71d072c9c2fb8b0c94431b8437387670cb60134025805114d216042808a4f1d062882a4cc7610e1a1f543ef83c3078a1b8437486590cb6197c1f282cd0f7252440f082cf0e8e481c14284b501e214bc05780810116169483e42cd8cb2197c19a836103c25264166896f22f9526637086e9050a0adc01d80e522f9525e11181e0a9231d843dc94912425525669f8d3905fa33baa49c3c315d5524603b82292466523e6a88d8f07ee361a68dcdb31b8a157c68d548d9d1a223a987c2cf0e85085e34f81e903960b0c10b5231966e48c459d86e10fda196432d865d0ec22ccca31860b0c1a2bf48508449163610646d4523196761b8432d87ed166a182c3068b2708662c328b0cd351b9e06140c48d0719aa43e60808e95811a4462746c07701e603b48644e838bee48c2735c78b0fb9399e3c7930e9cb3119c8b04675808a19d472c480d901a165a15cc6d90dbe0ae253cc8951191290638490a88ceb011c73580491d0e43e419c8e750cea1e243c789dd1d1a29e423384611d2a29047414a798f1e1e240238e6b00923a1c4f18e8322c23a54520c7a114f22904733854b0642)))) (q (q (ReplayFast.packedGroup 6 0xd0c34d834d0f4958e612090f0ac6f1c9416787030e860a0c34d81c32c5d58d62428701230158ce11f81f903814b064988923216a41bc3bc86f125820dd43ab86d1221d58c615f8748ac5f1bc43bc8668ac5b12142e4562b8dea0b0412e962982de0ff2893c76b05d2449c2e6562789164602b12c491005d588e29f848f0b8958862429110947b196c51e9118ac3f1c8c2ff84fcac3b1c0c908c23b050521961cb81cd28722194908561b87560b04117924cac17248c368960aac3308ec8465617846e1c0c3765615835a4f84b09c4670881237e381848b11bd514e29c9452abeb0bac1c855f38bde1fb2af3c85d125d4b2e965910ea39714ac8e5543985ba0e7ca1c53ab82724eaaa0ec6bf2839432e32a90ca9117115c445488d889a2232184c157061153ee36d94faa5e3174c97852f78be64bda207c051081d47ae1cb91eaab57116caf352f98ef64be29efc39927bd561e3c995aaa55f03f4ac34217869e085a097c06f025d1d4e38392ae8d9b1b343a950c98db64322af4c4512be5577623495dca36701348d955b9896a56e2a99c0d72a6510de22c8436a64f196499355b18bb6569a9e3c48f2b613a5601d8e94a2cb08ac8b252a188da4f1a32bc7952541101632b8404ab030894ac0527589d249d2adfc2252bd156a61e095be890f121cad4553f844654faaacc14d2ab154d62369534aa8311acaa0538184064e026abc6db1aad4f8e1af93e292331c5448c544b8dfa512a05fc0d1017d4a662f09298a6ff08849bf4f6381ae3d8a72fc0e31cbd49de2ff9276920f1e6448348ff827223fa47ec79911f923de10d88f681cb0394afa51bf811646fab08c155279d19d6021867493c711844f140c981ca032297fc78f25fd4b0e23092c2a1ef118487b50e7807e439aaecc2e92bb148463bb9210a3d70f548f5952cac1f079c1a15329859e4ca2b06c879125e1f2ab05d0b506e158269f38346ac0f1adc8f1871f2c0b55ac34956038d8a1b2c9db5601896a1d1aaffc4730b6945be0d681fd22dd468611391a0abef055cafb5599884a566421455fd88b6038c3fd55fb81e202d2aeac3972ba957e623184e5088d56062369580abef5474aa455f581164efc39880c494f3156c30d95f314f2165aaf9c55b099e10d2af8c7870cf157be07584e9251957b636e84fcabd71cc427d55e98ce60782af3c61b09a6142aaf2c7030e89578e07795acabc303c425a93c8abbf008421455dd808203c425980810042109a860c2292181026e04d80990dd9576e249956aab1b03c4ac655d985ce00baaebc72309021c0437655d585ba54b44328302aba7418cae8c167005d46ce0a791b29117222c20d55cf8e02120490595cd84c2572e0748096a5f3177497c55c988ee1282ae3c58f0ba61e9c3aa854eab8b1e1495d55c38cba196c3b385792b83118c22153f982aa069a060c0d310320f6406042bb80f24fe2159c2bb0dca0aca357c6af27c139ae3828e6aab7f43c43c686df0fb956f649e87e8ab7717242e585390c2156e625b808d22ee54daad2d5a5097956d60a795b5026a15042e244bf897e130c38389e2ab6f039c94655b5829e15cc9a485caab6714e430585c4820b055408f93cf020a172aad8c027005614fc0b585caab5f03b4ad6c08d218956ae3b8946eab5302a411e809cab4f178c2f08c24ab4b1c3c86284c6ab471c7c349507388661a74839555b88aa100c267955aab4315dc09a559fa2c623242cc50e589f245d4ab590e50e5213f2acec4252ad6102427b559b8dfa19e29ebc10f27ad389e0688e26ab331c1c33c41d184d61bb2008c01103a155a62019568ab2f06cc0f65595a7ba02baac9c46f010154ce0449532ab0f00cc070813b2b0d564627993beab1f124c285558d896602baac5c6130351562631b81aaab0f0114ab854ef81e253ba145c64103510a0614086df051555c6ab887faab0b13fc21c53cb80564f2aac1c439113220cc09555818ce61b0aabfc0232189222e4458596aafb057caa9557b88da10a2abcc467088929060ee8a4103c155de0769575897202baab9c15f0f6611cc2d85571905204a2ab7c0ed015d4c9e1719326aadb00ac20081350ab210d2ab5c40708c21092ab4c44f0869559e1158080aacb020c06880bcaac71adc37e8742aac3506409a433d867a1db2aafc4650881557604580e5015d556e2b08434aab303fc09a5557865e1db2aaac99713260202aa9c22b06d155460468920aa9f0404a91554d802e007c040554b802a007404050eba1d6047aaa4c103023d0c1e18b83070ed9551e03a80790b6955162048426aa870484875d0eb0205550625c8424911b0124201888caa7f0c1c0f0431984561b0a184c12106120c643b6553d8e521a52a9dc311253d54e618890d6aa6f023c04886eca75703ec9d555358ce6109a9e5c46d2795522610c9488aa67134405e5531852602ea21bc4030d0210daa59c703296554be0a99348a37f0394862450d807603b404044eb88aa035c24d8083237e1432271c4e309d61bb2448c44d080610d420d888511214e1627c848109ee4fc43989384aa5b0e5c1ea8900aa571dc43e453df87ae08c43f242ab878a4f7a150c40b0855098615082ab0dd9096612c86cb04c154a631b81a88ce319c41965527909e07c2a92c07d024115ce2b9810b0269548e0ac811ea17701e485d552189e6) (q (ReplayFast.packedGroup 6 0x303c1ec8b92aec70f645615761876a4b2abafc71917515836b068900aebb0e741cb8beaaeb75d6c5f583ab16fd5d6e1d783b316b15cf6b9e8fff046e0f22bacc3d716755d5e6068c0f17261e4cbaac71b07b20ed4ba9d369221d45463929150aea34054800854b1ddd5d3e37c83b325955d3604180d1014d585e3929616ae973e6c7f783f71fad5d261eb83d5177d5d1e10d82d8ae8b573c79255ff826257fab48c57b0afe1d9c29e853b00a25a42ba1cf250552482aba0c39d07322dfab9fc71925955cf66d386ec8e5f1cbc8a8573b82d2059c88c573982323bbab9bc60b0fe15cd62c39014ae6718348ce57319fde526478157259f363c0c0c08e4aac6b1c8424297312e4a17a493c876323e658d42e55731890a1c04390836b2e4a17a493c87db256a5cbc3b08763078e434c2e5826504da5a043a1957b09895c963cf87212e5616acb928c890b0e06ac8168f96ae5f1e3493c572987365c9eb56837317195c96b9387212e561dd41ce97250bc21f2c494879f0e425cac2d5870105c62c9c2c397291b96434ab96d14507f55cae30587ecae53456c2f791f30f2e161c29987211182234c2b1856521c2594c21781270d360d34b8583470e8606fc47b57278e424d1e9a38aeaade31454b7857258eea0e742f087cb2e3724a4469971aadcb5b941c9542b8a661e5ca15563592de25ccb1a8aeaae470e0437657218eb62422b8fc6ad0e895c765ba96c516b15c6e56c96c5164d5c66561952d15b15c5e1ea8ac2ae27161c7fd542b91a623042c3942aad6314fc2a09691ad621bb2a8fc073008200ec036951f26f150aea159652acef1c0428a9676a8570d34a158564923b145424084c09177049cb8948b9981a4bb4604486b8eea0d4c08c83ad0aa622ec45c886b123a5a42b0cc3c32c315c561d883ad16b15c4e1a690ecae2306346fe5691ad221e9ab87c2eb07be0f0c979570d858247aab85c7270d254c9638681a126495c26235842ca17342e4ae457078ad216aab82c041007e19f2951d17f25455a162999684ae07592c0fc9124856b090439282cf24aa481c1ee934f056a05a40b381f922324494b0b570183720a12b7fc5e52dfb1214261568f8df24b6c160822f2d1e24aab7dc7a30a8e199aa24d1cd08325122b7cc6ad27c15b4e2c390e12da6153ab7bc69d18895bd6435892eade31204391870109ee482c4f196f109815bce3b0865921555bc605480ab01895bbe0a89172addb08bc160966cadd754dc059567d898659f42625127a24e5ba6373876cadcf117cacf56e584760f42893c2e7224d5b8eaec876cad1714ccb45475b8da61d6c1b856e1891617229d4c59f27515b7e9f39428adbb1e241af87ba871f0e4c1c782e507a11076331841cadb705d470d546582ce1704a3256d988325722b6bc11913cd5b5639884fcada71a6c20a90a8914f154c2aa84572b3d205606b850b102a229ab68c47711a944a637b871d22515b3e0e1825aad9b1a6c9f056cb82c64bf2b64c04f00a21a62b63c6eb050921360f6884d105d5b161a99652ad87179426156c188321552b5fc1b903fd5af61ef92eaad771c2433d56b9806a00e42aa56b787be4232b45c6552d155ad60818122ac670bb4b1956b3891617fc2e456b1848608fc01756afa7ae05aa995c78926555ab61ea823306e95aae4798918ad531bd4333569986a65a62b53c0a51c695a96118966c8ebf153c45c875ea7474e8cb2956a38a721db2b50c5fd27d15a7e38a88f8a1c31dd4870569d87a658eab29c7752ca54c462999310ad371cc424586ecad330b749ab569783fa0d0ab4ac3d515995a4e0fe8346a1c31e5c87056918eae0c0ab47c85b04b95a360c083fcad171e74485568983ce0d341a156878e4e1a52b42c5870aa53b8e11688d48a8b1dd42a24ee188d6109276fcee11dbe3b8ab2ec4812cb95a0e01f803b05015a06013802b02d559fe97f8e67264e59e62059678acfb1484214567ba5fe399cb3cc46d084959de24084c2aceb2bcc1ea8acaace72bccb38c39915654c863c79320a1a71c04869566fa94e4342b36c0a50df60972b35c07b00ea0b62b34c477094d599e7768e3503023ddab32c6fb11a9598e11382d89fc306340c78f769dc33b8c2a4854d1fc13b7e76f85471dc159861d68adeacbf08ec17283bf07214bae1df92eaacbb144c27e512387622aca79dd47522460e42396c72d22853b6e2d886489c533b6c79d81751c51205e40b80beac8f54dc05755f5847657d2a8cd519011a0a227b2c0ef01693c9e36c86e309791026204842a9d4f3d9475381851e4d421e1ee9086a907520cb238424acb711d4376565980c622bc285565780f2595603e81a69e4f3a9c0bc8f269d732d341a98ae09d4f3a9c0b98eb8aca71e5c2c387a69ecb3d9476d816d1e75087610e81feaca303c4ad6564fa7ce0ca27f5c15302693f8e07981a69dc73fac771854b1fc559363b5837f0b95592e15a9179057959260fc82b6ac8f520c03f846d03ba19e2846d08d0dca1fcab22d47522460e4aa41c67d29060772b21c2eb269e14e40b4853f1d6e07e401754ff8e021c8c240920b09ee46fc4f184c0a763023405950ab85ca53fc08090ab27620c9aa7fc2e52866077c03d822329fd59063818746a4471c7c3a2922323dd58fe17181d32c6558560fe961506960d0c015963d82a204d2b1dc1fd27c2) (ReplayFast.packedGroup 6 0x3ffc1f28775053e0f5c3cf8afd0df616542d590150b0e32249b491391256321c8f093e12df21a6c8e68c848b2b1dd414f879307ae2bf437d86cd0ab214e4a1c8c5908324004ab5943d085a10ac804901b00f2112c234846b004e100402486a70d3a02c48079015087238dc2ca87ff2809316664d974f22721c6464c914b18b150e699396f917d644e45f4475b8eb6303cbac5215add638ca607c3d323e51d6e3ad829f242a303c5c0839928722fb4bce96998a725c32a1cc3990eea50e443988672d315c3661e878d05c64c9c3b68c9d0cba4c8e20c842b1b21485690a839b07622d7a90ac29f225a2bf43cf9323177a16ac90a53238f3e4c8c5de85ab2e6a2dd2991c29f177a4c8cb8687212d9d4c8e3cf85ab2e6a2ed25dec60b22b522e63c693d48eb75c4c3ad971715d51d6eb8997910eea22e43ad8bbd0bba49ec49190b52e322baa5decc0d16fe2ef4b868bea91735c4c9d383e51ffd1d6e9d3875b11714856b9a8c0491731e7c2d5977920291d6ebcf93a70a724c9c3ad8b5f1726302445c86fb058224a44978bb924291d6e29c93270c161d6c59c4bb9869a10643ba88cd116a4c8c8e681c30f420c8c08985568eb71dd437b927b125624a4491892f116a42d4401875b07f22aac1608ac28eb747843ba875b16f62d44a2482330eba0dc23adc75b23c21f0c29c877504624bf41b881630eba425c2e6944908ea2ee48c88c58af3f177459c5713ae2644b4bacd759181d5e763cf85ab2e6a322ab89d791274e5c4c2ee829f2f3717b480b57138f3e329494183e30c1616acb898c88af330f64ba157978f262d9c5e88b9b06a65db2938c3b124e15e56052968eac0b1c7cb025271876a2dfa771c8a123c2194c3798ee324e15b3e86186ff2f1e1f5c800878d08322f9ab02c6ad2c0a42a23fac2e105be1fd442081cea7bf0e64118871b123e0b049ef834d10aa5b3c19257938dee4e6abc8c29f15f95c361a9970caf1f50f4216978d88d21d02bc5c3b507363032bc4cafd2f0f106459957419e0641642a5903ca74f5d049d35785876a0eb45f557838e4614543a253a385ba1f0c1a987970b0e14cc3ba93a2ae431f0c8479720aed71e7c2d5877519162fb460785330b0e1e5c1a987c305ba4e8e6e493a2aebf234cb1d57438e36443ab58d1772d62172a9c7d38f194158d60fd91ee853f1e7c14f85ab2c6a2c9c2c38ad906a604647f694991e0158d6b97879f053e16acb1a97432ed65d7cbb89763164e09042c38dcb2bae5dfabafc775191632945f683532ca65d7c48a576bac6a5d0c1e9879f053e16ac3ba9771164e2ce4975858715564b6c0d589291f2e234c1f69652ae875d0c3cf829f0b565dac3c981ab164e161c8138f9707ba40b4bc1910f0e362b0abc1c7752f035d7c49a577f8c223a0c82d577d97c61b346025743ac6a1e7c14f85ab2ed65d0c1f290272ef3161c5935743ac6a5de4bbe934d0bde1cc4ba297431b4d5df6b1a9779126a1ff449b88d30e621dd438085151e4a1d04167869b21c24da2bbcc1ab0f261dd43088e830fce3e7449a902d2ebf1ff4bb7536999124b6c5ba46d38e365d7a14fd76b0a721214b1a829f0bd21c2c84d85cb2a3e1b4cbb8976302d2059cb9446d38a72121414f85e90b964da453181630e1606ac36987db26360df481481851de15dde32c878b213d5ca617583dd22a2472488c46d38a72121414f85e90b8a17bcbb587930fce24d484793690b96058c36981a12ee65ca2badc6cd15b15ca60b1972915d51b4e3698aeaa6d314e4242829f0bd2172c0b185c50bde1c2cbb5963505561e343ee83c12ee22bac3c987e7126a423c97e8aaa937f0e74960429f83565dac3c98539090a1dd4380829f26d25d8cbad977914c605a40b397770b9e16ec4df8beb205a5dd2bbbd7630a725ddabbcc7930eea17342f787e7126a24f43fe88032ede2fac816937586a64dd2badd76b090a1c0414f93692ec614e499387930a7212143ba975b02d2059cbbc85cf0b762ce44dfc7932eae248c837934d221e1c4438d89c1137e51ec88c9744aef750bc49157798f2614e424287752eef17142f787e7126a1ff459c976f8bc25d5abadc1ab2cbe172c2e685cf0bde1f9c49c8935127a216c3fe88032eae40b464d8b7f177a3cd41d8822f2c555d5e1da87caa6d30bac9a7915107ba05a40b391c912de446214fc79f2c6a06acbb585392ee24da499383cb053e0f947bf8fff2e7b0ed4816429f8796196438084850e4a5dcc376975b2e7a0a7c3a1926325465264aab90151dde19bc2a59000a6d358d4bb8879f03561e4c29c84850eea5dbc1f28f7f205a4da40b197770b9e5d5c1ce92c116655dde2f09028a6d31e4c2e585cd0b9e17bcbab87e7073a4da2bb7c7010356121439297792ef6058cbb785ef0b8a173c57583cd2eee0e6c4918d9f216a1bb41168374aef7172c2e685cf0bde1f9c49a87fd2eee22e2bbcc7250e025dcc167865b291e1d0c3a3852306315dde0d583cd07363dec3e5902caeeb046476546d38d9a1b4abb9c72521a95dc6bac8aeaaedf1f9c49a908f0ffa5dbc96d92fd18195dbe5bf8b5f073a41fabb6c3ab123d215e1a983ab2c360b0442b576bac6a2cea366c3d70f261f041a982dd072e1b342a28873126e5132369d2fd16b11b3636986ccaed30ec448f46bd8d3a195c35e8906aecf04647815765ae92))) (q (ReplayFast.packedGroup 6 0x1c8438186ed1a963a54a4941d595d62d7c3cf81d50b562e6c5dc86cd2746322a5dcc54503421c3460d88b917da2f8c3c983d70a66161c5dc8b8d0e36443c49c893723c222d4469965321c21a6c2ef87750a9e512420a929117cd2ee611b969b17ae17dc88b89371182158c2178433035a2fa25cdcb5f18361e7c0ea85ab117215143ba976b2eba1e4cbbe83d70d9a161c5f58b9b1b961c0c2ee86f7046e5a6c741931696bf2d9c5af912d0eea2fda5b3c8b915b107560ea8aea8e13177493d42ef8c164a0a0eac39b177a5dc45de8c1b0a7222e42a287750e1206840ea82ef06a61b345df81192ba90bbe29c8b8d17da08cc38d8793221e24d4847972706e2058c16d90970eda2f5c3c58c990de62f9a0eacc1b03aa15140d0870d046e5a6c45c829f0f3e1c941679207264a4954247849105da1db43e8878b17721d1c3a182ef08e20d4c2978075294e2d9a177c5df252e2f9a176c2ed278507562a288b903421c3411b969b0e4a0b3c992925505060a1c0ea832d29b907560d0870d0f1607543b682ef16f51c2645c83cb177a3ffc38483e497372e345f5979317d91c265de8d9f0a8a0a7c11b8b9b0e125a6c6024c1b91720a7c61e86cd17a1301638482370e4a0b3c3a38743050e1ae49594bf7823257545614b5f91720d4c56c48b98a8a48542a2829f11720efc0d585ed16be2fdc2ef973d1f352fde1da8c3a96bf17b40d5901716be3dea45cc79f053e17b4bc58c05053e17b484d92ad11721dd45fb829f0bbe17b49e3842b2f0e40f25fbcc3d186a30ec5fb8c1b0f261bc41eb973ea55b0a7c2f68545278e59ea83fc3d720fd2e6e3ba829f0a8a2e6c29c97711ffe2ccc20c90012ad650f4216846b0afa0cdc7754b9b987a30d461d8bf712621bc41eb892b273647845cd82372c6d22e62a288b9242b1e3438683c50fad22e62a296bd11720a7cb3f829f0bda4f1c215879f0b565e442ef9059207a161c20c8c849173151414f8539117217b4846d5b30dc65caa45cc1a111713bae80a901b0f423f7276fc0eb25552ee6a1e842d08d21d125d4c6f317712dee375848f0922540c0174b67824a2ea25acd7372e560df42cac6e310ad15162a285952f22177c59385330b0e21ac56c45458a8a16541e383d1053e14e4bbb8edf16ce2d645bd85df06a6046420c97310fa2427c32e842b1b553b7e2a2859507a20f1c29c9777053e3b7c3e8909f0cba10ac6d597872f213b7e29c829f2f2202942ef8e4b1c6702cc9d880910b953226afd8f650e8d30de9c585f898134ec470f4595853e151460483c10bda1e7c2ca8c058b5638ca2cacaab053e17b42ca8b3b180a5d8c57e934f0bbe02949d88e4a980b1dd414f85ed2136165459d81ab0a8a0e5457e86fb0bbe3e6c814902d07ba3012604cc090a8a0f3414f8c890fa630dc555879f0b561f7cbb8829f164e161c57e8dcb204e5dfc1f2969b048602cc0528e48986f14e461b93270cba10acbc48daa9c672c9c2c38afd0bbe4162604cc09167615141e6878d05c632242de94a10ed9302659d879f0a8a0f3460485ab19125de46e588b9193716dc8ad4c898a8a0f34643c78d18171bfc3ea4c09986e1b9c42b48f5a30623d2602c7930da64b2a5dac3530f265db25d4c07900ea10942da8ede96eb0c2c3b64b5188d213da4d3c0790849215e29c860b0b991d6ead385df187515162a2829f0eea421c3ad885717520ec45b389a5134e2d445ba85df2e2a14cc2c387970f1a2ed45c0871b07b2443c49b88b511a6154c99f9652976b0bac8a7935307be51948464ba997525c5242bcaab0a8a0bac14f914f0166215cbc8879f0b560294bbc8e3296ff41bc42a4857853e15143ad8b7f210e14e4bbb8ba9176a5d8c42b4bb5987a32741db8bec90af15143ad8ba9053e0bac8a7853901665ddc5bf908710ae5e5c0528e3697530bac61b865f0dd25bcc1c84857853e2efcb4c8c9d10ae2fb25bfd35307be059c9d8908d035616ec57e95a90bbe048cb33475b96fe49c43ad4b7f8a8a421c14f877516ce2dfc5a885dd24f6248c8378ba917021e4cbcc4ba98eea0a7c5b38b7f0bba49ec49488d30a8a0f7c2ca908d16ea5c742f7942a8eb71514843829f0eea1e7c3ad8793175216ac80a858719122ed41ec871b2e9d2ea65d48bcd8bda426a5d4d0872ec61b4cba78b388eb70a7c2a28ba90eb65e725d4d353276217b457e85df2d4d2d7ead3902c8eb71514843829f0eea165461e8bbf2f2a32922cac3df2e6d15165d48b5f07622ea45af829f0b2a1d6c3cf85450b5630142c38b5f17ee029471980b501664ec49b2807500463d147ba811f172705b477545458fbe5dc414f8c87179a1e4c1a9976d172614e45fb87c1076e302432c878b2df21db460582db0caa44dc2a28936990f14e45fb8c37264e19749918c0897530e6c5d48aaa986f14e445c4ba98eb61b343cf8c370b562ea4b9a8be29753321c3ad83d70462165437f8c372f221bec64c879f0b561e4c14f878d05c64f7c5d48bb50e46161c0528d972429321e14f875b0b2a1b34bc887252d9d316601f803d065530de2ca8775053e1d6c1eb86cd0a7230dc62c8c8699331c6423b93b8990f5d6c3ad4c59a64e22e432e842b2f0e364261bc79317a21e3417193270eda30d432d86f5186e4ab489b4595a74e165414f8bf7181a1774bcd459595561d6c9d387df07ae) (q (ReplayFast.packedGroup 6 0x1e343b183dd210e0e5418993af068624a4491892d03ce234c837880121aa1e9c8bd91370d3617bcbf2850307da18c2bf2c7250e821b743809630a5630f5c1ce910f22124eba86ac7952562241a5b0d0d516c15f8e3c78b3cafc31e3c8968ac4917715bc2d544d5a13617b426a92d28acb1dbc46088d30aca22ec3d357df8f1e1e345a057ddaf324244b5657db8ec618042e286e30fe5462e3c3918aafb31adc3a4424f849e129a95fc50508ee4afa8c5c72123155f5e2e9877b0b1e1e4c97057d5a2125d5a944c09325115f4e27b97d188ca1112be7c48b0c1a17128c5c6fd0d6e558c92886770e82462c3db462d8ef21f1c492862caf9b1bdc2f187ccaf97180caac556788e2559a3bbc3530eee1e92be4c1190bbe3c0abe3c5050be2132424986130b0a174482b905121765e72be2c1a31f2d5f0e0d1862aaf831ff497657bf8f261f8a99dc69b26755ef611f969aaf7741bcbcc53f5890a215a8d7c203235d20b6416884b27e9020e04180baaf7309d4af157b78b7a1db2bdac0e92b961c8c06557b38f0a1f52bd8cfd51dba152c7e757af9f023e5c2a58ecaaf5b055408e57ab87de3f7a413c82702355cb6b968930af53120428a84bcaf4f02cc9d88247072129e62288a78af4b162c92457a38a2a1c8c8af52fb84824beabcad62f23b64bb2a2ec4c32bc651729d1c725046e0b3c9d182b6ae3f1c04bca436f8ef60dbab76c3b12dd9107622c841c9fc306047f05671873a59c2b0fc51b2c3d56ae06b95aa825f019c09757138dfa5c7aa9fc79b2e255136438944ca6a31dfc9a846898f321a22384c77b0e114ea62fe93a8923b1c0448e51cd8efe473299dc6f5267545960259164837b06f4a9f42f78eee0bda5e2c7010e852ebe5db8bc508662ebabd0c6f32b915e7e30085e72f3e4554371943eaf3f1b64a1f579d88de14babcdc5250986131c9f884832af651b2bcbc4850e1617a48aa57958a4a1d1abc9c51509ed5e463009228af135ccc29757878f1a4aea2b3c049008a159abbcc8b511a64a5ab82d77925d91c163829704913b227431455c988325722bc0c6ad0cf55dfe03a852eaef31a74bbc577d8bfa14e4245909b28be18fc97250b988ee42e2ae4c5052b915de695391de8c0b18148ad577784660dc2bb6c2cf2bc95dae37f87daaec7122c992575d880e109abadcfef1fd218947b5530f8e061c9498757598bea2c52ba7c72309f55cfe2818744ae7b196c39590d4a15b17d4856571f8e3e5c7aa2ec745097a1a6ca2e4be9922a244c3fe906f17d14c66391931894cb04fc5324e9f83063a7aadfc1b92b7d5b4637b96d0ae73194c3799730ae6b122c2ff85ccae631f0c38d823311a95c9e2fa9148ae3b1dcc3798668ae37180c32357198bce2f6a840c5f521015c5e1b583c6ae2b10fc2c0528b8b8e17243b1928aae271c642fb87eaada71c6cb69570f9dde3b2c0b881871d664f246fc570d8dba1b8c3a1427384c609cc37656f382f6387ab69c719175d5b3e34d8748ad3f14943a4475f8ca610643af5699957a4cf4563568595ca4cf457756658e0e4484b32802eacff0c8c9f3857aaccb108425e52978eea4a5ab1bc70b0bd21f6a2cac5952e5558c62f685c4ac4b08ec16c560dac064b2aad4c1130645569e2e19180a64b1cc4992551f8cb65a8a8aad1550fa953fe38f86ad0d2553763919744a867007ca1954d58e061d0aa50c471256551961b891830f9d306e38f8c1aa89b1c04020803b123a547aa24c0a51bd950e63ba9684a867019c090542b844e43a2a02c2e506560404a1953df8876104a9e1c1191de14ede24285e922aa49ca9d3c02902d54e9693d9109222d4e3629c85cd271a43ca9d1d55d05094e3624285ec98371bf460d538b846622e29b4c231074e1b4c8c1837085e7298c09182f307194cfe3e1823108ee599294dc77525354c8e37a880ea5a71454a7f52cf9dde298c7a452ada1ce0d1a94bc5332da54a46046956e91d3046416e81cd267623a41824ee388ee3b8a854c0a508321bd48f088a110b64734254966d0d36140cb184e958e3e21aa6adc16d1e0132661ed871b04664eda645c539213d30f604d816a986b3c942f64c1b8d5a1d0a45cc71d08ee23e226ad09b0c125bc42f6447f8dca0a1a23ec6fd21510dbe2f088b885c31c0c14242df8e2619541ed88f306de0b8416f88d508fe11f426a87f70d1223f4424820903d9301637c958697ef24a445a855297d34e943e34be78b0e409a5f1d6232c4a17125ebd06f216a51325e8c1f92c952ee634e890697374cf4967945e971b1c0c1434b678caa5a7a344c7130d112d7e2bd94d50b0122e61d487ca90d71e5c2c385331182234c2b192d321c11b4e1d3938c8a8b0e8cb06429f81ce031a0eac77503aa151411d86d3078622e45938b6706a6594c48d91e10b0e14cc14f870d05d60e44a8c81c315fa4d445998e6b0b9e21aa45cc6d303aa15141e1823b05d60e4445c8a630a725ddc5af83ad2e712d7e5af86d303aa15141e1823b053e1c3417583912a32070c84388b90eea2f445f68b8d17ce1e4cbcc8d5b26a11b4e5af81d511720a7c3ba85ed0eb62cec0d587931f3640b45cd86d32ede426cb8d4b9ba69e298c781811915b11b4ebb186d32f02443a5afc54503aa5c3c2a281d5047622e414f82eb07be0e4c3f885ed0eb6298c2e1823b05d60f7c1c981670356) (ReplayFast.packedGroup 6 0x2e825d6c78915e12e86392824103563e6c86985ec970b0f6499b4b7d87ae1cba4eec5ed2079224e378941e8ff35104ae441158952097422e80e30a1e477445587f90a6e04542aa46d58b9a18dc2e5424f8daa093a354c43f2e2a4b949b1813322790f860528e3c858f0f843c48af10f122c845fe836f076a24c449588a123c22e842f184930de21e243b7841926a2070c4ee82c7170a2df2163cba109262ff41b788b9076a24c449591e126a2070c4ee876f0de22e541078419125a20fc491906f10b622842f187890ec62ac405284a709521b5423a86cf08ee1174b369313058e17bc28785cd1156058c44981970d520fbc89d4ba18f122c0c5fe836f174224d43fe943697431c043b0848522a21d8c5fe88b90f122cdc9148bad07b22b225c2d0a9014a42f24eec23b25611cbe3f487e70da24e7a250c54b1dcd0f865fe839d07c20dbc37887890ede1d8c3b0872f0942328c63b83d722724b0464f816327c21a6c5ca8c39090a5dcc85385cd16fa173c2f793690eae4c5a250cbfd073a0dbc37887890ede1d943b188b907ae44e4960893102c624ac491892f1142216c837880317422eb42e685c70b9e128415f82cf07fa0fe40ce834d13ba5a945c249dd835a4f84b49873f13ba193a250c72509422c825d6c5ef0bfe17f48a9914918a92e863b18c11160522e63c483e116991cbe1f0836f17fa1bc43c4876f0e5e22e41ea83d7179122e65fe839d07c20dbc3c48931124641bc45c8bc925822e842f785ff22922eb25d0c78917620dbc3b1816318222e8420c8bfd0bba1bc43b783e1179244e45e1871f126224bc401892b1142173423a84a1094e0afcb1448b997fa0dbc1ce8931124642d41f086f10f7e194c3c4876f0ec608cc9cd96ad02c6304462388b92e6a3192397c39d19465d249cd8bba87c35f543c48b370f120f8459044a188ea1b743788419172a128434d973e87c32ff41b783e1073a24c449190b50f121cbc0b196ad23051cbe3c4836f17fa1bc41f0839d126224ac2e988a10e5e2cb484b93f516265724581472f8ede1e241b78bfd07c20e744988929116a174c3b197e108322c0c24285cd0bde5a5a306c41921710f863c4872f15e25f543c787890f1a1d8c58991952f9e18341f092d28e5f5f543c4872f166d4ac6381965f077e5462397d2b10f121cbc57856f182c64fd2397c36f17fa1bc42e992ed12562284ae4892f10061c843c4872f16061d84b108ab103460ed483683d30fe6519c2f792f116591cbe3c48b030f121d8438084850e5e2b22969c5ed2de24b4abf2c48b0bda585c96944d58f1e1e3426a57e38d861d2226ac60909a95f8629985850a9d4ce63e0871908ee235443a893926720dc285cc505217120f6450883cafbf029471f569d8bc24bb2989c7890fc61e6c589917b0f122cb4bbe8b44a5631e245905183a25a2b225fec7890f1a2d2a5cec5e322512e562ee91cd23b61f3a5b0d6cd23990dbe3c7836f0f122cfa5a9c39d2d5a460ca954ac59252234c49588f30f2a1dbc3b286852d121e92362c72521a50dbe3c78b1d2fca5f7c1b781d50ba62d843c7876f0ec21c7c562870926261b145ce8b532c422e52362d7df2fc60dbc0ea8ac5283e1b149d783950f1e1e4c84392b0958b5f943c78ac52fc61e4c1b781d51252234c8ef869b27c22d821b7cbfd124641bcbf187932f320dbcbf04c0788ba47725cdc76f0ec62e6a5fecbfd2fbd0dbebef836f17fb1dbcbb748f587ba421c18988f486df0dbcbf1879316c21dbc3b2892911a60f74b1d436f96c25f8c3c9876f0eca5fcc2f7836f1252248c469906f17f35a743f3436fafc65f7cbf98b610e561e3c384836f17f2514c2ff8c072fea2ff21b7c36f2fbd5fce3c78aed0f1e5f7c5b097e306de4f8434d872b0f261dbc3b289291246234c837963b21c20f4c88787192fe55fd688b85f710d624dabf9c76316522c3c21f971506821a62bf8c5ef2f855fbe1c391812a32074c892569783464bc247ac7652d2d1b4e47a86d28e771cec37657eda0d618dc79d4b6196c25f96bf187932fbe1dbc2f09754a03f1c6c11983db0752407c1b757e3afc65f92bf5c2bf220d5fa6abd8748afcf4a9c38457e3afaa1c840ea87892e5616ac0d181d50b1e06ac7cb57d58c02456a5b0c78f158a44b43c78b611685583e3a384710d854356380915096c35f845b083d32fbe1e3c3b783dd21aa5f8c57750d58bc25f5489b4c118bca429a5b0d7e12fbe1e3c3b7876521aa5f9c5b09085072a3044491906f2c1d30462f087ca96c31dbc3b08c110bc244ec37b86f917f21c945b057e7afbe1e3cbf1d60f126a1ff41b7560fa26e2cf286ad7e321aa1784bef50d5afc25f7c86a81d50f1e1dbc3b2960f2fd20904975908507260e540b187cb124641bc8bd85ef0f261dbc3e5892d107e24a4469892b11421d8c55692290df22bfc23b9069014a0fb40cc84a70a961e9ab07d60f0f1e2c3ab07d7e121aa07543c797e72fbe1dbc3b29085072a0c4c3e5892b124623cc837917b0bde122c39887650a36583abf4c78f2fcf0f5c57657e18f1e2b120e0c7650a361c8ca4590970876024c083816b005e0e2c122831d0381583e27b842f2c1e1a2286ac78f21aa2b125cac36f17294356bf097e321aa5f963c78b42a1ab5f7c3ca878f0e264354958d2b115d943563b297df0b1e1e543b785d30c26))))) (q (q (q (ReplayFast.packedGroup 6 0x41bcbcc8abe937f1f841b78c550de20b1c3c9876f16ee1f841b78c550de20b1c3c9876f0e320ed45c892ca8fc31f8462a828d06de1bc416387930ede2c2438c97608fc33154146836f0ec65cd43f08163137d2b169c39137085e24dc2bc88d325991f8662a828d06de1bc43b78763113e173c89d8b1f11ea2b9a146c3d7051a0b1c0d6836f07a61f845738c39210e1a741ca8ac512612e461ec8abe96ef2e9c38d83d92ec12dae07180dd04b923c63c9839d174119ae2c781d483e71bd48c841ad835a19ac0f982c70f261e345e1474b8f1a2eea335c1ad0cd607cc163874b172207543c9836f0f1a1dbc3b28763127224dc8f088f3116a234c5b58b7717462edc34e87130cae1a0c5dc90e1069a079c61883430bca23c41ee889f175d2ede6218c930e0214942f284850b0e14cc8d884bc9747106494d931119252dde5b5893923c20b1c3a58b9103aa07cc1b7878d28a62c1494d8b4696d70b1c3a58b9103aa07cc0d6893923c21c7c49b8e9516ee0dbc3c78b6b0832473434d869313c62e8c2fe903e97470b1c5c889371d2a06b40f9878d11e22eda5bbc76306de1e343b787610e0214942f29453090a3044b10945d0dea2dda5b5c1ad03e61e3447888f5174523c647883bf11e21c0c38d89390cd607cc163874b172207543e0836f0f1a1d8446f8b151dc62c14b1094530e3e2cbc5a38a178b0e14cc83948f19272216c0f982c70e962e440ea879306de1e34478411588f611e40e2811491e3194c55983d905821bd4117907b08ea0ec4b76825d160a027c38085252d8519ae2e781f3058e1d2c5c881d50f2606b4335917b0fc61c643c6876311e223d444f8c6091e3227cb69466b926e234c49c88f323c206b40f982c70e962e440ea879306de1e343b787650ec6177c50b869d11e2195c5dc87a32df60d340f385470dea0d1c33593e703860c8c1df837d18222daa50bc9371722177c0f982c70e9607543c68b05168e514c74a8b2e94274bac1df97ee835b07cc0d6878d15e5159637887930d3a45ec49c8937126a478446987fd03eb5bec97641f3972207cc163836f0de21e4c3b7869d22f623c449c893707a6478446996fb262d07ce0f982c706de1bc40d6874b172207543b28aef14260f4c1ec91c912f62b1c842934f076a1594189831d02d2059cac38b2b068a0d0cb1987110e3217f409881f5005e449458891cb142b10ec27b4a13858e2e441b786f10f261dbc50948f1a2f631dc49b41f3858e0dbc3788b9103e61e4c3b787650bc25dbc98b892907a65d7a0f9c2c706de1bc43a58b9103aa1e4c3b78a1503e60ed447895872efa1c6455e41f38de21e4c0f94a1597221596163836f0de21e4c3b785e12ede4c5c49483d30ac9284e2f0931691e317842bbd755158107ce38d83b528dd06b6163879306de0e6c5d082c70f262e443b1878d0e9607545fe88c10fbe0dac63283e511e206b421792b7119a0dbc9f0869b239a07f414688d307ae1dbc3b2934d0f4a1e8c49a834d06aa0d5c2c9908f2d2607cc618973d18225b2c5bb41f3a8a604c42bb8a15142e284c028867f0d6a472c86780cf1012202c42788ab03e614447e148f199460b1c5c8874b03aa2ff4469876f0f260dbc34e87a30b0623c4389868321c210bc3c68b2f1c7b1d8ca1a4ca38f1a2d1a632c2c717fa31943c68b4718ef234c47882c706de1d945dc96890cad319616387930f1a0f5c63287eb126a423c3b1874b172207541cd8bfd11a60dbc63b856519461b2c379837502c630445824ca38ec61e341b782c70f261d2c5c881d507360f5c3f58935211e24e43298acb165e5ab4b98816308ea17f42e64c9f84664ce263bc2c70f261dbc3b2963a98cb1e341638b9117fa234c3c987650e261c6438d8565165e2b2c5a38b1522de2e6a5fec3d7126e4d325fcc48b2c3d159616385870a6615925c8c2c70f260dbc62a8b91174231541ce8b9198aa2ff41da8b90974324c4491906f17412e46163836f0de21e4c3b78765126251bc49489230e261c6c469906f15de2fe45c84c558f1a2c8a5fec78d16460b1c3c9836f17fa4bb4491906f22f61f8c38d8c3897fb173c163836f0de21d2c3c9876f0ec62c6c1da946f113e1c645844bb7a7c22eda5d8d68515d122e6b4c8ac08e972ec41b7874b126a1ff42ed92ec8e972ff446988b9058e1e4c3b7917b0fce5e643a58c3915cd1d2e3c9858f0e965f5a61ccb1f11ea2afa5fec36f0de222e416387930ede1d84494893724fa507c96d87e315f22b9c55387112c412ec645c82c70f261e345798bb1126e2f0e8bd9799168e2eee47a8aca97630b1c3c68b2311722bcc4c7898b0f260dbc3b1876111a6477c34d869d168e1c7c47a91ef1596079c4888ab30e064bacb2f83bf2b4e493cbf748b9858e184c3c987df06de1e243c6876f06d622e449b893511a61ff45d68b230b1e477c1eb87a70d361a741a68b4727c20f9481390ed117640aa5d6c39d126122e616384d58f262e82163c36f17fa0b1c45c85db25da248c83790b509aa0ea45be82c717fa22e426a87890ede0dbc37883a9136a2b24309878f0f1a1d842f785f50be62c4c59697e521352e861eb87e689ab1e2457882c711722eb42f985f517fa176c30987890f1a1d845d08b1309aa2cb25d6cbfd058e22e41b785db25da248c83787890f1a1d845d68ba1170a2b225d0c6130346) (ReplayFast.packedGroup 6 0x21c163836f0f1a1dbc3b1945324520c842f784150ace1af63788667119a24a4b4e456798ce32c450b8c9686431c04190431d8f1a021c5a783950e020c4c1b7876f0de224c449591e10cce105418e83218a4a0c7e24285e509790c761b78313072a24c449488d30ec2021c16381d523be1e54869871f1691023e3728701011e02b4b004317937e4732189c56706de101437882c70d3a021c3c68317188a31fc2ee8313194219aca0f8b9b1256325445095c9179a318a189c40506de0b1c34e80870ace0c5c6228c7f08321e3c3b78763063a318c391889f0bfe122c28d948b09ee55744f183b52ede38fc49591e106250c76202836f058e1a740438567062e311418f8c7e862f0c5c2028567051a0dbc34d8087058e0c7c5d18b17267a2cc218bc3170ace0a3438f96c9080a1a6c043876f14920c842f197571256216c18e8b730d7a284cb2f46bd880a159c14680870ec60dbc32982c70d361bc42f1876f18064f845d986bd2252058cb9a8c4e864310140438567051a1a6c3b7870316e64b6c495885b063b5bb43a5431790760b1c2028567051a021c63c927d125a20042eb878f0e3e1a6c34989e323de0dbc3c685ed207a198c7db8317063a0c848738fef202e3c0c38187a103061d7c3a048458e821d0c07b852e90771e3c38f869b0d26278c2b3828d06de10143c685dd13b91d7e28186308e974f845d94567858e0dbc043869d16921a6c2b395a28d9f1e5c95b45678f1e278c242869b0e021c7c8f786910ace1d1426081fd2902099cba345678ec61a6c3c789e30e3e47bc24287010d22159c2e785250a0610140438b2506de1bc416381d50cd6507c4968801034618c235ecc0316a62eca2b3c5290e02121485384c52b5a099c5e244058f1a021c5a7431f8bba11dc1b7841909261bc404382c70f1e1d8c9768ba31256478445091cd2536129cb6c95c90d36075420283b50626278c204842b085a48bc2b3431386de0b1c8e6841920020c4c18f8fe51dea1e8481d864103023e022b3ce3d2b463252202c4c9207a278c204842d208e172c03c84d1251a3a42146c087035a2c1a11ad2a72a5506b657c836f058e06b411a81d5036a224c49489230de21efc329876315c60a349418abb16a608cc0b185cd08ea122c47c871d15ed0a3639385ef0c1621ac57d42358e4e50fa0e7c39d06e906d63c68b04835b1e3458281ad010e06d42e783df2fb656c20dac5e1185906b60d68087160d06b61ef8af9058e0dbc9ff85ef0e4e4bb4494886b28ce2bea08ac14f0af5021e0d685ef058e0dbc3c687650ec61d84043898b131e045457981cf168e06d41e983d925d62b2c559908718ee4d3c1208313063a20ec0b18167068658cc0f38be30d7a173c39283ed21a641a458241cf810e1e3408a8af3131e262c163828d035a17bc1b787890ede1d8c0e7848b176e17142e68b2f0b9e059c0b485870be614cc0ea9229160a2eec940802f0d3658d20e7c0870f1a06b42f7811515e60b1c14687930f820dbc3b18b152eb21c640ea9229160a11dc0e789392f321d2a0e7cb050bbe1bcc32991e1114223549a89171045a070c9588ab2822b021c163828d035a17bc3c9836f0f1a1d8c1eb81b5022a2c54bac871903aa443c9148939160a478423b9739239a5b34565411587ae06d43948114836b021c163828d035a0dbc3c68763168e2b145d74115835a17bc3b1848b0b8a173c3c68087058e0f5c1468789176e2cbc2f981b503aa48a45824087858e0a340d685ef0f260dbc3b787630de2021c1eb839d174244e496089b512621c640b1892b0b9a4784242848b15ee2af45b08b10810f0dbc163828d035a17bc3c987630ec2021c11a92ed1252248c469906f2f32045491481d50be65c148ef869b11724f8458887312e890456163879306de1d8c0d685ef051a021c11a92ed124641bcbcc8929116a24ac479885b114247843b786f10f1a1d840e78419253647349a8869b0d4e00dc5d188b927c22c445778b2b12fa237c84d90870bda2abc1ca861322e202941278114839f0b1c0d685ef06de1e343b18abb15c62bdc398848b0b8a17b428d84f7085e2f0c0e742358b9e17742e2848509162bda043c28d0bc206b42f78763058e0a342fa81d524521c643c987c106de0bd4976892b1252248c8379799221e021c1e98ae3157631dc0e7c8f5160106d6146836f08321bcc16385330b0e1e4c3e082f50ede4a043af854f0d361a9c45b88b10d264784450906f117a10bc9a8910f0ace00dc3679171080a129c05087f4810f22848f086f10ca6106423b96d1239a4d4425381b5049e1a9c04381cf108a08d25e1c69d11f92eee394878f0ec610f4209943d0d252776249841913b92ee61ed8aca976f5df499e97152bfe517a5d7c5ef0f262edc34e9137127224dc8f088d3253643848ef8baf15f52ede2f78b471656161c2f98b9b03aa48a45804bafa4520752562c1ad0bde0b1c1b7869d0f261dbc3b18ac49747161c5cd4ba1873a0f5c9654b9b88321c2496292f897231a74a284b7783ce5faa4dfd1db0e111f862e792ec851b0a343f08b1a851b0b1c0d6879306de17d42f98c55051a2c2455f8b192f32426c49a85cf2f810a361b78c550de206b42f985f5058e17bc3c9876f051a2c2458c909b0b9e2fa489d8b9b163d1f864df87e106de315416387930ec6227c2e792ed1246)) (q (ReplayFast.packedGroup 6 0x65449488b5125647843bd86f708322e549a892c70aae083c22f81c70a6a14dc0a490ee93bb1c3c8b343e188320f824dfd119010e1db429f9461005d26d62ad855f1e4523d605780b50e0654da472c3f507de3ffa470c70d0fb9236e2e897a091ab14142eb9052917305449a44805aa5a2014b0d48b7874e08c41ed862f8e3618ba43bc3ad1d7921be0c08e2e90d717d4589460d9146183242bc463088920ee16e877d28c91fe63a887c8863b1e7418e47c7810e1b9c24896e28f1f5ba42e646c9810e14e4305912710ad12a63cc87ea894712a436484a28f1b196c32c86c28f131decbb7475f8e12476c9a846bd84620e9c1eb862f90de18bc3a893b48c5f443c3a6886e8c1b194c3e182312645181e11281de8acf54dc05644cbacd604921b7c71b22d6159c43e874d285d0c7638a910485df048c531936a858f178c37b92b8853b0efcb2f82e52642539c8c7428d811a00ba0fac71b07b21faa0e7d6032c1a582c3e441b587360ed460a41ad810e00fc01e8328810f07d416381cf010e1e343b182ef035a5f3c2e781b5051a181c0ea428d8c2617b20dac2c7039e0a742c3853306de1e343b7831d036a0a34940431d8b0e1e5c3788b9b0f8e24a446987a30d3a2c020d6c2ef058e073c14e85870f2e0dbc3c6876f035a18345cd8c1d063a132a306cc61183e1a74472929a835b0b1c0e7829d0b0e021c1b7878d035a2e6c58a42ef858e073c14e808706de1e343b1973305de2c54393979103aa224c35e892885df0b1c0e780870ec65e440ea878d2e660bbc1b741f586de0b1c0e7829d0b0e18343b7862f03aa2e6c3fc80870ec65e440fa474b8bc21f1a35ed5f310d518be2c385f10ba6224c49688012f85183616381cf0f1a1af40ea902d0f1a0b1c0e7876f06de0a742c387f90be22d1c74a88db0baa18aa293c4812f25135e02391ae853b0b1c0e7829d09971af40ea43758c021fc214ec29d010e1e341ba9737165d0dd61b782c7010e073c14e858f0ba6224c49688012fe21fc214ec0870f1a0f4c1ef83e309ae2cbc565860b053a1e3404381cf09962bcc11982c70c16163c309836f0f1e1e243b287630ec2132438e83750dde1bcc58293f50e42058c04d9681205a05ac1cd81072d5a15ec5af8581068e21d443b84650886396443088010ebe488a265c5cf0ba256cc2428b0486eb1c743e182330ca60dd40b193f50c1a2c121bac71d0f8608cc309865306ea235c816839b0c5618c4b5684cb22050dd611990b507360dd226bc1cf010e0b1c1b7831d09ae149c3178ac1158e182c96e462f86de0b1c0e786f10ba6224c495892d10021efc2c786530ec61c7411988d508ea2d4c0b197f10b99149e1b782c7039e0c7437885d3112624ac45095c903ea24b440087bf0b1e021c329876115de2ae4393871d21a608b40d188d50c56132c31844d786de0b1c0e78893124642d449488b5063a174c378858f010e1dbc29381f508320c5c26b854f0d360e543ae88b92eee2ec2293d73315ca2af458596f116a5135e449892911a622d42e984191752571a266c72122bd0bbe58a831d16210a768ce8b14851b1a745a341f5851a2c020e7c1cf0e960b1c62a88b710760dbc37880870ca61dbc57c8b09175a248c0fa8abf25060bbc2f797a51631073e1b7808718aa0b1c45b874b0e421d84869822d039e1dbc1ce89311252234c58c858b053a149a0e7d46707a6073a14ec08710762c241638c5506de1d2c1ce8931124642d449488d30ec21c84869822d0ede1a6c34e829d163e1e9c9f08757157e0f541b8429d86de0b1c34e869b18aa22dc3a5839d126224b4400892b10c21bc43df80870ca61d8439090d3045a2c7c9f08695157e079c38e83d5053a0a6446a83f7099a135c31741cf890a4fd4ad981630b9e4bb449190b5039d1d2e3a58ae6917b1a7448c48b78d7a2c6a41dd733010d1fe63cb84330e2a2e423a5c78d0e962c8a3f0c38728e91d2e04382c706de0f7c35e87f10bde182c1da8931125a200458d8b190346176c96c46bdafaa021a341c3b503465cb22b3d2db228a45aa047c1a31f35021e04780871649149e3cb91c083e7194c0f944058de647342e887f886271c0c99441f58f864e2a0e0c5e5090a0c7c26285272b59023e189836f080a0c5c1b784050de2023c1898087058e1dbc1468c450f2a0c740ea81c111c6244c49181f4863b1e542e99704838323841638087011e0a346228795143628641b7840506261e343b787630ec20c7461985fd0bc24bb4495892923c2234cb1787a30386160c71e857b085e1a0c34387150e2e079c6108ba50382122c1ee85672c2e0f3218ed0e11232245461087fd0fc2227a047c0870f1a2d3c16386bd082a0c8433581d506de0c7437587010626021c3b787630de21d2c2e9941f1252248c49688d3216a20048ef8757011e0e54375822d0a0618a42f785cd02c60e041bb8af48d7b0c4c163836f0ede1af40ea84050de24e84a0f46bd863a1bac37287010626021c163836f0f1a1dbc29294530bca130c35e8c972e3e4384133891b17164784b5446bd86260dbc3b786bc811f12f404784c08acf0b1c3b787630f461e942c1834d2cfd0c7618e87612bae0c4c04382c706de1e343b790d30e221c7c2b38b4f0e9719ac0ea86f1283e174c495892923c222d4469962f23be1eac0e18755069a56a42a945678626) (q (ReplayFast.packedGroup 6 0x1b6c67383bf05120c54a6d4ce7951a08d46b68ce7038a1ba436d94971aae0a141be82271b1a07ac35f83632aa9363666a816f1a69339e54681c50dd21da436d91c907264bac9559497050a460c113834b02a202048b986bf19ce2b326b6ca8d0dd21b6c8438d6d156a0b3c1df9497050935b61259087072a2a341a6865b07a20d7c87d86f5169e2d245a68255aa564a9c32b4235951a1da411a83dd269e421c8e4953904aa434454681c50dce196436d865b1a9e32ec677822b195e1b0c236847308e2350c26094b91a8e30b624d8c2c995f0d8ca0e42558dc21b6c1698f2301d61d1a11aca8d038a196432d865f046a092c12a807900ee077c657831906be0f446b68cbb1a82095c69c4d6d8dc21b6c74880f50e8d32be37086db1a9e3a4407a874484ab092cb31825507a20c3c8688c81997634f41298d3884ab434465d8d4104aa34f211aca8d0dd21b6c11a8395076a0eb45c58bf505120a1c18a8a8f19de063465d4235951a1ba432c86db0cbe08d45478795292e088c5c4c1df061e0a1a547c15b1fc51e5637486db050a2ad211aca8d038a1ba432c86db0cbe353c6a0822b046a0efc0f5879503c20a123caca8d06c607146a786db05ae0a8c4cb8c32846b2a341a681c50cb2196c1e88b83170e2e2c1af86f10ef22e243ca82350f492a365478a8d291d31b610f81fe951b2a348ce8c6d0ec21da4192909919f229fc5fa4c6da33a2a3c54681c5072a31b413a8c81077e42646578ae09ad3486c6774cafa92a363439f86e70cb21b6ca488b4f16861df437887cf12564784333841509822c1c5ca8b24995b11cc3c64c8198da2a346404cab843644aa636d19d151a1da43b0964f07a12fce32c8b8b17ea30541cc8cad1ab12a3e547919d029e3f8a548c079034d2a3e8db86e10ed21b6c3a380f5151e30ac1a34a8f8db61b843a1874708e2196432d8761151e087c0ae87b90d852a3e37086590db6196c3a3874308e203d410f941d0d852a360e181c50cb22d3c5a1962f119a24a4a1b48098c8a50c2350c7610f7107163b0869b0d421edc0e246a78966109a352c3b32d1d0d5e32c865f007e08848d481de83e3196c32e85710889071687d86a1169e1da432d86f10ef22a1415f8c6d151a2a4465786a50d4e32ac5f983952a5624ac497885b10062a3c16a82d104361a8c5e383432d1e08bc1e9825b23620ff433181c50f420d5c06c8809109e07c46b4948d1ad92a3e32d8c6d195e1a6c3508a8f150a2d3c8db919d19561b8436d87412172530c07b814d2b252fce3b486590cb61d841928bf306a60ebc6c44caba0f629fa640c769059e0b5413a912b231e0d0a636c69d16992a3e547869d152d311eb7b8c46950b1a6c541c6db29811a8634d86e10db61a843a146a397121a745c346a1969e1a8434d86db0dc21d043518a7f876a367a351d07b1ac6198c1658daa8d431a6c36d86e10e8246bc11382bf169e196432d865f14fe2a0c6548cab0d421a8c3b88a851b6e1a046b9833903fe0a9468f930f19d22e0c96d892f10060ecc1a68d9f273a342407d8139025220bc8b180d307fd2a1632c8a85150203dc11387690cb61d8423191a7234231b42074c7f98fe1a7464051af857e0d345a786db06be470415191aea3831da432c89e9150a47241d783d32363485c49851af8d36469637086db0e8246d407b917ca33b1da432d865f068a23dc9dd5195a99a34e28c8d4f11a81463e37486db27060a128c1c6e90db60a1416782d5225532b665681cd171536a66d68da90936332a8b7c1a12b8a2dcc20c8b6c9af333d42a58d78a2db07346b04d879ac6361c1298cd6a2bf358c6c782fd1a1144a631d85c4a24f196432e957aa20b07b434251038346327287dc659168543be0d18d38a17b03b49fc50b98ed21d8419486590cb637646b18d8f1a120bf45f950858ed20aa41528342a0f7196432f826f20e708840ef48698c8206aa180c2dd0f0208c40e6924d10d20c02834c6e70cb21b6c32e8469208f130c2155045820e544a673cce71b4a0a5c6b84ee39dc62cda81fc6590cba353c3d9957b29713f0e238878c97e72fcc5f7869d17e13ede36f86e50e853c8e39292569dc7075463c4e939d263cd40be8e1e9d2705cc0c48e0a9c5f38bc76581891bf138be0c28e2e9d2303ccb314e8f88de472c2da4e8988de4692344d17b22361a2272ccf5f1c3e094c7b34e3d83aa2cda717c18f1c3d32c637c952a99473e6c829861f20b932867cd90590c4e414a64bd6e50719325601681fb088531de36c95ec98cf335c68481811aa130c66188e4a98cb0f448434c6382323b42518c1d5146131563128623209d313ebdd8912988b19ac3d34c3985da1db2619c6bf0d820202618cf9b030205bc78193cf1ead30868288e8f09a2411260fc433208d307628984f898233a2426c904097fb415482484d11d252fa629c947297c714e42c04bbb8a722b125dbc06b00ce16b25d8c72300a2012c240916c975f391c7a981751dfd2eb63ca90fa97531c64bdf4ba18f0a4a3a5c8c6b10d252d861dd930d2dea0c125afc3b30df20f64ba182c1045e0dbc49c893510b61ff412e81890f992d4e3c2909e958b01340288580943704640d18194942f021c84f4a13aab24a5229bc77b2ea914d62f28513098d0b1e29c878e838f1df49ab96f52edd028608c82c7125a20fc0cc80a10146) (ReplayFast.packedGroup 6 0x2e0c8d2873f0d7e1ecc54691b9296252a40778b8122de04946648cfb0302350a525c1b504aa1b6c37087430e8e197c32c81a10ec244bc0ef87d514964aec2969403016a1ee41b18d87151b26c44d98c32949706d412a86db0dc21d0c34d87470cb206843b087d7149603d4075948f06be0f1c79194ad150b2e0464e8bed10b22efa525c255036a1b6c37087430d7e1d8489781a10356523c1af83632a965534862929f149629bc5388c32949706d436d86e10e86523c3b0869b0cbe19640d0912f03be34240d1903f19022dca514c47306ad09560da86db0ec23b3412a49cda7ce4672423cd69107706040b78cec8f2b196c5c38b6d16f22dbc2198da884ab06ac12a83c98dc21b6c3a18747291e0c3e1158fc284ab0954187873f1bb10c3e37086db061e1d041abc2290f190c3e0d586e10db61d042398b8e84ab06d40d08a8504aa1e5441d830f03560d5c0d182cb23290c3e0da81a10792196c32c865d0ec24aec63f8f6508560c3c20c80a5199120ee36d81b50ec22a143ca87d503420f2432d86590ece1974654883b2576146c29586350c7e3d94187844318ba15e40528ccb0866324241dc1ab295a0d5a3cac69b0d471b8436d87408793196432d86a317050d5e32c865b271d0c3e32c865b188e310212ac6590cbe41ca11acd5f197a126c6ae41c586a647aa0dac1b5038a37620dac30f04aa08d454686590cb608ac361879508e606d45aa8c82836b2a6c87c939d0ed21ba41c881b51b3d0c3e12a8a9b046a2a3437086db061e32bc07794ae861f0954546835f17ea543411a81c50dc21b6c187937d06ae366a187c255151a0d7c5fa836306c22a6c11a81c50dc21b6c87c83c92a760c3c0118745107603c4aa6483b80f2148c05743c98dd21da46cd8391072e305212aca8d038a08d412a95170cb2196c41d822b0d864e7403583c91b3d20ee37086db1076089c3a1483ba73a2e2a1e4c6e90ed243e41c881b484ab2a3412a83c90f2a20ec37086db2f1920eea5882548f2b196432d822b15250f2612a8235151a196432e836106be0d8caee8399061e55ec5d943998dc21b6c3a343578e860c3e07782752f721e541e4425584aa2ecc11a8a8d150603bc13a97b92cc64d3c1e64255846a2a3437086db061e095435f87b306ae0e643a343578d7e0d8c11580ef2aa90c3e1878a8d046a1b8436d83570d7e1ecc1cc874701de09d4bdc8795a69e598a1ccca8d046a00ec078917d16aa292a1abc30f151a08ac11a86e10cb21b6c32d81eb0d863f0c1df80792b5a4d3cb318746861f2a3411582350dc21b6c18783571f86467c3a34357861e2a341af83ca861f2a34115823500760d3432c825506be0d8c35f830f057e03bc514917d234e0b3c4f489b313f62d94180430f951a543411a803b0dc21ba436d82830e8e2d940788d7722fa20ec16092551399095611586e10ed2196436d865f0ec207ac7e1832b26fe1d1a11aca8d0cb608d412a879506b60e6418a830f2b02211a187c357151a08d412a879507320c3c5d9c1c517170ed46cd48478cb2196c42386c286af197c32c8a8d046a09543ca835b0732077c1878313038a196c60a8bcb07aa2e2cac0835697170f946d24357846a197c32c8a8d04aa1e541ad839903be0c3c36d86e9050e0d7454d8357062a211e7e1847314c10e66546823504aa1e541ad81c50dce196436d865b108e2ecc9ce8bc10d863f0c23684c117922e2c60a8c49073233146c8849b1b292f266cf8b65873a0ecc5b24bc199aa35846cd825717160e745b24bb3908e08d412a87950ed21d849044a9388da1b0a530c6e70db613046e08cd71b562d546164847951a08d412a879506b6071437386e90cb21b6c32d8285059e211c361846d0e7e13045308a9307aa0f946d34b8fa9523b8a5aec6f117292d56a5d8d0895272f2c5e08ba5062e2eca530cc1518262fec18b8c02908f1ba436d8285059e08d412a8795151a460c12582f5038a35846b88d53270206cc420884703da298419b8da507aa2bd2530c76907ca0d2a3caca8d038a1ba436d949703d648041e4879517e5095611a8a8d038a196436d950d06c20d7c1b1825516aa092c1e48bf30766366c6ac86bf195e469c0e689e894532a341af81c50dc21b9c3b386db0cb61ecc657873f009a012c02889e9152627344fd84fb0afa54b45148a612d5621d25aac235151a0d7c36d86e92a1a0954900883b951a0d7c0e286db13660f245c58caf0f2b4dec6cd42558dd21b6c12a8795050a0f245c5937b1b3d1e5632c80f305a60b5c1e48b5517062e2c5ae8b6507aa08cc378937b107633140c48d4084ab092c1e48bf30766367a11aca8d038a08d412a8b8f06be363454681c5046a09545c7950d0f2a0b5c55a4b8f80f21ba432c86db0cb6529c18c8cd5171e2ad416b9304971f01dc32c865f0496077c6b082571b360c440c08d0684ab35b4546834d038a196432d8ce70496598c5c78bc9058209545e04bc98dc2196436d865b1b0a08acb0742558dea2f2c5e38bc9076609525c7ca8d0496598c0e286592a1a0d7c1b18e91139627345e08b8f186645b2748ca8d06c60d840e2865905823a446c286bf234d3a46546835f038a1b6c42c82c113d232bc6c24d8d84961ba43b483d10722435ca6d4ce7951a1ba436d8ce7007e01bc4d88289050a0efc151917299cf2ad411a8a8d0dd2)))) (q (q (ReplayFast.packedGroup 6 0x4f3c6964bed830202da34fc0b71b560b2c4fc869f0302535a52ecc5b1b551a7e05b8dab059627e4a58807d279e05bc9d942cb9b560b2c34f46a7997a537c661469f9b56196432e86db0d3e1b9c823469f816e36ac353869f01c2037c64e8dbb1afa022c056818b1b291a7e6d58bed296201e4035865913c631fc35380b700820b3434f8a5d1a6205b46814a5d82e60614676469f98d654243b389fb297e196432d8c152b5a15f4a6481a118de2fec6e985e1191e324c52e869f0d3a567a637cc6b29a206143334c6b9b8606146804bfb8ec231ac3da8c6e97db2fec9e78bfb024a2fb405b8311199333240b981711b31339e04591bf059e03125e0c04d17812fb66738c7f1b561a9c37087690cb21b6c32f87610e8a4dfc19280ad00462fb2673cbfb02493326698818b1a512fee5fd8daa9983116c28591ad0b2d32a606f80d9198120362af880c808f01240238d6a8ccf199c6d84ca5828e362a64ec0e12a21324663a869d18e5320e0ea8bda855f1da432d865f03fe0abc1a24c819b8e34746da4c7fa24e36aa63cc0fd14c9317e249842a98af0a943b4834a816f02dc62b8d5098bb08ac8744c579b5633a45fd9412989301940d84c478dc21b6c1ab874697eb0d8c52b4a4b909e2072333cdc30abe34622aac5330aa902de6d586e70ece292c33380b729d6172a5f9c6f10ef244e205bcd21008602dc37086e70cb219743b08cbb0066211c0be80d102f652346a58d411a9227e462d83011f06351c27d8d45085655ec69f87bb09a2124c6a7814b0f422fd2333ca4b016e36ac37086e717e6311ca4689f918b613ec62f8c4929624f9c62b86130c6e30b45f2866698af01e4a7b4c499b5602dc6238c5b1892317c37389f90dc213ec62e95891b5627e4a468c7902ea333c6668c5719a531e66d589f9291a33fc6828d0118af134462b4c5f98b652343b395890af13176665817519f9316e32c89e2989336ac62389f91a5a02dc69584d1189252c262bc55b0c36199a624cd2b0dce36ac4fc86e109f65234697876700f201f4ac595290af234cc2ad866697e72fcc6d54bfb80fa52c25f9c0ed2caa52c2353c6590cba11a43534a4b816e36ac37086e70cb62fec5f98a4b011a563427e90f717ca292c60a87670cb636ac37086e7016e0234ac684fd21ee1604624865b1b5643dca468c2c98a737346d885611a31312637086e7016e13f45854a4b9b56292c623d0692961292e05b8dab0dc21b9c32d89f909fa43dc5258be597ca36f42688db2949736aca46865b21ee1d9c2bc8c03185a199c30986591b5619748a684288ccf36ac4fc85cf18a2292c3334c2d985a346a333cc57076a199a616cc2d0ab615746894c2d9b5e158468b4c03829e4d22333c6e10cb21b6c6298c570de21de43e7892b23c2199c34d874097e72fec5f980b71b561b8437387670cb635346778c0309fa351c87b84d31a8a52346a48dc50af2156c3278c50982b0134083828c9807196432e846913f2109c6a584b318052fee6d582cb17f5304e6778d4b1807063c65d4bfb9b56196c6a88bfb21ee45d430181aa97f72fec0d58637296201ac834828d020e347a5fdc6e70dc202dc27d87670cb2197409394b10856523403c807d08964534249857d2a52184c5258db71b82035c268850b1156231c6e5813f0abe374c2cb85e118ad2fd632c865b18be316c34f91aa97e736ac5f8c10117db52c403e811e97cb134c26c8dac97c31d9c5ecc04d00a215f25e5c04b26292f2625a85ec978303fc88c4bbf896a57ea542c04b1509215e32d865d10ad2ece2cb866b0b310a3632f865d00760a32152c21b054a44aa5c7c6f328852e2e15492aa970f03b48684b8384561ecc7e14b81811602b2440c881226d2de606980df19b92dce10f8fc296df1b8436d874701ea50725aec1a316752a6e03d81a69527039c9fc4a85807a197c32e8093020200ba530c15d241d292e32c865d0ec24aec21549e993d235124fdc9fb08be11746dc49fba732371a4fcc6590cba52924f4cd3b0d02353a1b1c3631bb126ce32d865d088a1824221485990b231e42f08ca490b3176c2ea8c828f2b157cacf43639ae61a046db43018622526212ad1951a9d08d63bf8b5c83e335e46bf41b58cbe19640da81a104aa1d8489781df0db61b84373876914960c048db919d25521edc3dc815303e252c439f8363186646e4a4080ef01d20b4c27d964f036a4aa4a5887610f7207c40a9865f0cb2068489781df0cb608d46548bef18ba31046d484331922167c09981212206525211ac7610f6e1a6c3dc86590cb61e5411a8bf117aa2f646d4843317ca167c5f0840515091e563b087b70d361ee45b68b6f0f2a167c5b98405170108d642c81cd046a2e921b1c6e70ed2196436d803b035a2a044d889e726f2073411a8a188603292c32f8659036a068412a8761225e077c36d87d50dc21b9c1af8363136629843a0925b236a03dc31f91a72a96553416c90f515260c04b9489e7039a43ba180c363036a1b6c3708741236a19643b0912f01ee469c4d9835f069a0afc3eb839513d246944fc830113cd27a64f4830113f52a4e0da86db0dc21d043b087d524b618fc5378a712349298612a8a4b06be52640da82550d7e52c439f81a10ec244bc1b18a930f662982549c0ef151b552c86249b386c60d7c3b081b5225e068432c89b11366) (q (ReplayFast.packedGroup 6 0x351c21cc0d701c6336c69e8b8b18ad0b2e00780cf03e256b40d08127008e10543b486590ec257846a58439020233bc2a682cb18f606446a0827904aa2e0c194949517bd10e6093865b051a016c02780511516336c4f480d50e7e34f20f8c00f024e011c20a86590db6197c3b081f10872016c66d80d51a7a4dfc39f825508920684afd84b50fa9112632c8b40887307c41b6c00f0dce1d9c01194ef0b950b2e0238d49029a151c42b8c710abe35120f8c127001e1d9c3b486590cbe017e6a380d701c6336c69e808b00b646fc9bf81110496017c0938d39054a34ec0d9805d019e0bd43dd938080bf52648ce405b8076197c32e8bca801f335c06d82cb06da11240a68857001e35ec68780db1afe157c0938d3d019e53dc06d80d119ba033c023841519ea07c40ba80a31a4a2244264928c801f46741658cd701a2049c067800f054a223c66d400fa33a112439f836d029a215c165812700b6017c02e80cf008e139c4478d491a7627a46a284030abe10e4ac18897001e549a273d19d0596049c067888f1a1505363b3814d0af911261658cd701b6037409380cf1a8e35f4447919c86db0b2c0679233024e3542165ccd701b6034406e8127008e105437386db0cb60b2c1b684490c8a215c31f86391a16336c69e8d451a96353439f82a50ac2127c4f484c5185d112606e8dc086db37043b386450c72336c27385808597335c06e8767059615f42bd86030d4e3702165ccd701b60344093804706da0b2c42689f909e6342c31e8643185a112468c49f9808e196c6a48ce31afe18f4321873f054a30b46e19397093e30ba426c047082a1b9c36d84c50c863542279c61301b60344093805b00be011c32c865b09e6336c69e8d450e7e0a94201855f13d210e46178c8d0ffe1064462859689e7011c31e8643185a11246e942cb86da184c66b80d101ba049c02384150dc21b9c36d84c11a8e34546d68ce11b72157c27986371b7a13dc16544f39b72011c6dd8449893e151c61142cb80be033c165928d1a590db63098cd701a2037402f8047082a1b9c36d865b0cba215cabc8449098234546708db91b7e13cc6de855d059634b45428cff0a962fea165c55d008e196407e8a651652106457d414d88c63a32093c05f008e036406982cb024e5394659873f054a335465f84e71996100c340814d196e27e465c80fd06da213421c84ff89fe532a426c4e7199615642b0855f19a6333c31c846f28410db609380d9029a32dc02f94e501a632cc16582a5197e1cfc66a84e719961a041b680470806012c0678cb5109a157c667846f09d127e602384e71996100c54295ef196a334c2b0884dab0a23fa0a6c0d9024e0b2ca72873f19aa034c65982a5197e139c665868106da012c822814c86db011c32c865b007e2974539414d824e036416580d319660a9465f94e50e7e33542738ccb0d02012c02387670dd21da432c865b1972213401e814d13f633141c88aef06da331c154955924ea15e4744822113f129763318cbc93f7049c06c82cb01a632cc1528cbf29ca1cfc66a84e719961a0402386590cb641ec4fcccbd0cc62cf2426c0d9024e210665c816d1969049e16580e1019e049c64e8b81011636549c883e91b451eeea038840824f034c0938ce889d346848ce4127824e139e27386a6824f0b2c27495e1008e012c87c87672bde305401d808b223203e4152873f0cbe19649bf865b0b021eec1668127030a33ac6828cf119e633f433186810ac23232093c1271a311eee165808b22f113a604582cb09d245e2353c65b0cba5702274c4e90d3f1da43b087670f1d1446201843488a721340944127824e016c02f8047099213a42738c531b6204ac201882f112a10d2165c0df01c22de46548d7d01160b2ca778d808597037c5bc8ca901c235f4165804b0076022c88c80f900b6114c26484e909ce360c6bd86190ac230dc095445399524efc5bc42cb8ece1da43b08d0f182a52dc3c740b788a6458a023cdab291a36ac32c865d2af636ac16586590cba538c02340638cb2197ca6c937f1aa5011e05b8063008e1eec107869f0402084c28894db20f652d467845118dd2196436d865f1aaa2e24a4b4063808e1a7c6d582cb016e196432e94e302ae4f3c5f894df041e32f40b78d22808f1a7c6d582cb13f227ec05b86590cba011c6dc806329c6055c66793cf1a5e4abc9f38d1680c7011c6d582cb0cb21974680842b09722fb46674047808e36ac32c865d00c610ac6d582cb13f202dc31384b903023332031c0b7008e189c34f8dab059627e432c865d29ae538c0ab8c5b02de3332023cdab0cb2197462f8dab059627e405b8c6f059636ac4fc89fb0d3e297402380b702920d3463f8c8f0d4e335c03188af02de27e466181570a22316a661c51119fd323ea758daa98ff0b2c6d586590cba2fb4a718cd68d4f00d401b80330d4e32d2023c04706725322637c0cf193a539404595748f771eec5f8cbf119a91eee6d594eb05951a7e6d582cb0cb2197434f87bb29c633523ddcdab05961a7c3b087bb016e27e432c865d085612e46678ccd19861e8431385e5166d1a7e34f8bf1816e36ac0c0816f1a0e2fc469a469f816e36ac34f818102de33dc5f88d268d3f1a7c05b87610f7636ac1658bed18de3404a58807d279e05bc6974c6f9b561e8459b86590cba17942154c5b99fe) (ReplayFast.packedGroup 6 0x1a6c34e93e11355212690389a287c3481c4d4436d87c2259c4fc83e11092259c432836d133e27b44b3486592ce1074424887113f62194903899c90cb1eec3668865146d27ee903899a90e3259c20e884907c2103c1e083c5133a268c4cf88711351259e4249207135d21264c583e1109227ec038806f12ce0bd41b481cd007e0d4c7d749fb92ce073401e803f18c628fa4b3c96713f3283c4f6c70b007601044fc496792ce103c4e889ed210e273a4f6c7bb0f2601bc036807100e60f5c05087e7126a423c97e81632149259e3b987bb0f2601bc036807100e627b44e883c113d60f5c05082e30fce06b449b834d11a61e9432b896693db01bc0368073143e29344f689cf269e27ec2da8a31036219acbe249fb8e16092c02081c093db0f0404387730f761e4c01d804105c627ec0d6834d0f4e247495d891313da28c48378896949b274c1e089ee943f092cb8b886510e30b8c0d6834d0f760f5c43849fbaf0e19aa438c07100de01b403980a10ee61eec3c987e7126e234c3d3866b0bd621c2424c41d07c21eec037806d00e201cc51b8a7714121dd43c989fb13b6103c1ca83c113e6028417183d7035a1f9c1a68937126a24f4469908f10061e9c97e83fb07f219ac0b681730bd621224fdc41d14ee28dc037807105ea0d4c1b4803d02323b924fcc4850bd213124b3c69b27c2282a1f0c98b07c2258a279c7730f761e4c27948658ee61eec3c9807100de01b403980a109d20f5c3f3893711a613ce3d286570d3613ca3d5c3d710c90f863d585df07c11eae0378073083a179c2da87ab12ce29dc4f083b7240e26b24b3c03d0cd63c0420e80410232276c20c903a8f5701bc03985e70b6a38f4036803d00820b8c0d6888f03465eba1f0c3e100e201bc03680730142374c17180870f550f8620e9207007601044b3899b07c2276a4b3c03d0082259c20c81191de5259e01e803b1352029408c8df49287424c3e483a7139d139e1a684e6927f011494948f9951226ac4ef81cd2f2922669a782eb229607f475b48978bea2ea2449cec51c3205d479748918c661fb242bcf5b05fe3da2426cec72db63cc2047c5d5011d212601e803b007e37d41298ece902302943fbc4191c7d1eee037806d00e201cc89695548f5701bc01e804100e64174ba085690b611ea621990428e0b10cc880467f879a103a29ac9f3083a27da279d3e1147513a61a6835313a6139e17181ac86db0f0c1b644498ca623e442a924c886f4a9c3d54255888616020d9ca5f0076010448e8a1f0bea0c8452640a1836602042f792832a965534aaa87c108921cc4245896304aa028409a89670be61e6c299896f086e2554274897509ce4f84279869b129a473417191fd035a47844c1834d1236161c3d444e7803617bc27344f38ca609549f081fd0d364734471881105b60b741a583dd12a113a64b38731083a262c274897b27c21abc34d89832fce4382274c01b0cfe139e222851b09ed02864b1825509161cc449f80310a72425c8a5909b02c625ec2e784e91316139c21b895502d61bdc84383950f9e24ac49691e1107e13cc4a68119014206644ba80a52216250a279d1fd264e260c94d897489d3426c84b848b0bd21074992895512ea250c0b583b7210e0f044a644e7a1361f1401d8041123a17b2224c95b12c611244c585f712ce14e42f785f512de179c2e286e708722534a298955007a5f22224c2550bea25bc2fb896728a6255429c85dd0dee11249a7908706fe058c1ca87cf125624b48f0883f09ce253404391fd264e547c4c18975253625ea273c5dd023206640529207128511262fa896f0bee259c2f7816b12a21f14a2989550a7200f401d803f0b9a1b7437586e708720ea44a692010232250c1e794488873021c17196a2886f00ec0208534883b1e2c382440f810e0b8c62c436d846e1c34a8142cba2124cd212ac7750f0648b44c141b38bde4a0c0d9955483df013c02586eb0dc60af20d9c1b303de07c64b585f712bd07be028804d0bde2f8a0d9c051009617bc24590b68023198c008841c83531184bae40b9a6e2021caa4405f84ce4ba2029d17b2212224a009c013206e1344818401389b2134c817400f9a3e1b9c3b38013001e014c31e86430b89014e0d58012801f004c007805f00a6033c868405f819e011c20a86e70ece1b6c25e93c90b95017613a83d080b7011c20a8b5480a746740298013001e00ec06786e10dce1d9c3b4865b0ec20174045805b02224efc062805f035245342dd815d025e103c27b405f8dc21b9c36d865b0cba190431b969109ee5954222405da9fa337406b8d7c80a7004c85e800e8027003c09387670ed2196432f82cb00be049c0f882cb1a4203f41b681271a42003c01d80cf0cb2197c02d8cdb01aa022469e937f0e7e34e4029801300a2215c23184e90299014e32f865926fe011c20a873f04aa00ec370865d009e32ac017934f15da0ea46a082752b7257ea009c047024e35142018d4f00a6017401c8d3b13d206cc00987f71132212421b80b903dd0b2e0078127008e105432c865b0cbe0b2c6a38439051a016c027805119b6035469e937f0e7e09544f48a748873049c1658d47001e04042248cdb01aa10e469e4449824e003c1658d472bc21d9c37395ef0b8910e6af08d4b19de5ee40c88d408597049c067843883e3049c06781f10596))) (q (ReplayFast.packedGroup 6 0x137c1fe403192ce06cc0188665038a1bfc207829b07425a0ca8182bf047627d44e7879307b20d4cbcc893d10060eb41fc43a1806206cc4b38665038a103c37f80c709e6266c4d687730f2647d432b429b8062259c332840f0536266c4d682dd0f260e8464c429b80625a0c15f896707b61c6c0d98665038a103c14d89e10f265e6449c8861220e079c037917306d61bfc3ef80c70fae1d948de429b857e259c1ed80310cca1c6c16e91eb072e54b41a98c9910ea21e43cd879910c224f452c8a870536441c3f481e723de44d439f8a2709a6403a0e2c9af152a5a0c38182bf2a06103c11d89e5038a27da332c0310366125c4bd89ae892f1bfc0f4c7850fad00c601881b3131500c64db8901006207a223dc1191d8d07a61e1839512ce07a415f847b13ea273c3c9835307b2468cba1447b857e259c23d82dd12b6326223dc96704661c6c1ed93bd00de00f401d83fd033a068c71789d90bce30c20f4c07100de0da437f841d12ce1c6c01d803f050a47c411686e50d3607a41ed87e511c611ec4ed89ed0f76274a23dc9670e360f6c9de803d007600fc02082dd19321d343c98a7708f6137c3348ed11bf23bd47658665293a4ee4b8f8497141d19a608c8a3e89bf00f40ce83f71e5a0bf476e447babaa38b423cc18107f507a64b381b313ea14d44e787930ee60d4c62787a4806324041e186ff072a259c01d803f00e61e14bd984ab00622bbc3cc83d92f3224ec49e8801100611e415f82850dca11ec0f483fa88f70afc3a385030b9e0d341fb87b90b06500c31889f088f3259c1ec888103d3068c2f389f0806301cc37f89010f0a5ecc25589b7083a0e5401d803f133a0a147db869b13da259c1ed871b04661f94471801900e2031c0ff84df00621e644748a0b239a28ea018c96707b61c6c11993b90fca238c0189743193224e43a882dd11e627444a089db13be11ec23c86690d0a07a43fa499d80e61bfc3c297b3095606841ca8265057e259c11983db0dfe107438d89ed09be4ee423a86ed0e6a259c1ed871b04664ef4a55921289bf006403880c703fe259c26f82dd19321e6447486f31415137e4e886f313b512ae38f86b1244212545c8947104ca1ed4348863f09be12ac4224901936e266c37f839512ce031c1ec89f3135a5ecca2789ab226e24d48478901133a179c037806d007a00ec4d281b1034648ac98d49f392ce031c8fa81b309e626dc4cd87810dfe1e4c32bc3532f3224dc4698656936f1bfc1ca89670e3606cc06383c5078247d427989b7133a08cc3f2891305c647f40d689ad069a1e4c3b986578f4a195c34d921f1355275e1ce862f87b618ba4cfc79b133d26a638f8b908c5f08cc31741b38366258a4cfc5f30fc5250e37e894292f71c0c15141b38366259c1ec8789124641bcba1895b8f26260a0d9c95b124641bc0d98967818e251a4adc7090ef61f1496d88f9054506ce8fe81b32f32256c3cd89d683671c6c02091e30fbe256c1ec97990fd21d543cd81b314a2280c37885dd08324b1a4adc95b0f325e624adc71b12f60f6424a86b1230e1fa44ad85f512de4ea42cf83390f79250e01f80412f0123e63808703133d23a602091e3092a29ca1dcc4190bba0ee2438c16b2b7521263bf86f511d11eee8e689d089e726bc20e89a8818f031c8fe84f28acb068c76044f380e201bc03680730142031c4248565240e26bc3c2899b10e213cc01e86ff0fae5c5c4ce934f023216ec782456590e2173c424856525da248c8379207018e1eec037806d00e201cc4a14871909213cc06387bb00de01b4038807310e2481c47c8709124641bc4a1c0a123f245ec4d548f9a40e267c242944c90e3212443848f183462202438c0c7240e26bc432c6ff2f652126424856509e6073401e803f18c52126063886513ca1e142b286f509e61dfc37f97b30fae173c1ca88491272478445089ed13a210649a8824f215121962b284f30efe4b6c491906f1093031c3dd806f00da01c403980a123f245ec4ef456592ea031c02091e287730ee48ed90828a871bec8b844f389e6031c8fe807100de01b403980a10f76274c52292071346424c495892323c241bc8bd8a3b0d5e4f8499d8a3689e7212427980c723fa274c0e689ed13fe00ec01f80a51c4113ce20e8a3686db01048f18a7a818f031c432898310e224a446984e909e5031e43280c70f760db44c1877100de01b401d804100e201cc05088710aca24ac49191e120de2ea42a1869b27c2289448e8a0b08322e8c023908314aa10e44ef45438f760db44c1807100de01b403980a10f2621c4491906f0fce0f4c49488d31256478443287710aca194c063824b0f8a1f04b5487a50f460d342a1854712160b6cb1d81ad11f121c61b680c70df2260c3b887c9072a421c207894290cb031c3dd836d13061dc43c9806f00da01c403992db1252248c469906f014245ec9a68ba907a60f5c432869b0f4a0d4c47886fd10e123c64f98a731132288a438c03f00825be4a0089de90cb00fc02093e114e60f8637e867a818f481c3dd836d13061dc43c9806f00da00fc020807100e60f8406389a90cf6500434d86ad133626ac1a987a512260284a2d40c787c2481c42487bb06da260c3b8806f00da00540388073014223c42b289ab03fa267432d91f704825a6c06343e1a40e21241b689830dfa1c041f0899f062e) (q (ReplayFast.packedGroup 6 0x1c8c32e865b008e55e420a84fb123a520467344f5802a5e8c79282290a2a1c8c240920b09ee5d140748467219e1d843b3878d0b4a48942bd44f3af463c9411485150e021c8c2409677097a03bc20a80472266454416c44e982b24f92194c087065111e623c866b166e1614596447996362c642c58b20889305442b993cc888b465c27a95ca886f0054ab3441d9c5a393c207c7a11c910fe640d8895017a003421a43e1806603443fd436186c20d0a1dcd5fb015e09dca9b43af8fa6499a1d0c10711cd0e7e00a87b5247208ac973437786924cbc1a2436da04239e426890228173056405c430586be021c175929506520efc8734303802a5cecb5142a3812641f2148c0f527f1097e14a82931f8109767388e69052239e20e6c39f04620b740e687810dea24ac494892310b6219c85a825f060a05d41bb42499dde060471b41c5838a3dfc1f58f6a838b0fdcbd541ad8e1e08f40548284818f514c9e440c3827e04aa039c24301860272038c5570e9e1542037c0150102468411487b680db005407b90c123421eda020c6fd0d6e57c201fc1450aba2ecc01ed1d511fd00c61a288f7068d006e00a804d23b1005e3598740802b031c4a380150062254200ac01b002e005402092ff07aa08cc4ba801705c606b41a681c50ee21c0c1ce8931236224a449182bf11a642d41b887570f4a1a6c8f8401b802e0054381801b00824bfc1ea8a7705c606b41a681c508921a0cbea8b36802b00c400b80150cfd00c601890fd132500ee7288ed3052e3b6200dc0150545006637584c0802f2534018899300da031c038806f06d2071400d89c7075e005c53b8931124642d4a9690fd13e9005e06389c70efa01bc00b8019007e010403886fd128619f451f81ff0eca0d1c1a1813507a60f7c30289f5166e174c2a2401b875e1df4038807306a6006c33089311252219c469803d0d361b0c3d2875700760c0a047c29527f900ee498892f100600ec716918d07a611e201ec01b06a600fc02091ec803700fc020801b07c225d200dc353011e18144ba803d1dca01047f2806f002e006c03989430b6211147f6854b026a3f9c516408f811e1df41d783530d36258c3358437275d071600a898a80db005401880c70082478c0368a99139229ec8f982a30e0626bc40283df13ed01b600a8031038a29240368a190e020a8a036c03100e201bc03680730082478c8d38015077225ec4d841c58082478c4ba81c5018e0054151870323ea09244de83b91331092600a82a30e061c0437791f30e421df40368073075e09244d18b950d361d24a1f9788849320141dc83df13dd071600a82a30e0247cc02091e3018e23e450489b9100a0f7c4f541b1892a1ac4a4d91f2802b06c40388015081e01bc24b8369007a00fc4e1825d038906c600a83f9092e023c03780730b6a103c01e803b13c2274c2c790151e02063472441af9f9238ac12b8fa8811f28c45354015835e031c00c8015011e0f041e2824923ea021c0d8806d00e201cc8fe878d0dfe1c848ad84f3181506be04780c7078a47d41d081b0811f06c41fc841d00e201cc1b6808f0d8606bc3e989ed2e661c8442241af811e0db40d744e78faa1c341e341af803201c406381ff036201bc1b48017211a04d41a387651815023e0d8973303621c9cb9586ff00de01b41fc81b1035e4b74393865b00e20db41b480c7003601cc22089ed0d3214bc3a3974704ca1bb42dc898314625d6c04784e886db0db40d883df09cd13ce3a3890d0dd9139e8f981b086db01bc03683f9035e005400b816b12de068c709841d12ea518c4aa841912c506c601883f914de01bc036807106da2a5c27389e706d20d4c0d881a31ed5139e018921513620fe406389cb00de01b401e803b007e47d41608edd1c5606c40c08e5886db00c45248031083a2a044f6836d23fa0fe4537806f00da00f402081b12dae159226fc6ff0bce5eca009c0131cfe3a042678e7c88eb021c9ea44498062264a1fcc0312f3e264a1d0c6ff0e421d0a1b6c03114321064524429b8e46146c2ff945684bb00f401f82f905f63b420e2c03d007e3ebc17f8ee483670b7464c40318062259c0d981c505361e4c12e89e5081e0e54273891e84bb259c1ec803105361e4cbcc893d100624d484781c50496031c8fa82c1036600f401d841d04ba276c20783c1072a14d41fe836d25fa05b46f5425d80620ec44b383d900620a6c3c9979912721bd411782c1127a200c42d824b018e47d41fe825d007a0db60c08edc853707144b3803107b208bc0d9829b2f3224e449a893d10b6423c401836d083a0e8453b89e1081e0f041ca89f52c564bf21d0c1b312ce07141ec803105820a6cbcc836d127a200c12580c723ea00f401d8497072a3b74b468e2a853707140d9829b06db481454a429b8f320714018824b018e1bfc14d944f23fa277a14dc6ff083a07144b383d9006208bc125871b018e005400c8a77150e278437a865b0e3e103c1e0839513ea0924b2d93b8838b00c412580c723ea259c16083d9045e1c6c0d987c1007e0eac5da81c50f320a6c20e86ff06da29dc54386f5100a073432d871f089227d47d18fa508ea0dec376436d8dfe107412580c723ea00fca278fa9039a29ca14dca9515120db424a961b03ce215442f91e8838b259c01883ab0496031c8fa82c107b2247cbcc893d1006) (ReplayFast.packedGroup 6 0x2c3cd8b2b0f262d143c282eb058e322c2fe94a31669002e3cc8793168a0bac0cc8395075a0ec48438adb155e0d7c005894103a6075c0ff960883331e643a687930f362d143448b2b02c61aa45a3834f0f9624bc401892320de114c3558aaf15b625f44bf82eb12f21d5c3aa8303056a1d843c38ac711be2cf458f871b16221bc40cc85f50fd1114e3cd8799165625fc17584528d57092c5a383d1210e2b1c8b586a503024b3a354c7990f262d1434486f515b61bd4354837d092d1aa658f8a6327850d3e4bf82eb038e2d1c3c28302838f178458f41998f9624b441f8929116a071c43381190aa60d441a78199032a115c06c959e8d131e4c3cd8799168a0bac1e991c90d121e1459589af06060e4a344c2eb07a647243cc83d9158e4d3c8438689056a2aba344c79b0f322cac12583d108a7021c181400b85c60c92004c205105a206405d80090016114a343c3db26b51a1611083248cf31e14358922128e25b2490987b508de057c03644a98e2612a2150c1a905425c242bc466d93c603922abd20b2a0e59da12ccb3703aa2c6a10cc2192d7d07ee38f86ff0dd907de0fb86b523dd04ce99e9135043e07ec21f87292d921aa42bc97150266054c4c58a030a0101c637d885b114202948454059816602d4011934080af1df45b040558d6e1d02003c59f24a1001635b8e66800702340b54001946e0ed44c08a370002000c2e785e10bc627f44bc9453145610cc2648037006a19b451a8787000a291c30097910aae15047da8a192a2a3bea002c66d146a1c1c3c3897928a628ac2198039008e17dc50f91170d121a6c49c81e70cf21d4c42d80051376001cbb989a0800f00cc01b8259057e5a7a002c78708661e7401c8047006600d45af89a1144a5ad46f882791dd1000e01c80470bc2178c50e89fd0cda28d43838a0e800328dc4bc89610c26000c000805500b200cc01c80350ef61e244958929124624b447988b5216a20fcb5c80710aaa06643aa875d0b32232c462884f110e1ffc41a81650cda001402c80570d56001c34286cb06e20f540f64685800a015c36881ed07aa5192003c00700b21a14343871508691b4600280570da208cc8824a379312137c4c04a31a65a0f1a516c5e72569289e29682d70e9128961af82e303b60d1c511d3e70651287e48c911b222d286601b8039206619cc7da4a0f8a26514c18f91750a2617fc2f296fd282e3072336c6f11262476c3364a0b806600e4b34466d806e00e43bc866c941344542534015802a2f02501c0151d1127fe00a904493f7005474749f9802a30ca364c0150d9126fe00a89be8f8f00543e349f7802a30e24fac0152c891f8600a87e08d53005435449f3802a462a4f8c0152fd927be00a931893db0054b3249eb802a3cea176c01505d9279e00a96b093cb0054b2149e1802a589a4efc0151479276e00a91ca93b300548d949d3802a57624e8c0152ba5273e00a91a093970054a3a49c9802a43024e3c01524610b3600a82cc937b005483249b9802a50b24dbc01524d126c600a9180935f005493549ad802a43224d5c01524c9269600a911e9347005491a499d802a45f24cdc01523a5266600a919293270054835498b802a44f24c1c015224925ee00a912092ef005488c4975802a418a017c015005d020600a8080901b04fc406496fac2225bc07a929506fa06acbea83e5265a1c9432094b310ca0f324b7c1ab034e16a499649679c6e094c7d8496386fa0f2a4adc779238525562cf864692a300542379188807f116c01f462d8bb618b2008c20f0021135e01b84d6929b1bccb6c424f8d96093a4a3c5592f8d1a0e38193a28aa31754341409981321542438c14f2a5114462f98870891b11342884073891a01ca1d9c3b3196122661ee88989287080cacb453b8a764f7a041c0d1010525060439302864b021c192432b810e0caa193c087064d1e460438790923f182c5dd490d8ec21d8c184475982ae05643de42df8eb20b7a480c0872155026e04d90d891f31c04bcd48f78e46573a474c7bf2da1238e04394048a8b1df42a248d58dba2dea446c6fd2c09220601c888c90e3174c97148678bc24b1a42fc01508e608a48dd4855881655ea338c0870ce11fd613895e28f7704e407d856107f2534a01fc61b007d0e76b39839d07662a823a8d09f2d5d1d3e39185150e0212142f4909b2cee12f420a8047282e54dc27d917513c65c4c0568e6a8c5b1bc40d1862c8e4f0d2c1a1810b2c791bd699693590782553c94a46838f064d9a33fc01502d21b8c24597028baf0054b9d9176853b0a74028804b09165d3a213c7850fb90a764cb829d12e60084035895f12ee175c4ab84270a0a25942e884192069175e242829d00ca0074010806b085256922b2c7630af90a764af89730bea0a7433f8051129e25942e994ff12fe45ec49a87fd26190a764b9867f0cb20a742eb895f0bea1a0c2b2429d853a007c00e8957090a21c214ec29d12ae257c33f88d512e50a76032801d0e0e5bf414e90c48d0710e4308467fa56a263a33ec051009a14e42be46698bc649ea332c149028e1e9a32bc0671891163e028804b1f1e398c2688f868ae718847c7456580a2012c6104557a45251dc242945325864664231846520c2131c324870f2b5d0396289928709f203949f84551802a0914ae84535af463c9428a87010902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345e0c28d169a53035c0718e72983b036c06e8fd2849309247bd47bba30a1eec60e8eb289cf139c1e54d279bf606047504d25841a081c7d04d23830e060c6fc4d1d8bc6178457c4d1b9eae3c0c0ba8e4a9a33062c7774d1783223dea689c15f0b59343e71797249a0f060471540099cca3c440048f609a070bc4017475b8eb62c6a679c5bb188925de0c88cc302f23ca21d3ccf3074e3c0c0b98eb28907131c38592b50986120c21440a9815225dc67d4cff82da060c7a44cfb8e1e09b43764cf78272050c78a43ed9ece0fb47e34cf59ba635440b98d36920b2414426817303123792679c3a702da06147ab43a7874e3cd2676c18f03223802675c17502ee38da60ec1811c152fb660e8bec96af0e6c1d683b116ad32fe06a8cbe99d31e143ec42a98552465a1f8c3f124c63d9c1f98fc698f331ec63c8f7699cf03bc0374cdd80d6019c2d94cdb815e09fca9b4cd59fae3b742a68fce999f09d47b24aed81d201ba426caed10990a5e7c88eff02da3d4a12fccc71ecd097612f825d052e3f2a665c38f0799331e76e816d1e79331677e8e4502ea3d42661c185031605cc754430b86164b2265fc13d0011006636f8018997b52342624c7f85ca5e9a63dcc7b18fe38d40b78f46996f05fc0c98dfc98f705c40c58c7a996b49642e6484190823ac40c08e08898b1b6c37384bc86471b6c37384c485cf0c9c173832299670df41e64297852e3ee2658c2e3064d25de3b4876712ed32a611c897496a305dc798407f80fe2d4264ec049008a3c32647c07900ea16c25a8c07b0b612bb64828eaf02de37d2481c90315da2d44b888ea2991b0e6c1da8af2908f068c575484182da05bc6fb483b908e32ec41d884098ff06240b98e0098f7061c7034c799c3605ec7984c71aa0a31be6a58d4102fe348212fc25f04b9318e0c081851c81317e18d828498b7068c4b94c598db61ba41444c57812202ba629c26704ee1bb2143c6db0dd20a1a627d5a5015d312636e930688ff1b6423f4c45989e31146248de703263b1a627cc4f030e060c0c58df4989f599c0c281891bd931260c88fe11c3531167078fe11d7929067648e1d02ea3cca223c465088d1a46134930087c35a1cb8583e10d2109f6171832883c706ec0f141d184fa074217dc6dd2d8d0be617d8eb51d760be475e466394824f4c3314c3988ca497a4bbc11112ed307606f8c1c97db30740718bec8cc7197c3b642518cc6094455643e1881a110205fc3e1238a02fa42bc04f0436020217dc85705f60bf47ae49fda6923cf24d0c9a113f930ce0a181451fd928ae0258a2a8163552c0584c31809e0202617ce732a663f42611cc23185e037406b8dda985f385c0688e609847036407080d31bbd30860ef8328983b3d8c72f8e6e97f70884113832897e324c43bc93a097df04f475043f1857e498c1fa83f0979705045e54bed81aa39825efc4b32a692036022880c9797051409c8f0e978304ec0a48e9c972b3e7c1fa901a816f012405b4b918e025ea25c5c55f14ad2e2641491fa97031344a99941509192dee5bd8fc504163eb25bdc20d04223e9a5bccfbd040a3f1a5bac4630d252d8617589ae96ab0294558490395da061c4814b5182ee05ec6f34aeda4324872004c29300112a662b5833c8f7705bc0b68df889b313643dd4a9783462b6254ac119157d2a260d18aaa950f113c26787ba950b59e43b64a8195022a1472584991c7d2a1624d849d20792a0681c8e47093e414a53dce7309a23f4253bcbfd09a6133c7434967841a08447d441af835e49b44b34a7386520f1a3fccf9b0326387a1d3cf9b02f23b2a1b8c3a704621be43fc83709197232c44b4a6f8b3e47fa535c0870cb64f5252fc3c3222529760ad80f5086d29660438b74916f1be445b4a558dca50fa501c04b1405046e09e80fb05f6046a528c0fd08b631e4335834e949b01442338c5c89ff157c27f95e8854f06e4153804f08da19cc873827312f65512524d41928d5291e1eb92f6948b123c24882ec947f179c9454a3d8caa1e742c28533117f10cc48488bf220128ee7558f2b0302380a51bc6db0fa928d60ba816f1d7d28ae0748080869301340278348944b013c10f8080943b3c140b68f9c943306a45a8842c941f4dc4a1d486f8efe1e0c5f746d18da238447b6818d1d7d1b4643781830da127f69fd90549377157c1a7425784ae198c55649a18c3e1874827497d92f22c5c59d85f1166125e674185f50be62c2a29ac66308b24e4a27ac4f50a6a53724b0c7232915232e49d88012159226649a87fd0f11221e4fc87bc8eef1a6c3c9877690df21bc77342e785ce077a427c08706be1eda41ac08707821f62416c2dd072e0dc23e3c48f0f8d1d4ebbd87888e9b0b8c1af83288e57060c70f46f58eea3112368cebf030e37ba365c41924fe4d420fec72b04820f740fe934f1132592c04982bc8d6b3c8424d8dfa8d5737e424d8efe844b089411583288d530f5c887909106e51a2637f87210e8119fe25984248ccb54dcaca445381ce54821a7c13f0b32475406141338a72182409942c781c21e9c3d1866525dd071e120934f07ba07bc33f41998cb21e1c3b6400b8f3206645a3800b269e2b1c38d879b16561a243c98b4505d61d343aa81c72eae24a449188b520de1fa42f78539058e17340438787090a2b6c59e8b1f16020464b6041998f32) (ReplayFast.packedGroup 6 0x1bc12a8ac510ca007c08f801d00ca06848629233060716ec41d42d39466299c20c8a0684ab01bc0d68a37035a01bc0d581a10dc21b6c3b085e904aa1d0c6b5874084ab1b6c3708c89008e1b9c3b387690cb2196c32f865d0ec216942d187b30d8227e4303825506064f3c9f390970c1e110c6b582d31a6e363c68f8db71aa2335c6e08cab1a4a1134957430386520f1c18189ab0b9901be2ca89730b4606b42d2830b2136175c19f94b10dc21b6c03788450f662dbca474595835a1da42ca91770c5e007400f816b06fa4722317c5a30b4a16540d685d7067e06ac307c6e10db61d0c3d9948e8b2b06b45de81b50cb6160c2e7830b177617bc4b2897f131e068c3bd879925c10c2e2f681ad0b4652c42d2806f8dce1b6c3b0830b290201ba185c6e10db61d0c3a38529283909565768a030e8d06b62d285a3035a095418587850b2a322c6c6430b84aa06b42d285a3061616564b9833a86172ef418585a30b4a06b412a83cd072a0b3c137833b13820104536895314e2271453344fbab9a13ea255c8792b79095612a84ab0f0a322a255c255035a16942d18539142e11ec032891f177612ac304829d0a5e1cdc853838121a512ae2d185a5035a095429c8a1708f6007405680210bda0f44242826504de5884a3e804122c2503a23dc33b07a10c2e29c8a1707a1095618585a31ada183c3c28254861706b415f85a50b460e546b687850dfe219418582cf067612ac4cb894912fe0f64478430b835a35b43c280b92d460c2c6b442d185a20b4c040433f879a0cee16a82d7010106b60d68b59067506b619d81ad0f0a183c2d182558a72182c2ca92dd15325a0412a41ad867614e4305891f035a29643e383ca86770cec58d833f0f0a14e484f833f067618bc592433f8676160c6b68b1b0a72285c1e888df067e2c92202c5db26190cfe5918b0915aa17d40d185db124a18aa19dc53908f61e1484f839508f61bfc91087852d460b6c20286830b4a0cec19f8aeb166a326456146839676101623d87850a72427c202847b0c5f169437f87852d460cec19f81a325aa17461eb83d915710cfe39287430e8e1ecc3608a0323360acc19f8d2e880b11ec3c28539213e11ec2d185a50dfe1e1493c840486771e14b51927907ca0cec21c912f0e4a0f1cab193d30d0510165ae81ab132e174439287431b0e10122e8caf5159a0f542e84405962e2c1c42295630d3610145a145d187ca3dfa23dcd990ba2235c3178539142e11ec3bd83950eb64cd4491906f16fa0f6456182b507a12df657e86f7179a2c3438c875b22761fa459a85ef0d625c3452c447b98762fac2f681ab017240b42ef847a94b314e4b18462f91ae17441ca8d9915d62ce43ad8afd07ae1dec37b913b0c5e286e59a91f91585235e2e88539090a36646b68a1721aa0f44b10871f16722cd4561879906ff178429b41ad890a14e42e683cb079a021c52c81ad06fd17466c58bcd1b3214e41ca858316fa285c2e885d3275e24b440097c3072a4ebc496883f0ba62f342f785f515a64e340b18a1a8ba32c1458a85d10bea420446e88d7114241bc46d917b1682581c5a34b7d9b461dec9d7892320de42d46d28b7d15ca49245714da58bea2b9457b83d70dee475c3178b1123f22af26d1caf3160a2c541eb85d10bea420484e91489b1736642c18f25090a14e41ca8d6d142e43541e896210e3e362c2e993af125a2004be185d30bea51ec58887990a6d362e58a902d168e17d42ea8d8a9b3335b429c8a1715c206ac05c8b5d2ee9365620a91e2924b24949864d918dc6124417d94ef0e8d363621c83c69b174bd48bd4d879e0e27e26c2c7012f050d961b280809b07046477a4c998f3232626c0c5e12532256c55646878bea0b743cc83db0d0e4244bbb4d7f8de22ab26bec025274d35ee9b28e4a9af31adcaef89f89a4f349c788430b84420c2a6bbd3711a1d35c68b08f26943b28747ac4aed80962bb26b6c4390795328e6518d6d1f22186482a4d6d8c2e18947ce4d6b8b4a01b2697c2eb1a5d309659b81d518492e067c08b811f1135a63a683c686ff4f5c0b5837f2d452a662b78a990fe1358647f83f9105d357e71f81811de9341e6838edc9abb14e485347278ed61c9a2a1c5df0a852fc63788bf08cf31bfc33c436f87b20dba6acc139282135563d9957c978305045e0467f88d219fa0fdc65b03f5149e391852693ff167cb5046c9923e1b2229dc04b13fd1226244853a85bf1d5c16f406d88de01b24f2c3dd13c9354e9218fd899a305cc0b78cd09a8f06ac6874d4383560e9a69ec9d30ed933eea9b8cfa935715bc4d54bf7878a46fa51bc761146d1f363e6877b17ed34ee77b8f4f02ea390269cc37d1a3134d699283c687db07141f68fcc9a671b9c37084fc9a5f43b41e34cfb99f6431268ecd1d160a177c5914c639e0a063c726490598c62412661d3bf2a0e55748df848126492d4632e865b0dce1b84be949ddaaba27748df49779a5e25dc5a88ec702e23aba5a8ccc302fe3a8a4bbcd2f12ee060c5a84d2f9a5e3af46618eec9a5f25dc7bb816d1e8d34b61668d4e920b37c40c48ef6909b21344828d2d1bfa063c7514d2d82fa05e46f34ced9ca637840ba8e5a982305e46764921804a06fc4904bfd9d263e6c725816f1ead29de53b8c1117f934ae3b283469a330f341e582790651345e68b8d191d95)) (q (ReplayFast.packedGroup 6 0x1b0a6ccd3c911c2323c327445988b23f6238bc6fb0caa08bc38b8d9889fb1c8c8df920b09f936f62d389ce9b774b7c0cc4db58a66219a6d9c2c1045e096a6d7d6df0e9936ae2928701098536a61da97cc9b4f0b3c392971e9b4b0f648b44da394c61cae9e4872a9b33511cb764d8f8f360f5c6c7953e8a2b106428a894c9b1f265c49a4d258f0a34926c6cf7b1c6e05bc7a4472bae1e1cac1244d79810e35e26c5ce4b202e06347814a199c7640a40c78ef08813102450c4d878ee21e8a6bfcb9b250a08d26bcc3650f712e3e20c8b8e8c1b18342a14b8f8e4a1c0c167930f0e8e1a6c2818b8e9adb10cc3674d6b8f860b743c190be9ad32ea488493549ac3401c801855d1e2d226644c91168e971dec3a54d4da58a50e2697c2eb192d0d2e10e834a83df124424781ef005d34ae80a8f1f0aba40624cbc533132d34962738ce899f71e6c49886f1125624a4a3788f311a633ea68bc71f0d66579423195a29a0b0f349954cfb8d3a2f0c2ad87a28e8b23d4381827519f61d1446b4cdb920a3e12669c37703fe43fc171834a999b1dc4a34935499570904b12425584aa1d1a61cc15918711cae0c6872a978b0cec4fc8bc4932f1e0c4cb4ca9a9d23502650c725059e590264cceef1ef605b47a44c73a47e3d9a62ac023015e2ff2623c3c326dd14de2f0853696ff07d45bf96ec98770d941e84a139c6e284c80b4c0d9a9a34140c08cd294772ec4a704a35947628d4708816d1bdd30067c38ef90302390a5ffc5e92c5914de3cd853697d7341c7b349c19a2e270480b40bf81de09c45464043808602fa5eec6dd0dc61d02522c5cd148a1e3a15cc2b922b92f6e5dc85ca979b2f3466d80b4979b12ec67d4bb98dba1b8c2429646972f2f045e58ec496fb081c1088fba9343091c04e48e596fa26844724b7d93423e5a293cd850a4e4a8448e4b718d761ae404041bb837641ca1c1c0850112378a088d40b0706091c088802e96df03d44474b638d6231b25aecd2b0f712d663d7876c91cb3e7430d8f9087d323947e483e91f992bb680c83f51fb12a262458ca911e129fe07d8a6494db1ef43dc878728792966707817d1e51284e0c48f7a916f2bac59d8b39155622dc56143b981ee0ee2503c1d1140703c450195fa87730ee46298a03a5d24f724f3c5190a3e43a24f0c55f1ac106a60d4971322e92716adc90c48ff31fe40c3818b1c95270668b8f9b03063c0a4d8c70b2df9238607893c88fbb1dec3bc877d17b91eae39289e68f4b1be46bf462197722e5a30bc771268515ce3c994270f490bc62b982f10ec21b6c3ee85d714fe18822b9c2f1084f374c6e586231aa10bc630b82f10ae6264c3d58259084e1c2c9d88c451cd6211c53147ab91c21e1412c45738c2e0bc42b984971cd61f6459b8ee3010e07545ff8bdb18e61eac5b845738e1a1f6a1f3c57307cd265e16e83972e4124961cd8af48c2f185c17848479426211a30bc7db0e161c343ec87630c2e38cc0d187f8908f0b8c1af92ad26551b4e2f08b1a8c433034816839b1ef5185e49290168763188465043718c2e2962178c3b105e249c41b886110da50dc61d8837113260bc459c92710916211c7bb8b5d164e2a243cd8b5f158643549d896a715f9211e1d883711672178c2798afc85e30dc44c9816702d20ec446f86112c4600bc17897850da72cec4bc901885e30bc44df46bd8e26185637c86bc87e71c643bd946e86e30ec4575837107e60ec45558b3b16721be41eb86bd0e322c34b7081630da62c6a1b8c3b115d617bc1f983b116722aac59d8b2707ae454c49a908f0ffa0dc21f9c61507621c0c4d88b3907e6265c4e08163167625e44e288471ef10fce11c915907e62bac59d83d712f23ff21f9c23907ca1c9416783f3062527164bc907e936318541d885ef0c222ce4575870309161c8c4cc816320fe2cea30ac3b12f15145695e855487e74efcb2443b1876229641d883f31326405c3088ca10e46281c7cd89e107ea1cf47eb436586ce0d921f9c3b1138a0e7480b43e787ce29b430e861f20950f9e7c98f990c363e321d8c617124a18844e283b11326184439185c302ce145428c851f27620f9c622929f06b643a21f3c3f107e63dac39e83e71362280a2b9c6150ae50ec64e283b112492a6603e977e876359c41d885db16c527164e288df0c2229644e288df0c22185a4e2c9c51532405a29ac20f0a692a664e28a0707ca5dcc39282cf046e0c4c987964122b25282538c239005d29b6828862720ad29667cd90590c3a4172503cf9b07d240a24e2c9c51249280e81386231efd0fce31183f31fd927162ea85db07363002310cc551f2e18847c84573938a15cc7ca49c18b8e56ec2a088d4932f122cb7087230b8a043c61e4617932e270230ac6150c32185c7c549c58c46189482649c19f3a188c82d49ab8d7e35e24cbc6150c323e5a492d0150c463dea48fcb1721622ad2478c703227d235e36e86e30e8d13ee391851509f63c9227ed1bf016657ec04884fc90f33c1472681811f39211638082370e4a0a1425a96408e8b09b495984ad0dd91a0e9ee87468c5f0f6484497988c1f39541498ed684ab1c7c12a97e2893f011c24f84991999168e37086db188e1d022cac7212c81116681583eb1fe11136239846f0e890c2e391850084ab11cc2378748835b011c22c844d1b6901be2d281ad0ece) (q (ReplayFast.packedGroup 6 0x1c8438f85c10a320a743a4847f08da284c210866f13ed284e18c83ec8a330d2404797b907020f4413f84e10d061c84265827909661cccb5d808f0f22322a270c3492792529cbdc808f06fa06ac1f6447f8b8612f21a4ca13069206ac66b8d5102de34da222cdfb1e1605d4750428188fe0a04624910b03c10d261a490fd011d033606684451e0e03121a4c3491426350a265d1570c21012602480451c2632721a4ca13011e06ac2708bfd0a3206ac50987bb069213840478c13188e132a609c8df07a1132e9a784ca8693284c04784e103562ff43dd8c1b21320d2428cc61105d6322c3e88c9686931c8c78387470e8614641a48c5d290913860d58a13011e0de41bd8bfd0f764dc484c8c1b09c235043088c130b720f4437682d50e3e4e7464585651c4200c26a0c1ab14262ff460d808f06f6455a270c1ab14262ff460d87bb011e0dec1bc84e10c22304c2db8bb898371f4c8a04c138dfe06ac509808f0c22304c29c8d471099304e3e88c8a89c31c8c37684e10e8d2ee69b890990eda15f40918791024a00ac60d807d08852e5ea6d8cbb1a8206346774a138b762e5a1a5c34b06891fe63fc8a12972f06ac10749efa926304a3a2c75b0bb2176c582420f94c6343a047c08f041e0f1c3a289b38356378464c420f811e0f1c10747a1804a0074011823d13dd083e0d587451cbd023e047874503562e5c84c812502464dc4a4c807d00f604dc01485411772196402381a11aae003c4d9878d03c200e45e78e692992364c6cd8d111b2e36248c8855f041e1e825dccb9702461504011812500ea4dc404787451ab62ee405785cb214a12d45e781ab24ce09626adc745011e350e0d58e5e972f023c3a281ab193122ee38187212c8e03c4a59408f9a86023c1e587d103425ad2047c3cb1ab6330c136827904ea350c0d0824b0e8a06ac2dc85e922b2585c4ee872107ca3a045f688bb04be39c433a82972eca189c7658b971f2e3d7c732845b028a082c04748bb84ea0f2c95193091176391a740c3e503564acc8bf83ec9ab71d140d587ba9a870f2c38687450356139c3b18d431a8f4dc46a381249a871d146a14d479cfe429c2458a991cc51d163a283c70b7633fe0d58a6313811d1653181ab0e8a334e2dd89c08e8b170c1e581a12c2e1c346be85bb2d02139c67f8003011a09d413689dd020e39640fd87210e8a18441f285652612334a67fc5bb1a8d326664c8cff1ab63b2a679ccf31205376e23c8dda9cff428c3ea4dcd9b9a3d5273ecacb153a2b346028ac89ce33dfc778816d1e9539be31384791f2d39ae25a92b29bdb0eec1d48ace83bb00940ee4c11982237b40be8ea89c2b1c04b7e4cdb8e8e1d24482c71f0d850cf666d89051d86063c70a4193809a0cf409881929cd303c45e48bdba2ee2f6a731c3b104b1398603b807b298d2476080800289f72474240917509f5397e0c38d8c9cb72d545814e59a48a3c940574e4584ee03bcb23848518a526be4d78392924324840ff4cf7879639125f7ccf717dd357e6af8f809ca30df41e34e4f8b3e4cc2725c78503d201bc3dc4e47a33638cc46b81fb06ed061e0c396f31e69061e0b881871c15362e7b58f3f02de38b23a2ce4701e2118c6c587449c8f1d243a384671b171c7c221493f9fde3b940c78e2c83272dc43c841919b16392c0c981911bf105fe723893f02fe06447594e4b9c6e063c7774e479e923bbc0bc90169c8b2f3c64c4e43a47a3daa720d5e11c7933fe67f81771e6938f61248d239a4637ce70f818d1d95356e0b88eb2927f3c0c7ab8177202d04f609e893e912737cc44946278c4e356c7aa4e359dba2e067b381851fad290679a8b811cc921064208a4084a73ecc7e582531c7138ce36f92029c5f1c8c63b87469c273a6c0b68f089c1b3d540b78e48841f08541078faa9c0b03bc7b281a111e9380e0df97009bc3049409180752afd1996078866483a307449084bc1a016384c6f041d1a97a074209fcbc1027d37a63738bb8996f37a470649dd84da09fc37644c7898e3c9c4ee965c98f71d8c2bd4c799c6a380c7a34a5998f231ec65b8a589bff1c3438593b097972f2c0c581851d312f2e74f8f1a972f00d401b8eb4827f2f2c5cb813f1d2d1e863d096e69be737fc6f9816f1d5937fe0c0816d1c0937a66ff8de902de3a926ffc18102da37fa5c9cb931ee9388601680292a4a110a2ccc45b0a1646b42cc4e1d9eda3d040b68ee69c370ed48e34b9397263d1270bd5051a8124860dc89209c1306847044a518c4e294211cc239136d2f3e1d68bce9907320c59b412f824a048c9b8812e8b33116c2cc4e138c3a186c7b94e118b563e5a707c1a32639382611d870d08fe31243764e07a026157c78e405f81de017ca064e0382ea3bb2700cee51e7e05d47164dfd82aa550a053d1d1014d2f3e1cd83b5179d37de2d582f08c5f0d4c3c9862e97af1e4c1a982dd07ae2f5c9f54df58bb2232a6f8d0711b490d26034806706d20d226f7c3d91b4a41c4ba147058f3a1c126f5c2310f862d9a6f3c1751ea919e638f8678913b176444e4de594c6048c2a090a69bc340343138f78913b141444e90b089570f6c25597769bbf176c6b44ddb9eaa356c7cb4dcd82da3e5a02ac6fd00a9371e6148d1a8ab7156c2b08f189b87012c028830a9b8302cc05a95fb199e3224013802500f201dc3a4871f2906) (ReplayFast.packedGroup 6 0x352214bc761052e03b486887b8852f0474af081e9815a193a08ec7610ed21d9c3c780ad852e02b408e86330a320aea08ec7610f721ae40ab81e9265a04720f4c7610f7207a435cc0ad052e11b618189ee83d307a4374876906020e42056c1e9008e105405686330c721314a7085d6815b1b8436d80ad2b8a068464440ad88da45dc31a86e903d21da41c887610f721b8436d80ac8d071d843dc86e10db61ba43b48391015b1d1c37086db015a03bc13a801d293e30ea236c2970b7611b20f4c7610d0618cc3dc81e9265a5262303cc8d1b2e34444dd8d9283d3181c0f482970d761b2407782750d720f32364c6830c6a0e6235dcca929d234840bb8cee8d7357140d080b48d134cb41e546838c0e0a5c67a460783d216ec2578003003e0a5c370876108da16a42d3863919ce5902236c6e10ec21ed4328873f2e3e23820f4c2970c0e0aec31981e882f7541470b8cbb02f634820f4c83b0ec21ee4a6f86db060207a42368e1685770aec65d8d4b02fa3482303c2970b7614664f784bb8ec211feaa794e70f710a5e31d87610f72056c31e829688db31641ce42e982b60a5e37086db1fc61d1a02fc29700be1c8417480ef11ea1c04a9b8e45290d0ba602f829705d20024043808f0e4211b423f87010e8d11fe15285ed12ee22ec02c446d80be0a5c174808f0e4203c41548a0311ea25dc38184ad03522662174c009011e43f4046872102d624742e182e906561fd4503847e84e309c4a2a4421966e075464842298e4a585cb7541a9803e019c08f405f852e00240d4822900be1b64372842080bf03bc02f88f484530a5c00484390c0d06a614b822908da12eca0b8009010e18442dc85b70e4628ec154974f0e92119c61a86ff0bd254dcb7588f503524bfc03b86c3087a34f2236c0090c0e357429c94e10f8e172a154c0f1096a23d2114c297055200240438c8b0a32170c2dd941700120b9404780870c221c8c51d846d04520bc228cc5bb0a31181e0478611147637da28cc08f13810aa614b808d011e00242dd816b003e10e46fb42a58dfe1f5a14bc08f1cbe16ec04787f8850b1a0452b427f966e299c34e8a68845315a461c974f0c21023e0d58297011e1b84374876900120a140d0827f20f608a45fb80ef27ce2fec19482d9066e0ce415e42298782068437386e90ed214642dd883b0622005404e82a501d242141a182d924ea0f94114868884ff023c14b8009050a068437087690cb21b6c32f827f0e86181c5114285852e023c374876900120a1483d82a904ea5ee4665833714450aa60478285052e1b9c37485190d72005435d85bb013a332c34182a88d77005437386e905ae0b3c2dd86830196027235cc3030a311a0e3049558850b0a5c04782850d061b8436d8bc90e8d0a1614b808f0dc21b9c36d80090d720a1441d83cd002a26843a3934f24e91ae604782970b761a0e28c8c1522ed14669f389ee89c327bcbdc917684ff1b8436d827f0e850c3603580690f190a1637486db050a0c6c41d4297811e002414b830d0622132e6a88d0902da060469b97b919ad0c36047919d052d0aee6688d31031232e214bc297011d087e10f8346852f1b8436d87430e8e2dcc18793ba84ff0c3c3a341939c92379c780408f83560024265972f0326023c00486c9011e09fc14b80b5057601646ed42978012023c04387bb061a5c1c14b44cb8326023c13f93450799064e0c984bb887200220c9c00904fe023c270972f099616ac0c98059052f11e425d41938f762efc14b819304b11386004827f079a021c27085b7213d13ce23c97c504b1138613f83cd011e132c2798518899713841d3408f8996023c004466fa6c23562265c5bb099609fc68786832761132e004808709961f546ff8d0e899709fc1e683811a1e4ec4b28800905ca021c38084cb0ad2398a313c7350e75138602c8bfc897738347cb4349896217b213fc34904ea09fc13684bb09c222ea25dc349001209b413f84218872132a1a4c349001216dc23a434983562ff40048d0f011f0c3404385c10ed90026004808f08420d243b486e90722288425d41d183a21d0a25dc1ab1aa2367c0c18d08895f011c20a93b12ca21312210c349001210840d086db0ec21b8493c8c8888430f441a4800904ea09e40d586e10db61d1c3a18d5103d63f0c54b807b22be047473084b519e900260048421069226cc04784212bea0026047800907860d246f08349011e00241e184af0fa249e43e887d31b8112be0d58421074d00260d5800908420d240478c992bea3782243cb7d16f100260048421268a023a004c421011e002469741938b5639ba004c08f06f20d24a0b81ab090e264c25a83d104ea2fb42579111015609e411d84bb09721084337884509961d2438f85590a72427c0c9879117721ae435d829704be096450983351aaa04fc313800894270d1c72181ff192a0fdc52049938bda121e2438421011e06ac4bb94331325121e0478421268a10841e88349282e284c24382751cb21462509c34908420f4413a81ab074e39849ce87452e951a0e39087011406159c3a3466f8e021c8c2b38f248a33357430844218b760d24210808f19fe06ac1be97b9078656b4a5383ec89c31c8434144218b76108467f447f8e8e590438093b088db5944470823b27b9108604784e107020d241e8827f2f720df40d5808d0d06)))) (q (q (ReplayFast.packedGroup 6 0x3a4295942b139903a600a80e90c862e5c00a87610c6a1d9c3b495e10f1d03a62f3809d20f6005429586350dce1d9c3b485cd0d720f2c19f835d0651027600a864300b7006c1e44015802a006c37086db0d9228a43a040158bce1d9c32d865d00b618dc0f580e9029e0a1c00a853b180634cc2bc8a910885005600a814f0dce1ba4a09809c81d3016c143961103d60a1c11286e90ed20e4407580e9044b006c1128398850f07ac02d86370dce1d9c36a86b904ae03ac3b482871aae03cc868832684af1da41e5839901e641ec868832883d7016c0f585e5252107ae02d87670dce1b52074c28718b2537c8ce405b8c9e16ec02d80e902f503ae1ce8d9e80b703a402d90f9015335446cf81711a6d016e074805b182a1aea02dc0e904ae1b8432c86db0cbe0e649bf95e30e82092c3b4832b001e016c05486e90cb6197c0f5893319f203aa12bc0e90d7507ae00d81ea844b0a348ce40e98c9e16ec00d822504ae0e64146864f01d24672151c01b008e19645818b2108322cfa074c6e70dd2005404e80e9210a5f2c065428d844e4e7212bc3030c9d08962f286e10db6333c3a341e98a8e203208fc11f008d074662c80470cb2367c6ec8cd704ae358a058c0ef016106166cf8d0905fe358a037c59f00dd053610382051ae9052e03580650a5d047e2a3854d1a0104760238659140a28bc20c8a5281d7358c26b8d72816f1794a6740ad829632946a440a9808e115422b8db880b75424a85401b80b6006c05b80eb023a03ac05b80a9003602b414b954f199231ba075c01b016e0564054846f015a01bc2d640b781521b9c3b380eb172e1aecaf085c5003615b40a685a501d62e5c05486bb2ca203c49e4808d08de1b843b48bc5003e05ac05b832b064e1fd45c194d4816f1b8405480eb172e03c435d93c92ca2006c0a685a508de2f1402780692bc2047c60a94c9030a15643cf86e70cb21b6c32f81e103a21cfc4e38063016d06165cb86bb182a061467781391a15061609d8bca816f003c0238039016e14d44178d0d11fe33c20a6c0eb172e02a435d9651003611bc0568761176e4fdc68994fb0e7e1eda075c0eb146e006c05680a908de01bc0758d130ed227bc5db85d71a31047e6a28cfd030a36c2075c01b015a01bc054846f0dc2047c41d814d181a03ac3f681b503421b8437387690cb2196c32f865d12f20a8c5db93f71a2627440ef8a7281d7047c0a68c0d107602a437087ed036a196c32e801b015a01bcbe8846f0dce1da43b0952f12f2140402580eb0d720f2c1b287b7044a0aba0a6c303023f02b414b80a8823b553c0bd40a98d4602a408e87670ed21d8425d878e823b006c37080a90fda06d4056811d172e30340378b5112f1047600d86e101521fb40da8473015a1d9c3b0811d158a16946738398823b2d4407cc9791bad02a6054801b0f6602b402384150dce1b6c07c84c1023a392c03785ed097631c208ec01b0152056423980ad0b5903e600d815908e61b8436d8761035203e2054c46d00361ecc3b486590cbe047400d856d015a1d9c054856f00de483435d811f0b7632f208fc01b08e61b8436d876129c203e66738746815352f400d8473015a011c20a86e10dd21b6c3b085ad176e48943a380a9098a45dc2709519276102a637086e701f216ec2f486bb01520f4207cce050bd9006e02d87610f72006c07c835f21ad03e6350801b01f20c040bd40f9a2ee006c0ab87610f6a053408f80f8829b12d407894e1086d047e36d87610342378418887d681f352a43b087b50456006c0ab879f0dd21da49f381a90602047c1c880f9073203bc52690e90896181a00dc05b00350476112832903d20c9a02dc0ad0355006e3738767023a1714169811d051a30345cb82e90dc21d843f687b50f7246d4115805b06ce0534ae1851f00350d9e0d0865b036a02b437086e70cbe19744bc82a30a3e370c4e88365078d016e3b087b50f720b4c8da822b0e7e0a345cb811d015a17b479285292b861a9c00d8c2d00b50b4e1468b9705d204740568047082a1b9c32c86db1b8a13042f682d303421ae4518428d85d2047405687670cb6197414b8c150af60a34abc925a851b1d9c60a857b1b8a011c20a86e10dce196462584f7185a4efc6428a4f18d2314420b828d17ca03e46708ce519be336427f8ce285d31a7c08ec2e9023a27bc8bb8c15029a238407891b51382011c20a87610f6a1ee45c8822b095e068437085190fde239c4b183672a991466056861085d304744f79177095e011c20a808d0dce313c37094b2823b02b408e8303052f2f240d08bbe83d309e40ef411d8b76047441d81a10dc21b6ca318c88823b1aec41d86830d1102b63b387690ec202b408e829703d204743b087b50f7208ac0ab81a913b507a617481e88297052c0a48d3e855f0abc9dd411d815a1b9c3b385c50bce02b408e85190c8230343708891036a167c31f8b5110762e5c0f886b90b4e16a419f86c98dc21b6ca0146b98dce197c32e816913a1146628c864305d31d8417487b88a3307a408e8b97015a1b6c3b087b50f7246d439f822b244e14b4ae186a7003630b42f3805b8ec21ed43dc822b0a320d9402d8a2e8a3326b41e84297aa9e1e3a008c843110a004208ec6e70ece02b42e280ad0ece48a414b811d0dc218fc9e494b327610a5e14b86e70ece02b42e242bb98d6) (q (ReplayFast.packedGroup 6 0x2c546468b0516822bcc56586210de6327a14bc64f0bfe478c5918b4f162a2c145a08ab315e611dc38c860c83eb003c0d0864f0bde478c2e785b9265a0a5c381961728e22c8c5a78adf160a2d045978acb24821e0c08c841903ea22cc2aa4297a65a0b3432741a1801e193c2f785cf0b720ba499682af2c2e2f3c14b8b0715762b445718af915f60f6c0d042978dee1c0ca3891e30fba1f3c4948923116a41bc16983cb07ca3ffc8bd8296855f173c32785bb0bfe16e4174932d23c62d5c1e7830d0d360c0c1578ad115462b8c57c884915fd0abe00786b10fba1bdc15787cf0e3224ac49182bb045a189c1f8949919310c363de874929323d944814303824e0ef455a42e9801e193c2dc85bb265a0b3438190df28e21c441758c9707a60ba457c8b0700161d4a17fcc17173214dc60c42e9801e193c2f785bb265a173c166823b23c616e438190df28e20bac1c88395192e0f4c38887dd0dee1f3c4948923116a41bc169800b0fd50b4e5708b2516862cc408c84190aa90b3600785b70b760f44a05909f05d65e9c1c88cf30dbe38cc9f3951d28e200c215dc4770dee1efc4748b670ca62cf2157cb09161e2a941db8ad285471bdc5928ab516862c5c6c080a5083211dc5044297958e0f6c577428d83a2397a145cb07169a2cc45928d4d0e110a1e491906f125222d4a1c911716110a165969117162509fe5778b1f203e2b1a131c48b2da9095e19b8d2e846b016472f4225801e57da0f5c5fd0c9d07a655485f71549077e3c9879b16590746b2f8c7e8377003c64541b5801e427a0d6c00f0b7a4c7a0d0c2dd0d8d06163b287b882f70ed4b304127960e049c59240138832004a0a6c5bb1931049e5a18235169d047e58e895b1645047600787af08910416007909f0f5e2d7207cc39717ad03ae28984c681d31c6c25540ad9c9e392a054c34d17dd02762f489b080c7098c0dd405b85ca26fa023c763073d006e2a089e4802b1dfc365400f808e003c32b801a801f006c00a86e70ece44a43098047013a003a023c0470356006a023c05b002a011c20a85250989016e00a8a37002a006c373876722ee171408285d7252218f412b81908037005400d8047082a196432d865f00b602a4034804f00a20c340318d4b13d2353c5348a75232a077c0d085db1515018e05481a90152019c035805b002a006c2da8063023e0aec3118a328153354400a8047082a02b426280a908de016c00d950101d21a6c00a8047082a02b4262832301e202a4237805b00361d9c37487690cb21d8498485b502be054c07583270cc645dc8ce955081d702b40748015008e1054262869b064603c43709177138a5ee4a6a40e98152016c00a801b261203a416640ad80b603ac07c801b0cb2196c21085d9015903e607580a900b6005400d85ab2a8e4c240748d4f01f236fc84d979c81f3006c02384990c4a3092075c0150152016c00d930901d2373c32d8659084200540d18d4a81d3006c65640ad8baa03a2054c01500b6006c32d86590152109c21040a98152005469640a9802a016c00d8047082a196c32e80a9092613142918b910e7e0c3c5b98443084e02b40758b3703aa31d46268db708062204219812711163522054c01500b628dc213875b0151027600d830d00a2013400a80470cb21d845f080630a4a027408e8c8101f2177420c8c0b14f903e600f801d003619644ef8a430d3a28e2031cbe100360c34028804f009a005432d8dcf1ade36c43338284801f00540238415098a006c1868051035a0134007804f00722f8408e8667013a127c24c80631b7236b40f48d14813b0144026801b061a2f8408e8c81009e196c5088a0d01d2161c9cb405b80b6027431c80f880b7027400a8047082a131400d86e722ee473c647954f00b503e600a86e70ece1712074c01b0cb2196c61340a9802a374a04ec0150ca2027429585250036196432d917729ce4f3c03d86c3298a0a8a04ec0150ca21494296801522ee016e9e489ee802b0054033805b00ca0a2c074801480b7005402d809d015103a65f0801b061a0144027804d0cb6372c68f8363171636da054c01b061a0144027804d0ece196432d8ac519ba30b452d8a4f14a6295c34e8dd513d1027600a801d013a53bc02d801b011e053204ec05b00360054186806b011e0274a8081d11505027600d830d00a2013432c865b17c252a4527827f1901016e00d8015061a0144027804d0ece196c02d8ac5013a18fc6168bf4813b005402d8767158a019c035801b0b62193a02dc01b002a01ac31a85a2802b016c074801529f206d407c817b01d202a400a801b0d4607ac04e8184836b016c074801529f2006c02d80e9051a03e40bd80a9002a006c0c2d4c5030a2cda07cc17b00b602a400a801b0dc21b9c39f835708ce13dc3b385790dc21fb407c81b482f703a4054801500361d9c2d5950108ca4f9c2c040e981d205ec1128b96830b375c6a8861d1b9505ee00a80a902f6196432f937f044a061437086db03d61d02008c011100d06163b4832b003628a439f8dc5030a320a112c4cb02f700541cc829718cd02a602d80a901e621c400a93ad233905362dd817a815305342dd80a883d7005414b41d180361da432c865f00122e5c9bf832a829b006c00a808e81d705346b282111acd016e02d80e9802a06aa04ed4df03a1005600a809d01ee) (ReplayFast.packedGroup 6 0x95e4db8416816f179c05b42298e42181c644421d99121eea0ecc11910ed061e861890126b1047e7208c98820b0bcc71e40b7800218d48ad80b6819b35842ad8e06816f02dc0008635030e03342f2853916462d2c21c93e90af604bc56f817b2ad61894ba8835302325ebcaf089631dca3bc4b7783ef17d503360c38105016e000431a85cf0a362c8c59780cd023e2c520c3c00103b227fc9d484630a5a061a0ecc105016e000431a85030b9e17949968b0516462cbc56f87830232076458a85f70a2a2d043c384bb1e09076605b800116461794582932d0c6a145c28e899d030a48e45368199212a2d04af08a630832357a082cb4f016f02dc0008635020a0584098d6810621041605b80010a4a14ac29686350a72041421c81bb02c251142bd8791062204c437e89db16e219ec0ec83d11b45061e4ce8131110d058629c851b0a564fa42bd8443026209fa08fc5870bee416a05bc1050002149428d852d0c6a173c08f82ff03be058405b8187015e37a4afd82a90e0608a401285cd0e221c7c10e865b0e4e17dc1e987531631061e3dd83011cbd0586066877103be05840c38de92bf61c0c114865b0bee15da0c3c0cd0ee2077c3dd8d8b030e044c3e5975506a60a1c56b830d052e2b0208fc1050002149428d86350a06173caf085bf0b7a0a2c0ef80cd0ee2095c1a688b929ce18846938d230f965d5449589291142234c3d3855d16162b0457d847708da1bdc08f84a484af03343b8865d072a1f2c491906f07020f341e5846d14d6095a1c0c37d0702197a0abccab071d02de1a686350c4228740ab80b68cbf0e3c1f6465d876a0fc439f8eea82c3417c39f8d52825b0ed46b44105a65a0004292852b0a5a18d44ce81850f7a1ce439989f909c604141e5812d1cbd04163de87330e721cfc91c87b90cba27ac2e683d11b2219c40b081048cbb16fc3008da282c34f9c312412d94c614ec09681608cb72c2432cc37f1579189e4ce87bc8c4b1eec2e680f118ad05861a3816114490a2e157828b1f2e060472446219f3a21e47268ff102de539c7ac400f801e1e82154c00f055108a600782288c2f003c313460d801e199227dc00f09f5181e00788ba80bf003c02f4601801e5c8a2ebc00f13b916960078dfc8b47003c5e64581801e2a222bcc00f16b115be00797bc8adb003c36243b9801e0ee22b4c00f18a5159e00791588a9b003c4784547801e2d4a29dc00f187914de00795608a6b003c3484529801e2a12291c00f14910a9e00782a68893003c224451f801e4bea28cc00f21a909ce007827289ff003c9e644f7801e1d42274c00f09d110e600784388173003c05c44e3801e23d2270c00f0acd135e00795cc8997003c4fb44c7801e5a8a262c00f2f69130600797b68977003cb5a44af801e4542255c00f2ee5127e00793ee8933003cb4d4475801e434a236c00f2c2d119e00788de884f003cb104421801e23da20bc00f142d0fce0079536879f003c2714261801e09821e4c00f2a850e7e00793d6860f003c1834399801e555a184c00f06110e5e00790ea871f003ca3e4367801e505a1b2c00f28350d8e007935e86af003c23a4109801e042219fc00f27110c8e00790da812f003c04b4103801e040a187c00f124d0ba6007856885a7003c86f409b801e026a166c00f0dd90b2e007876c857712a4630427f83ee276a000c5e50001095e13f85d1226d07ae04382e5135d06863809470827f1b7c3728740800307ac000411f814a07a2066c2d3059502ce392976c80931dc467d40018c9e173c2f785bb016600043818ca1009217f42ff85b9191a0bfc0ef82cd059501260d085bb00020c8c9968cf6800302cc2dd85ef034210542e7965f00021c0c650817b0bfa17fc2dc82bb03be0ba41654001801e16ec059965f047617bc0d084150c26173c3cf8703194251c4000956b061e17f42db85b902f6437c38882bb05d6427c0058c9707221dbc3c38a6d07a610aca1e842d04ae0cd43f580270e92112c09f8049126e24d40668ccf116a1ff46118893196e210410496e72726256c56f811f0232155215dcb07169e2cc45928ae10dee36d2059c5bb0bde06842e780b30bfa17fc15d82fe816702cc191d32d061d0c46013802d091e25d2059c7bb016602d401389a6861f048c092802b00fa10920d0c1a103d7180432741a183d60682146c2b518c906860d0828c85972d2c59082cb05090c365858aa915f62cbc38c86f70ee218549658ae907a627d2181c3b522450b4e1da8b4a851b003c2e7864f0bde16ec2ff85b905fe077c15d87032c2e0b4c1668395191a0a340bd42cd85d20f941668b2f0c422f9c59142e9801e597c86f87110fc60ba449b8b2f16462b7c46996c485a72d2c590837f15910aee15d839505a60e7215dc2bb079a363402c8c988577077c18182bb162a2acc582871916fe4d3c73e42bb9ad21dc415d975507a62af4120838e86072d2c5588b1316421be41f942ff964a2cc45a78b07055e14cc37b83b51b9a1f32174d5871ad21bdc17f42d3851a386a157c2af16990b366b48b09157a407c57242a3964a2c5c5a78b0715ea2b343bd8b9d16ca0a8c32a944b16910aee6b48617154a1bec57b42af964a161c59842978e0608dc1678c5f062507d617183468343193c2fe800f0c9e17bc8f181a103ea17fc2dc82970e06585ca389247169e))) (q (ReplayFast.packedGroup 6 0x106c17a81cb001a3ea4409811a86ef1324adb8e7309a63f6431b8fd706c3063c08dce2b0236431a199c49309360d0a187c6130c7a03d432286431fb23f547eb83331f9e115c1874343a52238aa199c6431fae0ccc76e81791e7a0d0c0c78e2a86670ccc20386431fae584479e817d0cfe38aa1a1c4b325210cce07a863d1fb2184c3228fd50c863f5c7e88451061f0c3c9fc8edc861f15742a48a7e85fb062c7b342f389ca4b0a0c5cfd7033a38d40c5817303123f2479e8e2b033a54e408088e707d90b9e9f38f1285ab4f9c1b38d0685a3038406c80d31fa638aca5b8e72828f15e4aa941418292051c09d81411faa3f1c7898edd01fe5564199890d0ad60b2a14fd50724ba11b49ae4281a9de2efc73581dd8e06003a08dc15b1f8e053c789815d1faa055476e807b01da07747e986430c7a3f5c7ec85490aba138447f82fd10563ea4411811a83bb01f403d814f1e2605747ea81551dba056c09b80ed1ce634a422d81dd04af3f4453d89e083bb3f5476e81dd0a925ec47eb84b92789077622d8d291f8e3c4c0f08fa902362e24410411b9ab2046c17a8fc9219a09e40ee41e181f64f6c17e8826817f1574660402d8dfe12ba010c0410d6e478c3c3804724a23b841bb912f0042266c51392c8800f167c00387bd017e056c0168fe30e9102fe2cf800723ca1d8c5ec8381005b167c00391e50ec62f641684007800e18142cf80470d361ac436086bf05aa02fc4ff85fd275214e4173842f121e110c0f08107004e00b42e785e7016e55bc14f816b029e105c0da8fe305d61dbc3d78f2318da0d0c4b18281160a0ed43d287cf1256216c479825711fa0bca12bcb9f16d22f4cb0d8c3e80272c5c0098b4283c3167c0f086bf0d821ac44aa864b13b248da0f0c51b2e3502fe02380070d7e0b5436086b10d36167c4ff85fd275214e44878163020e0b9c2218027005a588c0b585cf0bce02dc9f38257033a27640a795b7252207840da8fe31e460bac3d78e3316c60d0c4b18b8d061e06bc55691cd11d6233441f8929017e06546c0811916b50c3e0d78aa685cf4ea416a851b14de2fe40a780e713f10b562cf867c83431c0424087231e4a0fcc2b49486817f0e541738e1a80bb019c03281a6808f011c02e86b70bca23e2023c0470a4a02fc2f28650817f02fc010805d0d6e458419040bf80ba571429280470d8202fc00087ad0b3e03bcb8f86b72ae61794793885506ae06d427383f08003000432840bfab8a268c4cd8000808f017435f86c10a4a0684ae280ed05aa02fc46b830f1336011c040899d1af216940a78185068a2d744908d390da90c3e2f2805d00ce0b5405f971f01da14944d58f2685ab03b46d3830e817f017439a80ed0d820b64242856880bb1494380969f17ba17946d584bd00ba01ac0108429017e1e1cacc405d8a4a2f742f28dab2b8a5a7c2ad884f00ba03bc38087410e4a1b9426685770eca0b5416c95af2e8e53b41b042d5ad3e14945ee85e51b5603bc2ad82d5133643443de427181de09c22bbc7b51b7a1eda05fc06700d201ac05f455bad3e14945ee85e51b561c0425e86510b52169c2ad80690042458405f80408ab75a7c29285e50ca216a42d3833b17ba36ac38084bd01de266c11095f10852009ca4345318dc616e43f6451d816e192a28bc103141d1456912853689c319bc47f44c5844a48ea12dc6f90196579c12d44a5809a492a205c76b0eca1fb43f886d9073202b21fcc0b9064d0fbe4279295265a1afca10438f82b208643a6438580de4cb21c0c0b70ca10dde8f1819924a2102c770433f816e192215bc71f23de2ddc3a141ed8dfe4aec88985eb2e3e1e2c27088f883bf068c1fe887f10fa423c837872e83734f8c0dc8dae826b0a4c0f68a4b0105032e37c87c8818b08f453840b181ae13441fc4025804a02dc319915a804b009405b40979c660ada012c63f0c6602c43e2833f0bca02e409a8377004a27ac6cc8e3c804b02e464787c5004a032c04b870303be29dc223955f0e3e123c169409780fe323c05a82d907a21d24ab990ed06fa1eea012c2eb00fe323c3918bf90536119c062809713aa0f4401286fd06ba30821bbcca10036421c1ab83d0867f18fc31980b10f8a184c2f280b9026a04c4770833f191a403c80c8f7b1dde3c7c80080e123f6115441788ad112a143caad84c92abe402219fc07f0f8a0f341e58703194259ec1f2825521da13140af896113aa29dc0efcb1703be196a186c633016d0bfea4584f90e525f4209ac153269204d42d88029004611cc5ee89748547258ca4241f791861c12058c0b70b520a8c358884f0b3e26a431982ff28e21d240fb85a7145631dcaaf802b02421c7ca36870301621f141e88e3c85ff18fc168c52d0a56189a154c0870a6e50a2151c0b70b520e5c2d3859f0c7e18cc2e785e505520a8c17582d11b76478a168c7c5072e0b4419d83d11eca38f2168c2eb010e0d7c1828537068d0a8e2d485a706763d94168915b0b3e1f141f28131079a5f4414d86d10ba20a8a154c39722b61f142e787492fb21a6c36087ad0f6614dc17f837707ca0f4c15482eb13d60d1c1ca830507a21f74b208711024e002cba942ff8e921ecc17f83dd29090bfe65087c5079a0fc2179cba517aa3104b0d8b6c85530e142de833e852f262c50a802e85173284143c46d24ba466a13fc53106ad) (q (ReplayFast.packedGroup 6 0x1bf48f18041059a10540e18071090a2bf2084cb3915862aac3cf897112da2c6c94c8929116a24ac43085e10ef61c6c11783bd05820dbc5af83d90d4a096c14c819f030203643aa879b0406229a060caab0bde2c6c0608b39253224ac491886120de45ec59a91f9092a2b0c0f3822f05821c6c1ec8298818317bc01f8aeb1556219433c8b350f32518c57e8b7f0b7200b456140b18b9e21943a2403f84b200fc1b580b102120304682410984b200fc59c836b15561f7c30a88b70e261abc59a40c184b22aac01f8b390df20e9459990e70ef24f8c24a83d322722cd2058c259007e2ce455580b12912125435e8b3481632b6401f825915562ce437c804116660734a1240898356017a01fc2590f0a49e458d8679166a1c4c1b58497078e06ac37f8aab0f822bf4052803f08ee2c343918da119120224599978f0fed02268f18041084a0c6cb4087ba807f1bec32a83a504621c5c36b880f1586217445187252cda150c15f9563166500de04391f322b60d7c171884f265a1afc08482e9068e0e3c2d64011aa8e01bc85d400d801a02247b3400d80223cf401f8fd5001a062caa78d07016257841b38fd91fa639cc269861f1c5e2c32008c03f1faa05040ce800d02c603040b88c73198e0d9c9b88fc92a4619d418d830109d2008c7d48fc700f2112c2358473015e431401b820d1f9e3f6c249824b002103060b180e101b2034c1688fd31c5639cc92e80c10b91041eaac90990ad60d5a060c4b5053d02f6a7782810046549201fc03f033a062c05e85bb18e502f60c5803f0b0600340588f3d198e05c49f38fc91e26023c05e8fd314a215642af8fd10b06030418087bc818316e406085a300ea0e5a060c68b09e24fca05ed4ef0502008c238953b0f7902c62dd818a807f06747ec803f0ab2157478995591dba097c683818311723f241d083ec807f00347ec861d164e160c0588f13007e131412c403f831606740068edd04be341caf0803f1fa502c60c5819d001a0b549f38e731dba097c6838183020e57840018fc91fa60df47e6861d0292134c22d8bb3118a231c42980c10bf5022e0378d12811300340d5403981fe5022006c0890072516401c80891fae3cf40068f132ab202f201cc08b1ece00e40068f132c223b740a28fd502f215c42ac80b082f30034789808918060bf2045c089031500e604482fd01163f540068f13007215c42ac81791e7a02c63228fd30c763f647e884cf089e003478981530112184c2fc88cf11a2220c05895692ada39cc7e780e7251a4e147704179807202240b194588073003478980891fae300c79e8039017b05e476e408b801a3c4c04593e71db9022e0448fd70a92160c0068f1302f23cf40458c03039618f430180bd1fa656dc69441cb8112191c07a800d18563c4a05ec00d1e26300c2ac814f020e02247eb86130c7a56843018fd32b6e29ec6608493093a0d0a045cb8101130034789861301123f5432086330c7e4f9c7b38fd91fa63b7405e82d51ce6134c04585711fa2113c05888d10bf102f60448fd50c82003478993e70ab254bc12f408b9ece0034789815302da27f2044c00d1e2601342c180b70c863f4c22d86371fb2184c04580ed06ce19d47398d2909a6072c79e8089102a02f424988192ade02d401194091dba2e1c01a81451f8e05dc7e4827912ce202a0e5d29128a6300a045c00d1e2601342c180b7029e504c0068f13009a160c05b8e2b0c86307431b8fd91fa6184c73984d32aca3f64269845b103e22bc287403985ce003600682fd00723f4c31a863f1fb23f542ae80b7094a25aa01cc08b0072003417e81a9016d022e05c8039801a3d9c6838edd001a3d9c01c8fd502da0d9c79e800d05fa18cc7ec808b0ac23f4402885591ece140c0c18fc9039600942f293b104f20efc88e8adf02322c8a0e5d68105fe557a045c00d05fa18cc7ec861311fe20cc43d83671ce6134c2fc40399dba00347b380e105fa160c22d8367016e39cc0288256801b184c1878fd3001a3cf407e80390c6e19047ec8fd50aba116c53280c3105e206c08d8edd2f6205d471595770972022cab58c2e82370554092808706c902fe013840d189d00e601c8edd02aa3f5c0068f3d02fa431c7154039801a3cf40bc8fd6801b0034b088edc801b00e47eb836101ce0d9c71593f91dba063c7eb830f1fa600347e8844f01ce4fe476e80fb017e184c31b86411fb23f542b08a64801b0d9cadb84ef001a3f3c230830f007212fcab540bf801a3f3c18796111dba00e47eb85491faa18ec23580bf06ce51fcadb87312b3a120425f80e4817f584476e80391fae15247ea863b1fb20c3c7e98e731a522a1c7e8800d1f9e584476e80391fae15247ea846b0c760c3c20380bf0ab24394aaf40bf8072584476e8fd70a923f5431d8fd91ce60c3c7e984d30c2630dc47f4039ac223b740068fcf061e3f4c30986370c823f647ea855d08b600e47398d2909b223fc7e8882f2ad622b424995aa80733f64b088edd1fa6039c1b3947f2b6e38ac39884c9183a00e424996552b3900e622d855d01f604e49ec850a801b1054b08800d2f62190466a400dac223b7409c830f1fa60ccc3098377001a0d9c7158c1d031e3f5c31b86411fb202fc7ea400d861e3f4cb088edd02720ddc1998455007201143098d290a16596445588a9040220944448d59083e) (ReplayFast.packedGroup 6 0x6a14ec01d067d031600e80c4826300740984161803a0582012c01d004902de00e80b6853300745224297803a0c420f5c01d03d50a0600e8a5c822300740884265803a1eaa12fc01d13cd096e00e82f084af007419d424f803a11ea11cc01d12a108c600e885e80db00740364229803a10da100c01d18b907d600e89fa80b7007402d41f1803a132a0e7c01d13e9073600e87e0839700744f941c9803a27c20d4c01d13d9068600e89ea825b00741764121803a235208fc01d16c102c600e89d0814300744e74081803a1432035c01d139501a600e89c880cf00744de4065803a26e202ec01d1349014600e899c809f00744c1404d803a25ea025c01d12e900be00e802e807f0074040403b834213ea00fc11f1381007602e803b003a00fc00f85cf0bb617842f1804b163628040278daa809700ec00e803f003e178c2f08485140100fe028804b0e46122c280401f803a01440268be300ca007c034803b12be25ac01f801d00a226a44bf843303523002032c06903e200745dd401f803a01a4027895f039a007a027c0651bd20074a70806700d617948e78525008e3b6a00fc01d29c2257c00f8be900e22edc1b8401f803a013caf08c5b0b1d0076027804b0b7600745fc85fd003e028402889a912be25ac60f897e814317bc034803b12be00fe0968986803f028401d401d807600742ed86d2803b017c02785bb00d2007400f8051135217bc0fa829d12fe073c28187990e26184410d85830cf9007e01f8068803b124c02785bb00d200ec028805f135217bc0fa801f003a05ac058897f08ce1e6438985af128901a60fa806700ca01a40359554814317844b2404f8142013c02591f7039207d401d806700ca01a403595551292002c1bf8964814300ec3e2812104520282090c121014307240fa803b00ce0194034806b2aaa25fc4a989870e260ea40e589490402028460289448397407c4b24121839207d401d806700ca007c034806b039604844818a3b29c22a34023820112be01c4aaa897f12a6253c6f68687129107d6bea915b00761f140fa865700be072c1e58e0f00e108a60e583ca8077263c00f803b003a05ac0328067034e1bfc1278229046206a46f4884c845308e4432806700d6017c12c85b304520f9a11cc86528b2019c028804d00d6017c11c424f803a01942f480af003e00ec0b58067034e06a43dd42398b6a15fa0f6c721059900ee99982392c3207b4025804f0566019c00f8121129e25144b2894902320b0401d423980ce007c0908065034e007411c849726960df486287ba8473019c027804d00d20da417583468463179c73f422fa0b626d4824422980ca01ac5ff96e10a5d086e85987e284072bb47ce4201846e0b3c392925483eb0f7c0fa41ed80ca01a465581ed05b1025e392809683eb0bac8e441ed809e012c39282bc839f2ec44ab41cd8bea17dc5dd8a4e8397013c026835f03e90726028804f0e3e1a6204cd09702d2059c24586090e461bf4166851f0132091421d82971dbe0c2a0cfc539033104360868d0302d5062e04389d30595062638782cd047a08e20c0c7832d1505e63908474801f1c0c007858082df0e643dc414b888e4fcc3da414189162fe439184d7244d04de31b830c82131c7c0f640c1834601c2058c14b053902ae3c284c70c16102a045c6010a75006e00d854680e300fc59d915b0356022c555803f167625cc02f89f3166602ac03890fd225a2bac5618805108e2b62055c03f16761c849a3803f167606ac02f808b06d60f341e38679225a00da045c25903561c0c01f8b3b0e4225cc4f98b330ca601c45939733161a022c59a879d0e2a02ac59c886526964854a31853115d62b6458d8afd059a1f0c3c082dd0a6611dc379822d10a102ae01f8b3b03561c0c39089730f8a02c411480ab1bd211d42eb85691f6e32bc1f840b1876a1f140388b27007e2cecb998b0d0356022c59a843312e627cc599915b0e061c8409b87410d364fcc48c80c111de04243fe8e150162256a09bc3b50f8a01c4593803f16765ccc58681ab01162cd4219915b0e4257e40608109067a02e43448427077e2a641e44109a2b61c0c39085310b6e0b4c1ab83ca81833dc4718816f03123d0c2dd900481175ccc8ad870313521ac424a922128e2086c16b846318620f843ac826504ce33ca038c03f177a2cea01fc03f04b201c40608b270116119c5868b39222e24d43fe87891635022e0388b390fbe2bac1d4977101162b640028b330de22fcc4eb8a1a818310e429c807116722b64060823b16360bac15a819915862ccc1bf86f10eaa002c433871f083211d457e40c180e2022e57582dd16720eec3be87df2ee2073c3cc8b3523f22b0c80f8b1a80e31c0c3ef89730f0a125c33c934b2ee20e541e28b3515d62b6432a87990e262c6c354816301162c9c056806f0a7201c422487b50d36432a045c5331b1e35ac5869763158501c63c28539148900fe12c8071007e2bac060849707822b6458d8aab01162ccc1db979715f9022e24b86ff0d6e494433b808b242501c60388b3315562ce458d92991256216c45085e102121be41de80c112e225b40a08afd0bda02943af83170a86106425181c9049e11dc5b5845d23ba588c09b811708560e5c7794141807e2bac120856c80e32aac59c8b1b253224ac2f081090e4a00fc5758241077a))))) (q (q (q (ReplayFast.packedGroup 6 0x1364ad595db201103268b2901b151e084c00640c380c2028480a802b1e3e00e477780fb027200d402287fb1052030a01ec06100563c7c01c8eef01f600d47ee813d014240540158f1f00723bbc09c82072ea200f42cb4061814240540158f1f00723bbc07d813900c2116c22b845f04e6403c800901b003e0a047ee812b106220ac43688230192270c6ac859306b10326a9a8bdf09620642063c02b1e3e00e49d58eee817b02f4807406d814240540158f1f0abe40242ac80392ea2161c063806d166d031e0509015005634ac01c8eef0a9204dc80b40a1818e028480440c7819203fc01c89c1026e406400f900f049203840308f7b018e184c0158f1f1dde03ec09c84cf0ac22a1c0958e77105e5574456958e814300e407f8c990492038423281070fea03bc05083811f61041e07080ff1ef600341f483f1040a0cd47df40e1819203fc7bd80c70c2600ac78f80391dde04e401a804501c239dc00f89c1201e04dc083901909a64772083c44f08aa4024800840701fe00e412495411381038607080ff819219040ae8039218e0642070c03901b30d9c12440c9835603247a48f7b007209244e085bb20320a9c03840c99ef600e40b68eee8073046c01c40bd85e6400201cc0391ef602f40808a6329ce3f7406482b30ff202340b588e30fea0832064c0bd0192405401c8f7b0b76405c3118070817b03247bd8f491cbe05cc80b80b701b22f245df9215017903667bd8173202e02dc9338070819300e47bd815906c2405c31980c080733dec80c80390c26187c30e900f202a11bc274403981720a7c038402b8056556406480d900720ddc00f864f00e1036601580391ef60ddc80c861f0c3218748079017202a054c0c140c781c2031c80740c9805600e4a97836c80db4b0c8ba907525421a3ca9e402b80723dec1bb9019019201b480a861d01b240242ba802b020e0754ba89099166e03fc04383090f71041e1bb901900723dec03690150c3a032458d402b86ee406401c8f7b00da405430e80c90ab200ac11084930292041c80741498292038466081d50b31088606c956b2011036601c8f7b00da40540a48377203218740648559005611445d988c50ffe123421a9001080203648078469084a041e25984b10ff103662ac802b00da405422880391ef605240648377203218745d988c9115a038428740d381b20d9471b406d8ad603240a980391ef60ddc80c80d30c3e403c23785b5071e3f74083857120120d5c03687ad20360fdc7e4823901ee215c34b82211f7e270c3408ada80db054c01c8f7b00da0832069c0710193034c777837700720324327856b0ae200ac71e836706ae13e406fcad302322c22069c0c906ee00e405c864e819300e41bb829f0072054c31f90171ef60d8400f40c781be036406980c71f9238dc73b851304cd00ae9f38039003e00ac064803906ee4064807864f099e15c4804402b8192132401c837720320a7c7f582610056403caaf84cf201109869f38039003d03269f380391ef60ddc80c80710c3e007c80740c781be03640698fc91c6e39dcaae80c9095a12dc130403980720b5c807837720320e5c73b84d3018d0e5e7778367072e0ce66758f48818f031c80a8eef028a0b5c807845b029e069c7f180e701da003473b8e3707363ffc14a80430422081419c8fdc8737003419b83411f7e121c1498042872f51fc843928885af0b5c1cd814f0c860e847a49611072d0e861bb86430736058c879439b86ee300ca35810b07360e8432185c687430e6c30980c7202a5564777946b0046300c7a483772032403c22d83a11cee134c40a84932ade33aa1d0d5591dde300c7a4836719d50e6e063901506ee406416b900f0c3601c2063c1ab0c820ddc0638c0328d6042c2e340c786ee06ac32081070322053c06390f2871f1ec427f4377871e0ddcb088c03029e56241cbc191018f03b406394f2871f0ddc9f38eef1e9205fc67580ed10e108361fb800c840f3f7410682071f610dde9f38376870308347ee437799a632621b6d3e719310b3e07e804501c255c213bc6430321099e9ae826704ee0f3c16780c886cb038406f80d3201e3f2473b955d237e1c3c2568267079e098406442a78c32187c80b95e1201d081e7ee8207042208547df8fc920364f2c153436182e64f3c7a4433986723efa139c45108ae4024203900082430484139418388de4f420bbc139006a0114228879482e305dc0b881831d550d462508ff48687205cba641a586a206941fd433f816e19420d8c087036200da19ed14f00b50cee32180b680034dc46148000866759ac7f14311957e07f458f430f8bb25f0a058c16901610c361d6839b159d0c2e18f916108525954328430187ae2bc217fc1ab23ce01c203ed3e701720494091857d00fa4a9217ec5330caa1e7445f41779e5605dc75f42f1835603047bf4003873e000a176cc7b09ca1592144d0e304320a22174c3e521d90b9eb4983e485af053c93042d58012068c8a342d1838e00b200bc71f0a56005a129ce3920460db41298e7909d6407211cc15304710af6b6f929481d710e430840ad8cda03aa04cc0ad0c26456c04c8087011e0a92056c6ff015a0d7c04cc0ab22b6184c004401d803a0262086c01d0219062e00e818a831300740c4400f803a003a09bc01d026d0ace00e830c853f007428e401b803a) (q (ReplayFast.packedGroup 6 0x2d7406d805101ad00060d580af2cae00d404080a10002167ca97819101b70a8c06d4001834e03d40d586470bfe0002050c1a72cae00d404080af1fc603d40d5810d01425164b5982eb03920f4408e863b0001047614b85c90b8e1b7424887630a82148c0178e03068d043607a81ab026e21a491c88d70b9903b6b4a8af481430f2c5e780a0815f00d41b481ab1fc6069c07a80ae81b70f2c2f38d2481af386c01540cd96ae00aa057c0131aaa1d2204bc13b2e81016e70481a102ce42bc02d817b0055022e0158e2d031a3b9203ac5bf0115011604380088073321c1078bfc804f4aec3b180750e164ad485381c1278e03ec0138428800318dc43280130f72021c000813d008e001c3098039029e56d47f188d680731e7c43287bd030a1ac436086b70f72021c9f98b5d068a011494885c32b6e258c02882ad0c2e386c06b803880a31c0c6508288808b48e42e588d7092203cc0578d1a80732e340f28b7b1c363bb48088f1b02ee4012009c051002643440738bf8802701440ad81a700a200e407980e7008a0334003804700a2190c09b915b0e925f6435893f3012e004c3d7851514ee001c1178b0a802704dc2f3943d00261e649298a770cb5004e5928013160d033602880f301ce00e43218749000e1ac49f981370199011602880390c8603cc3a487af000e1ac49f980e701da04dc1128047066214a402240cd94ee2c42036d25300da24e42548145192501b68f088f3120e329c63e91cd188501163a483310af21ebc28a97d91c66456c1af8335065a0ae417085bd07260f1c5ab80cd00da1744598403980a2089409e8047000e184c0a3852d01e603b4323874900720cc42bc85c11a3500e607997d90e921ebc85086b127e61a6c71988d701ce03b44328097007201142e080db0af2104c8f981bd021a0b841298169073a17440934045998a011469d8f4d09a22e9c5cc8419175500e608e80e701da03cc067879f04ba036c714814900723cda06dc15b12de170406d4149840a0a4c7458e851ca605dc72b4147a1a2014619f852d0a5601420a2d53f057504f602385cf10ca347209dcee1084a11a4323413980ce105a09ac0250c9904ae28184db085e568a08dc7c507960ed4015403b8e0200ea088c79f1c2103fe1b4917304460a0a077c6992c261a5203cc5b70095009e38580790a42431401380ef07e503eeb4084852cf901d603a8bfd00ea321c52f80fa81df321c95a8d71023501d652f8c8701de56b4b28807900ea046ca2985b081df321c107409d8122321c57c8de5013a343c643809115f22e84bcb80090a4a024457c870b0faa1d8c853808d013a321c5d09797001217f43ed92b502360c7c6479161218a0f0cb40409d990e024457c8ba12f2e002438587d50ec6429c3ed92b501fe027407697b924de56bc88e93c70615024624980ef0e1a0444095929101da02bc0488e7e825703bc38697b3190e04ac09a82590012328a09acc8701de1c34bd987d50256046c0888763092619342fe8c8f27922f6a095c0ef0e1a1f6c088826d0926238430686e31cfd046e32881068223124c077870d0faa4ad43ed83c3190e046cb40842b1afa04443b287632f66343c54081ab006a595cb3788090c7a276493b951b0b8a15ec17d86e308821cfc34980308237044424992b5109a06acb2b842d150218f494541118926321c6148a63024a048c03a8c54820f0964004837081df124c64380ef033a041c077819d1a1e03bc0ce8bfd190e298a083d3b101f737841d340e1a56a219437f80e081df03bc24980fb014a041c0888c09074d04466438de11c3d041e6438c29014a177c2499365256a06acb2b842d006a17645408df91c7e202431e89d91c92318c6fd84570aba29fa07dc0ef0bbe2a9a077c0ef013e3e6c07d8c871b8d03fe31e800881f73e6c07780a5190e5eb45539767153d03be2498d7b1f3501de03c807701ea03cc66d40e1abf63d9405a8c890e9201e403b890481bb16ac1b840db865e051a06cc087073232c206bc0d701aa389a06bce6d01b63772069c53f0825034607882288193081409a40c782e2387205fc37b017d01160228cec80b70efc02d40b18ee62eb2027c04f0161030e31f833a817f0e1c0884069846201a432340bd8ed616f41c6406d80da3ff2050cc1118f101b67fd8ff91dce3fdc7fa814506a2100c53c404586ce0112030c13b059d011668d8a9317f900f603787b88073388c0ba8ed4806b01dc54d402b805600d40698f7a806b00ac06780351cee035c06880d5201e38dc7e4873709c612b41dc403586ce00ac71b80dd201e00e413b81aa80570284015803527da499a01ac039003e4fb4015c0a1202a00e40158f1f007a34ac2af9009008a00d406c80391dde56442298338808b028480a802b1e3e157c8048d2b0ab2116c22b80bc806b00e4777802b1e3e04e401e806d1cee15640508d2b018601847ee81e11f6240542af9009006a011403881370c7a05fc0c880ed252256bc3fa870f04d6003427690dd042232fc961859b1f7e02fc79383231dd5030e01c89c1056601c2030c0a1005600f46958039170e56240c8403d814240540158f1f00723bbc07d806114ca030c01e8061018e22ac050901500563c7c01c8eef01f65d442a49017069e19ac05b81370c86406480780e1019239da070c0a1202a00e4777802b1e3e) (ReplayFast.packedGroup 6 0x312070d7330916009c06081ab05ea03347bf803508da0f92033c0670a8d036e01382fe81af3dfc06ac5d101d9033605d804b80962b8205dc09906022d32057c5f11479027605580af0a625ccca3187850dfe1c848ad81cb092e19e40f6978f0b6e0f1c0a5823d01a607c204cc79f004e00fc12c408d804e1e7c04c8478807f00fc3cf806985ea009c004915a807f009c0d5807f0f3e0bd475c80691ed601fc034879f05ea00fa03fc06901f201fc5da83530f3e0eac12582f5011a009c0d58f6b004e0024a5382d1004e02742f4855717d24f0423c8044813b009c0d5824b016a2aec0528e1e811b009c0d582f5078e3da4573949903b101fe03480f900fe2a8438683ad0c5e2ae411b84ab09322b8c6fa8ae480ff01a41a9879f05ea009c0d58009075a18bc03f870d078608ec7b48f7901fe17cc2fa815f02a258648438ac1157a2f0417680ba80ff2a74120856d0dfe2a8c24c85d911962a92034c027018100fe01381ab29324a8c59281190cd63b1201cc319043e1b0a013d79f004d00d61e380cc804f035401a85e7011a009c01c8a3f0dfe179c8aa803f0a5a588c32290d102c25dac60587651806321c7288344807f193432388d717ba0574034403581aa023451685fd013a179cbb584df0dfe321c1e3807f0ca2595c01a8077007e336c168966a80ff1bfc03f8255191e0b4416c409d8bce0234013863d0073038401c408d804e179c643808d01230244568408d8bce009c04e85e70e1a1f6c1e180d72f66023206bc6cd01222b8a013c0270e16179c2428e7f2c6e28b452f93c701f609d419085252fd103562f38c87145a024404e886f01aa1c343ea97b30fb61d8c1e1889f278e2c1cbcb9453090a59f42f785d715ea2b8475c82af16622c5c08487250f860b7408c95d505fa2f1a06ac5e701222c1c013c5e72f2e1c2c5d08485004e39fc31e96572b5e120a025c3d7159d00a656d81fd156d008e0148023073e012a050c39d0141033e07395b71969032603885d50bb62c8a057cc871a4902a606a93fc80f317642ea8af880e717cc59640638ade01cc03c4059855625dc02c8a5880ab1244017404580aa4edc022927280ab023c0d594788033026c03180191c660b941c88055067e096406483b080c70064172809b1c660e443a4954f064e10e4ab94055813600641728749265a1ecc1fc401981520064172809b015e0e44372805500c6089419240af81520064043847e803302a417280af010e0064aa783911956047c6474019813600641d8833f04b1006604d82e5010e0064067838d0722502c1cc86eb048e01e2067c33f019d006604d833f0032597c067c0c904b1006604d833f266600ac1728019072249c4064c5bb11c9006604d933305ca0c94120813f00c609c43398019067e17b2054d0fd05ca0cac0548391048209c448140a985ca0cac054963904e238f2054c0a9010e0b9419380bb8a720e62054c2e5064e026c04380a9073217042de864c815302a494a85aa8153026c19f80fd11ca0cfc038409b85ca02ec06790fd01ea02a439b873d01ee02bc06b815721e20e4400f80c90202030c04d810c815303d499990fd019e02ec172808707e2036c7db839101ca0c54b0e959b015200ac00683f5172a3d7c1288f80815311a4054834904b503961f880e504b600ac00695e107ea37ca06dc0f507e2036c18a801e815314b405440db81ea0fc4115847121fa033c172832b2c3a080412f852d01e2184410181af03d2036a086c64b04b503d607a90d10522250207ec5bb0356096a072c52d0a5602a206dc1af1569035e17280f7015e32aa067c087037503262df825a817702e494a82e501720c9c0af832b044607d2057c2270d0902a61ad835d007d02861e6802a811b0244581408b84860b32041c15b015d020649488b50aa10146a2985ff00a1015e494893725ad014624585e50e0e51dc914916701ca144c2619623011a043c21183630352439411f9506808722c445a906f12524b5a019c0130f7900060198001034e03d4b2b803503563f8c46b87491c6607ec51686c28067049400081a72cae00d404080af1fc603d407381ab001a015c019893f1dca022c7f48e751c5a04dc4348c3307a2258c7f88fed04963f7c269845b052a0d0c021849b090e084c1058fe51fe656fc7d7403380ae00340d58033010604dc028896308b1020e0c8896307d62862019c0e7010600342f7805112c600cc1f58e7a8067003407a803307d64092019c00d0422039c33a81ab0c26134c1f58ef1028600cc50c845b10d2409a019c033019e4772041c00d0142020c028c051005502860d581370322020e4b183eb1c75015e00680f501ce033c5d78e01042219d40bd80a100560f2c1e8836b05d64d3c1258c9700ae0d04054844501063acc70591fb031e20a468d95fd10d2064a041c0fd070604a4415883702c9015e108808310322074425886301ae015c6f180bb1c49015e0be81751caa3b5c30780c912862adc56581b700ad035e1088e5d1e7202ee14982c8810702ec72e8e0b1e720a4c04140bb8706035c0ba8e550c1e02ea06bcde32a623892050c98106a6252a02dd7d50355014670d805b179d00060d580af00021e1472787b90a4621a431d8ce91a4a52141be8a3e800304940d380f52cae00d404080af0142000443487bd035600d400386b11806))) (q (ReplayFast.packedGroup 6 0x442007c0690013009c03880030182003c0048b1700362d3401f8ae1010e49cc3ec8b070b9e1414592866b0c6223744509215123d006e00784968013003c24b8027001e03040d580030036008c30884390011008e0138071000600f40168f7908720c3200dc00f004e03040d580030036008c01ec97908f251e200dc0270012021c41a9273003616ec06340238006009c0d580c1001e01c49db803d1ef20eb4011843915ba37d4568403d804e01c4001802d90d617d403f802388722b4a007c027018206ac0078003005a00f401185e9090a5934add837d00962fa4022808e809718444bc8f7c8047009c01e802d01820f0c1e080270356003c0018f7f06fa0de402580230a720114047812f0b9a1b8c10e40458f0a131a011c027004500f601683c307820e5401380c100e2000c5708ab501322d344328b250b9e17a408c8b0726da20f448f402d804e03040d58071001e000c01687c3007a2c5c02287850cf221945928b490bd22c1c02783c515c20b743c18119015e2cc429c806f00fa05bc75f404f962e11dc55a891f0df637ac44d4045800600f458b8027018201c45a6803f15c20f1421c8ab5166217c42c58045113a2c1a01ec02d072a009c06081ab00e2003c001804f0e3217d43f481df127a0afc40183fb069a00f40478f9c809f009c02783c700e200b4060800f0006016458984390f2625e458587e70b1624ec0228801061e2bda02cc02700e2000c4328b090b9e0e145238b0a809f009c06081ab00060f140278ad301322c4c3c28b0909765dd2027c3c5004e01c40168395018206ac00780030e3217d43f481df127a0afc40183fb069a0b5401ec0270f0a354c01e8610805b009c06081ab15ea00b455083c5159e0264578878509765dd4573402d801e000c5728719004e01c42fa87e9127a200c49c88a10dfe0e5406090b11b4a2b8c55c85e9090a1c94432808f0121008e30889791f39004603c8070801f000c1e98023001e303c06a802d019a1e14008846d078d003e011800f004e023c1e98067001d012e00180270dba1f4cadd40238046021c007804b0b761f62025c0270356008c0439273001e01642db8356805b003c001802701d5008e0078027092e0022007c00f0046003c24b915b000602ec0258439004e16ac0d580c108f23e547ba89791249008e0d083d30716009c0d593b72c32061c9d88104801f003c1e9800300461d8c016804f0dc600443f980d4809f009c0d583d3001e008c01685390e4e14fc2a0804f0b921f4c3f880d503f21c94045802e809f14e401382590b5616f41b8402d8a72009c12c85ab0ec6073c0d681ab06e1008e00783d3005a1fc406a81cf004e06ac3f88071004616fc027802701b9013e24286dd07861b8c64481cf0b7e0f040978d0e8047009c06081ab0b8a008c3e881ba805b003c013928305a202ec025843903560304011c027000616ac23c8f95022225e45a6400f8006009c007807100460f5c57285f501b5008e01380710f0a0f4c3f8800f000603540088023164a00b42e285cd0fa61c9403a402d962e1dac29c87272c2a2cc40f38b490be216140fb831c80231bac3718491091e2f4409681ef0a820b2a007c3d3039e151c2de88648007122c03580030fa6003c00887230c0100460358003001e16f43e8835709ee07741e3400f817a01ac00187d1004e06acb99802d212e013c28a800f0022073c03880d70189004600780bd00065ccc24583d300220f949968d348023000c84b80b4801f425c00180272e66004400783d300c60f9405ac3c12e6601ac2e7802d004e01c40608ae115aa4bdc56b4063809e425403580030fa617a42459325016a018a007c06b009e02e40138003002202f484b87d10a2a06acb9985e9005a073c06b8a35001e02d206bd4290095013e03580030fa21f4c01381ab2e6600b424585b701ae0384060804e81cb054c29b40e180d65ccc00187d1091616dc06b802705e1035e1ab81b501ae0f1a027c04f06ae012a027c3c10a3e2b840278ab6817b009c05e90970b5606ac27940638916018a06bd32507c902f6391806b00061f4424585bb0fa6008c03a4003800602f45318087054902f605e802700d6000c0d585e9018f485411a40bd892e000c01380090246150484a4003892e000c013806b035617a42d595470e56425a001c003004e06ac00f4003804e000c6618071004e06ac67988e48007009c03581ab000609640a688e4803716ec67981d10011000e03585e90916000caf582632ad601ac2dd873109164c9401381ab0bd200b400d9295152e2d5c6798b931ede3af4644854b075e5c62001d73300d6000c1f285470b7a16dc0d040038f0a009c0d580bd01aa031c00186d0817b02f42a340c5a04e40ac30e8f7e80d7009c0d58865091601ac37f872300be02462e485c50a8214ea035c0270356426c035802d190e2e84048406b804e20d42d58106805b01ac0169733004e06ac17a848b018a0f9499283c7092e017a062c02d004e06ac02f806b2e66122c01380c103560bd424b83c708da035a035c02d004e06ac02f88650b6e151a027c3d91efd00b624586ff0e460b3401380c103560bd43a780c5005a119c12281cd00d6013c5318601071214fc16682f5218610240f1848908260be421e88b90695031624586ff0e460b3417a813101c21e1424b83c70046) (q (ReplayFast.packedGroup 6 0x23042b1842f00865f8420a91e313522c3c0298b10800b00b403880771612174c585800b0e420ed40028929116a234c00c8b13039647cc587802b20ce0dec0bc8af68033002c016807120f22b4c1ef81392285005601b807680172b94016807100ee0ed40058b1716121dec2e993af125624a4491885b116a234c85a809b157a0f542a2977715a61d743ab872100360d5c0438b130cd61bd466685530a9e0d3434d8113082a09f423e81c3161e00543788af71b662a9400c81d30099026e005912d162d002e57283d700ee0ed401680711612002c9d78b0b12f2248c3cd950e806f1dec584402d961200b45898077006e149457b80a316161e5c5d1809b0dfa2c3a051c0770c0a009c58b4037806e5f5458b409b8b0e01dc2ee8ba30e122c3c49488d32ef241dc0574037805a2c4c584879300ee009c58580370d36161c29987bf027e028c04d8af70bba2e8c3848dd1161e24a437e82f72ef202be0438ad2814701dc1da802b005a2c4c5848793004e2c2c01b869b0b0e02bc309895d12b204dc01285e5199e067453080f327f2434457b841d01da413c780811701460d5460340af961200b458980772faa2c5c013879316165b3c01b409b80ee15b432c40378b0e01dc1da85e1199900b658480071616011c57b813d00ee1dec3848533125222d401680330b062e6c2a78d95161d00b603b869b0d6e0c5c5874027804e03e2014c43901a5009e016800b28a606ec05f876f2eae24a449188d320de2e1421c85fd0a7200dc00380bb00522b2455b8583004d00b600583b50bde10e429c81bb006e001c014859d0b42033401580af11ae00343a4809b2aa60712014c0b70059002e07c8071076a000c0028923125a41bc41f8439018202740b18195005217d406f909b0266007c005979901f62a5455b40fba10e127c01e4029a2f62e14188811900510276175843900e24d3c84b809d01220f4c2f79727170a2af2002c3b5275e24c458e930b26aa23b456a8b21000a2a9a07cc439023503de09780c10356076204dc0870ec6026c2e640f583d60272078c3d700cd03b61da87490c8e0afc2e783ff228a4d52075c07d082e00f2024c04901d62ad2024c0ed15620ed40158023007a10e455480f1153a071c0fe8aaf0e26012455686fd095d03c6558879306fe2a9a076c3b50056008c01e8385017103ae01180eb01da0bd401e86130356245cb5b85bb26a503b6075861301820ed454f808705ca131c5548aa725e217bc2f8872d154903ae01183df06ea01c2073d087027200f2070c03d0055013629e804d031102e61728087265a213c1af80b901ca1adc182834681bb37c45c24041835603047bb40218f0e011c8f180410d6e494423587b700424b7c18340dba1262b7206cc23307b61c6c3f240d78c82009204ac095253a0e4a06ac5f51bbd034e018802a81a3068c2ed8f9a819b18fc21c863917d243cc32288e11aed0256120809481930b9419e40c7882e16f40e7400380060322062c00324a501b6001806c817f000c68e40bd80060c0a05dc003051902d6001817a815f000c12740ab800632ca050c003191902760018c968137000c4b1409980062162048c0032719023e0019674811b000c816408b8006263203fc003131101f600183cc80f3000c597407780062c5203ac003159501be0018b4a80d7000c591406980062d3a033c00315e501960018b4680c7000c56f405d80062c1202cc003156501160018b408073000c3c8403180060f2a00fc0030bd900660ed80310e06011400f8cb1003201dc4474019800600ac00c8c8c803f007c39280590dca011418a955921da00e400c83e480730554a7a90f51719007e02281d30e060b8c00f823b25e6026c1c882d300ba235c00c94f901b1007e022805903b600c41718063003e32c4aac82e9261e32842388038803f016402281d303b60d7418a806507ca035400f9641275a4dfc886406586264c3c0688ca080c70164022870300c60d7418a806504ae1acc5ba874080cb018c3818747003f2dbc00f406385c632c4aac82e721d9011602c81db03ae00c4381831b077e09e413781ab008a018ca6a874708e229ac36140638e4a0f9406a910c808b0efc02c81d303ae0114392871f07ca07fc39340598062016404487f080b31c841f1870300b209ac138860d0b2901660d5803100be021c0e983572d7a1c84022870300b2040c090813100c9016604383570e4201140d582e312061304622404b866e5564658404583a6013c29a403186be01140e9804b19620efc018835700c6006c02c4063810e4894a14405987ca0156027846c806300c4996404f8822150402a4031808a0d7c0258cb104de074c38182e3010e16b468b80e5068a0d1c018821905621132025c04506360fba022d32d06be0b8c05c8328807f29540bc403d80060f4201bc0010b420452016c29d2c460582013c79320ed008e00180a0803744b40d8400f878e3672004c5d92159000e00180270012003c3c294630156006c64385310dfe1c840e5867922b65e3c0f6814b0b6e00dc12180d30315006e004800f01561e1428a946300061bfc8f98721039619e4432915b2f1e052c29885170b6e034c04e80bf03d9003e004802703560304007801b0dfe1c8490a8bbd08f216acb978c891cb63862007c00f15ba006e01380c103560024038808d177a) (ReplayFast.packedGroup 6 0x126175823b00d6184c0d181ab00920e440b3803700c60bbc0ec40498c2606ac0d1806b077e018c08c804914c63b2a024c2eb00d60efc0318119072a068c2ea86130476092c045807f004a4d3c1c9807507a61c6c97b8079212e067c04e8091000a011449c8935127624f42f788a110722004401937711b6066c0ca862b07fa141c07180850b220b0c05340438766036a01fc3b501c100de1df80c8806b115422e8bf0805f179402880ac805b167c05b4025801601a200dc04900b10056006801380361c0c02380072faa0504002801315f62be444c8b068027006c3818141000a5f541da80071b5224ac49188a120de00545988b25002600845a14013973635fc2c18012802b11dc381813d000e445c58c877b00422ca44a68b8f0a060054a3887991655006e1da802b000e008c05c803c802f1e7c0064015a22e5e64560400f838e12ba006c017001a0054007801b000a00b4017801b000a005c00a800d0dee003c3b887bf0bba1c244958929124624b4837883f006e010cbea8b310e322ea401f910f0bde0bd41e9802515d20e8c06c8ac1051600d2012c2f5039e058c531811907760654781819d004900fe00288a1008600fc2c18ad71416124c38c8ba9221e17bc14f8087111a2cac32a804d04fe242a026c3d30bde021c4b482db05be0b2c57485410a7e031ca04809680871e4cbea8b30807f2b5c04388d308ee1e8c34d847d1cce105455480a5094d00de384892911a622d42ee86fd0ee21efc3cb85870a664e9494b8087006e0bdcbea8ae0806f374406b8dc8805f00bc00d8005002e003c0068771002a2ca458e85dd274a5f545a1402f802a006c0028477002e003437b800f005e17743848ba3062e1064495869b0d3a2284595894d094e1c7c28187410e060294554402f8036001400b8015001a003c016cb190ee2124c05f93a52faa2c9200dc017001e00343b880150926146c5fc81410bfe0a6c05f83670e061bf409a956b0cd206745408929125a1904469883f003600b458c8aa7014a0ef47268e3f1c92065c2ae81630d6a4254085946a805b2e8c20c97df1551006e5948aad163a4384b2980a5081d005e00b853917f2050484b80930dfa00e427b4017801a005c3308039087206ec6f68028802f18140068017004e2c9200bc605001a005400b80271685005e3028439005a009c570400d802a003c00b800d0872018c035801b008a00b629c85fd092610e400280bf025e04647818f050186512c77f84d3099e395477d93bf019e43dc3558d5e803714e42fe84390926198420c803905420a645318d82802f124c5fc814105360d9c38186fd00d655ac02c88110089003603c800b00d21f0400284770e32445c49c801b001a1c0c37e8059008a07cc3298075267e07f4033400d80361c7c03c800b00d2001488b8939114a478449a871908ee03143e08017005a011432986f311f608b4166848f088200343a0869b239a01aa006c00b00d21c643e08653222e24d423b86f311f624dc4698939114a478403f808b0a06136c26e84312b461dcc3c9869b0e7e15cc3d1971d001a08442c6824d051e02a2016c00b00d21c64a2586ad0255006e03c800b00d2001488b89371182031400d401988661b3c0354015801e0054005806900ba1c04292848528a65bfc18f814100f2105400280c5222e24dc4608019008a512c00dc06b1ada019200cc00b00d2445c49c88f323c21dcc45e80650e3e51b4b8f85690d365aa402c4015801e1dc400a80190e0200fc29285e5090a514cb7f8141013e00141da802b003609d4bdc804904ca1a94566401b96621e5c292971f0e921c7c34d8b49123223cc48d82af1b0d006600a97d5160d005600a851b028217fc14d86ef0e021c0c37e8af9085e1d2c57f892b125223cc4698bc3160210fc57d813521c21a6c3a4833303fa008a00ac015000a0064491906f222e009c57d4019802a0ed405f9354802b001438c87930a4a1c04b7f93bf28a60c7c9618a770bde1f8c49a87fd002a1e24a1b8b1c802b001438c87930a4a1c04b7f93bf28a60c7c9618a770bde1f8c49a87fd0ee2512c1da802b019600545538b19163e09d4b678a1e802b17849aa400f80de26144c0801516061c0401f852528a65bfc18f8141169a003c59693bf2586001414285f7127224dc49a88f311821ff44988b3f28962d145908a1f063a1c14219820908be162474393952081005603797d5169a36a4491906f002a2fe40a0829b06ce1c0c37e8b2113c62d543fb8b3e802b01bc0138284801f0ed4037400ba1fa2ef403c806b0e42002c23a822d0e02019c3e197d500e244b403a808f002a018c00782dd105a01bc43a88732e6621840c0800500ca1c7435882b6802b5f54390800b08ea06c400a823d00450056bea807100d62ef403c85850e42002c23a87010b560d5cb99915b0a7e150400285b7005e06fc07784ed0f520192007c7750f2e14cc03387c300c6028416e9079002a245404789090956003a00ac79720f2265c48a400b80ba5f5403887212e5601e4035801f2e66001495f8947008a072c02d805e800b01dc0028027177a2c5a002c015005a01c44ae895900ee2c2c58485d30b0a001458b861112f21e6c28888d900ae18a4469800b162616ac16390570926007a005cb0b161214cc01680710b0a001458b879b12f2005403b85d300ae)))) (q (q (ReplayFast.packedGroup 5 0x94005871300ca1c6c03a93e10d36001c0b1934f00ce01e4000806f21c2244c8378020801701e4012800100de002c00280c5222e24dc00780651d2a01aa007c02500f2002c0029117126e23040628001003201ba005c00700f20094000806f0f2601fc005805d00d6161c0078071002217cc4cf821b284624dc28488c111a644c4b2990e1042a0182007c0010019002e035800b008a01e4012800100de1e4c00789370fc6267c2f7802f00e1003e000806f0b0e234c87080b10d3601946c28e950bde1082005c079004a0004037806b00a201c44cf893711a6438434d97a2800f001c0338047126a423c012800b07ae0dca005c047126e234c03c800100de018c0198079008e24dc4698007001601940338935211e000403780250d361a740228e6700b20f5c97e400b80ce0094000806f0f2601ac870869b27c201d405097dc800f001c007800100de002c23380170c2206ac0468f9c801f011c49b802d000e01944608079000201bc02c80370d3a011437e8017001e01c403a858b00760014382806a8077000403780250f2600ec5bf805c806f000403788d300674384035402d80f20094000806f0066011c01681fd00ea00941ec8a6b010e0bac49e8803000201bc3c9803700b202f4488906d1b4a5da416081e700e206741a68727068e012c9f380e50a6e02ac05b966b1d4d00de043965f073e00da016c047126e234c03c800100de018c83c802c808f0094000806f0f260084033800722f61f8c032871b03fa01d2019c5f3005b005c0384021800e009400084d500dd001e012800100f217cc0068070800300041b580a101a600041b580a1005600041ab800706d601f4b1f8054800f00041b5800b07ca001c043843906ae0af4a1482a927c6039403e807b2dba06e46d7826903fe1a34027827b0599001e005800106d60f9403a802507ae0284031803105ba06cc074879b0bde01e40978ee7023201aa000c067000e01c4000805900d6009405e81ab0182000c01080790f3617cc97b8def07a601d40738f9c8043001c0608001017a016403580250a7210e40758063017603dc03a85ef01b9001e023805d00420114003800100b201ac05c83b700c500060358025009201c402683bf00c61e0c08c8053269e01d40008033005a5162019c0790f365e6449b88b5027a00840238555008a106402e400185d608ec029839307a64d3c03a804d077e0e540248071004a067400080830b52053c1a393a903ce01e43cd9799127a200c1fe84670e0600840238033057e488434d806c80a701341df8a6306fa01ac0318119004a3bc41ec82b500e90136175823b0722059c01b80b50055) (q (ReplayFast.packedGroup 4 0x9c00a801d01762bd2011d0fd0043000400a811a80330064491906f0002004c038801d0be61e6cbcc917b157247e457740198002004c038801d076a4ebc5734015802a000400880710356034200bc001160e2bec2888af8802b10e40008015002e007400c8ae9018201c40008af50a222b9a00cc001076a43f400c83bf0055006606081ab0042017c00c402180020ed400d80c100e20084598802325e22c92011c5ef12fa13f400f84210a4d008600083b50b9e4dcc060807106de00844be85f309162b0428c801e804324b4400892320de030403885cf0c5645ec00f8485062214642c28ac0803b0dac00083b5005600c41ab801100e200040d580d106d60ed40158031002e10e406085b70033007c7ce84f512f9005e64d835680230054000400f800e2b74011800d00e243f45a68089035603047ce843900e5002e01e9086800f000417a803e800300040378017004a000403787930016003c88780f1000e0094000806f001e06ec0388897000a007401c400f800e003c21c8062801f0004037800f00ea24f4401802507b24dd400b808c801f003c033893711a60004037802507ba00640318011050e1ddc05940198872001a008c00f00ce421c17a803c801f0dac00380a10051002e00380250e361c643898075000a452c032400780d6) (ReplayFast.packedGroup 3 0x9c0128001002601c40608003090a1464004801b06de2afc2888ac08013000c24285190002004c0388405124641bc01380250046119c213897d0e3e45ec5c28ac6800700040098071080a24b440080030182009c0128023002a0ed400f80170082002401e802988ce0012013c02500460054000801300e20ed45708b25166202049d74025804600040098071002a00741da80270a722bd44ca899115c22c9404c93af125624b449788a110b620fc4018025159a0bac0cc8b432c36006c23380050182236c08c92d1160e066c0b18427010a03d4048871f07a617bc5a481a507fa18b410b82c5006a029a012c0010046))) (q (ReplayFast.packedGroup 2 0x6ac03880030046034400a82d501820084175800704760ed4145839305e216fc2a68005278202542fa8e651d720a541ff40078006003c00380150002000c00d8043124641bc0118ae10f265e6455b800b0041000e00e8025004e0024001801915d1002601380250002004c038801515aa2b5c06085108007) (q (ReplayFast.packedGroup 1 0x44038802315c203540144005800600340118021000e08ec001801500020ed403880c1080a0b544978803000a0f4c1fd93751d72159c43540058002) (ReplayFast.packedGroup 0 0x41da801500060084003800515ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36569 : (runProg 6 (evenMask 217) (s36569,get4 s36569 0) p36569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s36569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R (R Z7747 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z970,(R Z4476 u106 106),Z970,Z970⟩,⟨Z1659,(R Z5549 u106 106),Z1659,Z1659⟩,⟨(R u109 Z2430 109),Z6769,(R u109 Z2430 109),(R u109 Z2430 109)⟩⟩,⟨⟨(R u68 Z174 68),Z3619,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,Z4690,Z1123,Z1123⟩,⟨(R u117 Z1900 117),(R Z5787 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,Z7013,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3809,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,(R (R Z4997 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2029,Z6150,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7166 u64 64) u128 128),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4109 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1481,Z5177,Z1481,Z1481⟩,⟨(R Z2241 u123 123),Z6478,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2955 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z7778,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z4528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1744,Z5662,Z1744,Z1744⟩,⟨Z2465,(R (R Z6805 u64 64) u128 128),Z2465,Z2465⟩⟩,⟨⟨(R u14 Z237 14),Z3675,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1158,(R (R Z4907 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1945,Z5846,Z1945,Z1945⟩,⟨Z2674,(R (R Z7052 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z490 u106 106),Z3868,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1334,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1334,Z1334⟩,⟨Z2067,Z6234,Z2067,Z2067⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7282 u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4149 u106 106),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u14 Z1506 14),Z5255,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2275,Z6570,Z2275,Z2275⟩,⟨Z3072,(R (R Z7500 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4579 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨Z2493,Z6865,Z2493,Z2493⟩⟩,⟨⟨(R Z306 u15 15),Z3719,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1184 32),(R (R Z4928 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨(R u120 Z2710 120),Z7074,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3911,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1384 91),(R (R Z5045 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6310,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u120 Z2906 120) u128 128),Z7353,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z859,Z4228,Z859,Z859⟩,⟨Z1533,Z5302,Z1533,Z1533⟩,⟨(R u109 Z2334 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7601,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨(R u68 Z1848 68),Z5745,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3763,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),(R (R Z4951 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2005,Z6078,Z2005,Z2005⟩,⟨(R u117 Z2742 117),Z7123,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z595,(R (R (R Z4081 u15 15) u79 79) u106 106),Z595,Z595⟩,⟨(R u91 Z1429 91),Z5109,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2207,Z6394,Z2207,Z2207⟩,⟨(R u121 Z2932 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z914,Z4302,Z914,Z914⟩,⟨Z1594,(R Z5381 u106 106),Z1594,Z1594⟩,⟨(R u14 Z2367 14),Z6727,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3231,Z7707,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z7753 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4490,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2438 109),Z6777,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u1 Z186 1),Z3635,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨(R u117 Z1909 117),Z5800,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2639,(R (R Z7026 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z427 65),Z3835,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1317,Z1317⟩,⟨Z2041,(R (R Z6166 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u117 Z2786 117),Z7181,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4113 u15 15) u79 79),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1490,Z5191,Z1490,Z1490⟩,⟨Z2246,Z6494,Z2246,Z2246⟩,⟨(R u121 Z2976 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R (R Z7793 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z4552,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u106 106),(R Z5667 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2475 u64 64),Z6825,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z264,Z3690,Z264,Z264⟩,⟨Z1163,(R (R Z4912 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1950,Z5856,Z1950,Z1950⟩,⟨(R Z2691 u56 56),Z7058,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3876,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1338,(R (R Z5023 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u120 Z2072 120),Z6254,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2844 117),Z7297,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4166,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1510 14),Z5261,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2287,Z6602,Z2287,Z2287⟩,⟨Z3076,(R (R Z7511 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,(R (R Z7831 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,(R Z4586 u106 106),Z1070,Z1070⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨Z2502,(R (R Z6877 u64 64) u128 128),Z2502,Z2502⟩⟩,⟨⟨Z330,Z3729,Z330,Z330⟩,⟨(R Z1205 u56 56),(R (R Z4934 u15 15) u79 79),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R u53 Z2724 53),Z7080,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4056 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5050 u15 15) u79 79),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2149,Z6330,Z2149,Z2149⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R Z7361 u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z877,Z4246,Z877,Z877⟩,⟨(R Z1548 u96 96),Z5311,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6685 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R Z3180 u64 64),(R (R Z7651 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z4656,Z1107,Z1107⟩,⟨(R u68 Z1857 68),(R Z5754 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,Z6967,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z366 68),Z3780,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z4970 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2012,(R (R Z6098 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u117 Z2748 117),Z7130,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4087 u15 15) u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1446 u96 96),Z5133,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2216,Z6418,Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z7434,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z924,Z4312,Z924,Z924⟩,⟨(R u32 Z1609 32),Z5398,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u109 Z2382 109),Z6735,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3235 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7759,(R u1 Z17 1)⟩,⟨(R u4 Z987 4),Z4504,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1703 65),Z5572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u79 79),Z6784,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z208 65),Z3644,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,Z4707,Z1134,Z1134⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5806,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2658,(R (R Z7033 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨Z1326,(R (R Z5007 u15 15) u79 79),Z1326,Z1326⟩,⟨(R Z2056 u56 56),Z6194,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2806,(R (R Z7201 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4117 u15 15) u79 79),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R Z1498 u125 125),(R Z5225 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2255,Z6538,Z2255,Z2255⟩,⟨(R Z2998 u106 106),(R (R Z7478 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z3428,Z7800,Z35⟩,⟨(R u53 Z1032 53),(R Z4562 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1770,Z5678,Z1770,Z1770⟩,⟨(R Z2480 u64 64),Z6841,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z277,Z3707,Z277,Z277⟩,⟨Z1173,(R (R Z4918 u15 15) u79 79),Z1173,Z1173⟩,⟨Z1961,Z5868,Z1961,Z1961⟩,⟨(R u120 Z2697 120),Z7066,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u91 Z529 91),Z3880,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),(R (R Z5028 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2083,Z6278,Z2083,Z2083⟩,⟨(R u117 Z2848 117),Z7303,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4186,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5274 u106 106),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2292 u106 106),Z6638,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,(R (R Z7530 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3512,Z7837,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4598,Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z5718,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2506 u128 128),Z6889,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3754,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1215 120),(R (R Z4940 u15 15) u79 79),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1984,Z6014,Z1984,Z1984⟩,⟨(R u53 Z2729 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4066 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),Z5066,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2158,(R (R Z6346 u64 64) u128 128),Z2158,Z2158⟩,⟨(R u57 Z2918 57),Z7384,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z887,Z4266,Z887,Z887⟩,⟨(R (R Z1552 u78 78) u96 96),Z5356,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2359,(R (R Z6697 u64 64) u128 128),Z2359,Z2359⟩,⟨Z3203,(R (R Z7672 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,Z4672,Z1114,Z1114⟩,⟨(R u68 Z1863 68),(R Z5759 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2601,Z6978,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z373 68),Z3787,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z4976 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2020,Z6114,Z2020,Z2020⟩,⟨(R u53 Z2758 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4095 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1469,(R Z5150 u106 106),Z1469,Z1469⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z7446,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4394,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u32 Z1617 32),Z5411,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2406,Z6741,Z2406,Z2406⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z7731 u64 64) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R (R Z7767 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4510,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,Z5654,Z1729,Z1729⟩,⟨Z2458,Z6788,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,Z4730,Z1151,Z1151⟩,⟨Z1935,Z5838,Z1935,Z1935⟩,⟨(R Z2665 u123 123),Z7043,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u14 Z459 14),Z3861,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1330,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨(R u120 Z2062 120),Z6218,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2820 53),Z7252,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z677 14),Z4122,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u32 Z1502 32),Z5247,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2267,Z6554,Z2267,Z2267⟩,⟨(R u57 Z3010 57),Z7483,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3452,(R (R Z7807 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4568 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,Z5690,Z1789,Z1789⟩,⟨Z2485,Z6852,Z2485,Z2485⟩⟩,⟨⟨Z291,Z3713,Z291,Z291⟩,⟨Z1179,(R (R Z4923 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1968,Z5966,Z1968,Z1968⟩,⟨(R u120 Z2704 120),Z7070,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3884,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R (R Z5040 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6294,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u120 Z2897 120),(R (R Z7331 u64 64) u128 128),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z840 65),Z4206,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,Z5292,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u123 123) u128 128),Z7574,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3530,(R (R Z7845 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1097,Z4610,Z1097,Z1097⟩,⟨(R u4 Z1834 4),Z5732,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3759,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R (R Z4945 u15 15) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1995,Z6034,Z1995,Z1995⟩,⟨(R u117 Z2737 117),Z7109,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4077 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),Z5081,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u57 Z2925 57),(R (R Z7396 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z903,Z4286,Z903,Z903⟩,⟨(R u32 Z1562 32),Z5372,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u14 Z2363 14),(R (R Z6710 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7686 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3596,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,Z4683,Z1119,Z1119⟩,⟨(R u53 Z1877 53),(R Z5773 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2608,Z7005,Z2608,Z2608⟩⟩,⟨⟨Z387,Z3801,Z387,Z387⟩,⟨Z1299,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨Z2025,Z6130,Z2025,Z2025⟩,⟨(R u53 Z2762 53),Z7155,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4101 u15 15) u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1474,Z5164,Z1474,Z1474⟩,⟨(R Z2236 u123 123),Z6462,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2951 57),Z7450,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4418,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5526,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2423 u15 15) u45 45),(R (R Z6747 u64 64) u128 128),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z7749,(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4478,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),(R Z5550 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6770,Z2432,Z2432⟩⟩,⟨⟨(R u1 Z176 1),Z3620,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,Z4691,Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z5788 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,(R (R Z7015 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z3823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R (R Z4999 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7169 u64 64) u128 128),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4110 u15 15) u79 79),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1484,Z5182,Z1484,Z1484⟩,⟨Z2242,Z6482,Z2242,Z2242⟩,⟨(R u57 Z2956 57),Z7468,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7783,(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z4530,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1750,(R Z5663 u106 106),Z1750,Z1750⟩,⟨Z2467,Z6814,Z2467,Z2467⟩⟩,⟨⟨(R u14 Z243 14),Z3677,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1160,(R (R Z4909 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1946,Z5851,Z1946,Z1946⟩,⟨Z2675,Z7053,Z2675,Z2675⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3873,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1335,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1335,Z1335⟩,⟨(R u120 Z2068 120),Z6238,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7291 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4150 u106 106),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1507,Z5256,Z1507,Z1507⟩,⟨Z2276,Z6578,Z2276,Z2276⟩,⟨(R Z3073 u64 64),Z7502,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,(R (R Z7826 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4580 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨Z2495,Z6866,Z2495,Z2495⟩⟩,⟨⟨Z323,Z3721,Z323,Z323⟩,⟨(R u32 Z1187 32),(R (R Z4930 u15 15) u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1974,Z5986,Z1974,Z1974⟩,⟨Z2716,Z7075,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4050 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5046 u15 15) u79 79),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2138,Z6318,Z2138,Z2138⟩,⟨(R (R u120 Z2907 120) u128 128),Z7355,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z864,Z4230,Z864,Z864⟩,⟨Z1535,Z5304,Z1535,Z1535⟩,⟨(R u109 Z2336 109),Z6674,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7620,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3550,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,Z4649,Z1103,Z1103⟩,⟨(R u68 Z1851 68),Z5746,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,Z6943,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z353 4),Z3775,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4967 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2007,Z6082,Z2007,Z2007⟩,⟨(R u117 Z2744 117),Z7124,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z599,(R (R (R Z4082 u15 15) u79 79) u106 106),Z599,Z599⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2210,(R (R Z6398 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z915,Z4303,Z915,Z915⟩,⟨(R u91 Z1597 91),Z5383,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u14 Z2368 14),(R (R Z6730 u64 64) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3232 u64 64),Z7708,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,Z7754,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2439 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2439 109),(R u109 Z2439 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3637,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1128,Z4704,Z1128,Z1128⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5801,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2645,Z7027,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z428 65),Z3837,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R (R Z5003 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2052,Z6174,Z2052,Z2052⟩,⟨(R u117 Z2787 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4114 u15 15) u79 79),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1495 u125 125),Z5192,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R u121 Z2977 121),Z7474,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,(R (R Z7795 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z4553 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1763 u106 106),(R Z5669 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2477 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z270,Z3691,Z270,Z270⟩,⟨Z1165,(R (R Z4914 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1952,Z5861,Z1952,Z1952⟩,⟨(R Z2692 u56 56),Z7059,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z515 u15 15),Z3877,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1339,(R (R Z5024 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u120 Z2073 120),Z6266,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4170,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1511 32),Z5262,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2289 u106 106),(R (R Z6626 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3078 u64 64),Z7512,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,Z7833,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z4588 u106 106),Z1076,Z1076⟩,⟨Z1818,(R Z5708 u106 106),Z1818,Z1818⟩,⟨(R Z2503 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z3730,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1209,(R (R Z4935 u15 15) u79 79),Z1209,Z1209⟩,⟨Z1979,Z6002,Z1979,Z1979⟩,⟨(R u53 Z2725 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4057 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5054 u15 15) u79 79),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R Z7369 u64 64) u128 128),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z879,Z4250,Z879,Z879⟩,⟨(R (R Z1549 u78 78) u96 96),Z5312,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6686 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3181 u64 64),Z7656,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z4662,Z1108,Z1108⟩,⟨(R u68 Z1859 68),(R Z5755 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2584,(R (R Z6970 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨(R u68 Z367 68),Z3782,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4972 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2013,Z6102,Z2013,Z2013⟩,⟨(R u117 Z2751 117),Z7132,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4088 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2219,Z6422,Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z930,Z4374,Z930,Z930⟩,⟨(R u32 Z1611 32),Z5401,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2388,Z6736,Z2388,Z2388⟩,⟨Z3237,Z7723,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7760,(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4505,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨Z2454,Z6785,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z212 65),Z3645,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R Z2660 u123 123),(R (R Z7035 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨Z1327,(R (R Z5009 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2058,Z6206,Z2058,Z2058⟩,⟨(R u53 Z2817 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4118 u15 15) u79 79),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1499 u125 125),Z5228,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,Z6542,Z2256,Z2256⟩,⟨(R u57 Z3000 57),Z7479,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4564 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1782,Z5679,Z1782,Z1782⟩,⟨Z2481,Z6843,Z2481,Z2481⟩⟩,⟨⟨(R Z279 u78 78),Z3708,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z4919 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u120 Z2698 120),(R (R Z7067 u64 64) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u91 Z535 91),Z3881,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1370 91),(R (R Z5036 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2086 57),Z6282,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2891 120),Z7305,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z814 1),Z4188,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1515 32),(R Z5276 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2293,Z6642,Z2293,Z2293⟩,⟨Z3098,Z7535,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3521,(R (R Z7839 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1088,Z4600,Z1088,Z1088⟩,⟨(R u4 Z1828 4),Z5719,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6897,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3756,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1218 120),(R (R Z4941 u15 15) u79 79),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1986,Z6018,Z1986,Z1986⟩,⟨(R u53 Z2732 53),Z7095,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4068 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),Z5067,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨(R u57 Z2920 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z895,(R Z4274 u106 106),Z895,Z895⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨Z2360,(R (R Z6698 u64 64) u128 128),Z2360,Z2360⟩,⟨Z3204,(R (R Z7677 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z4674,Z1115,Z1115⟩,⟨(R u68 Z1864 68),(R Z5768 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,(R (R Z6981 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z377 68),Z3789,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z4977 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2021,Z6118,Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7148,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4096 u15 15) u79 79),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1470,(R Z5156 u106 106),Z1470,Z1470⟩,⟨Z2228,(R (R Z6446 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z2948 57),Z7447,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z942 u27 27),Z4398,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u32 Z1618 32),Z5416,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2407,Z6743,Z2407,Z2407⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z7732 u64 64) u128 128),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R (R Z7768 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4512,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨Z2459,Z6789,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z219 65),Z3671,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,Z4732,Z1153,Z1153⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨Z2666,Z7046,Z2666,Z2666⟩⟩,⟨⟨Z464,Z3862,Z464,Z464⟩,⟨Z1331,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1331,Z1331⟩,⟨(R u120 Z2064 120),Z6222,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u53 Z2821 53),Z7253,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z678 14),Z4126,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5251,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2268,Z6562,Z2268,Z2268⟩,⟨(R u57 Z3011 57),(R (R Z7485 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3454,(R (R Z7811 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4570 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1802,Z5691,Z1802,Z1802⟩,⟨Z2487,(R (R Z6855 u64 64) u128 128),Z2487,Z2487⟩⟩,⟨⟨(R Z302 u15 15),Z3715,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,(R (R Z4925 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1970,Z5970,Z1970,Z1970⟩,⟨(R u120 Z2705 120),Z7071,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3885,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1378 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2898 120),Z7339,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4213 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u14 Z1519 14),Z5295,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u123 123),(R (R Z7577 u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R (R Z7847 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1098,Z4612,Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z5740,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6928,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3760,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,(R (R Z4947 u15 15) u79 79),Z1235,Z1235⟩,⟨Z1998,Z6042,Z1998,Z1998⟩,⟨(R u117 Z2738 117),Z7114,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4078 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),Z5086,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z7400,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z908,Z4290,Z908,Z908⟩,⟨Z1568,(R Z5375 u106 106),Z1568,Z1568⟩,⟨(R u14 Z2364 14),Z6716,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7687 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,Z4686,Z1120,Z1120⟩,⟨(R u53 Z1881 53),(R Z5777 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2609,(R (R Z7008 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z389 1),Z3803,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z4993 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨(R u53 Z2763 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4102 u15 15) u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1475,Z5172,Z1475,Z1475⟩,⟨(R Z2238 u123 123),Z6466,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4420,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5531,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2426 u15 15),(R (R Z6763 u64 64) u128 128),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3327,Z7736,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,Z7750,(R u1 Z6 1)⟩,⟨(R u4 Z976 4),Z4480,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1680,Z5552,Z1680,Z1680⟩,⟨Z2433,Z6774,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z180 1),Z3621,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,Z4692,Z1125,Z1125⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5796,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2635,Z7018,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z422 65),Z3830,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,(R (R Z5000 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2032,Z6158,Z2032,Z2032⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4111 u15 15) u79 79),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1485,Z5184,Z1485,Z1485⟩,⟨Z2243,Z6486,Z2243,Z2243⟩,⟨(R u121 Z2973 121),Z7470,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R (R Z7786 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z4534,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1760 u106 106),(R Z5665 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2469,(R (R Z6817 u64 64) u128 128),Z2469,Z2469⟩⟩,⟨⟨(R u14 Z248 14),Z3684,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1161,(R (R Z4910 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1948,Z5852,Z1948,Z1948⟩,⟨Z2680,Z7055,Z2680,Z2680⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3874,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1336,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1336,Z1336⟩,⟨(R u120 Z2070 120),Z6246,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7294,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u32 Z777 32),Z4162,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u14 Z1508 14),Z5257,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2278,Z6594,Z2278,Z2278⟩,⟨(R Z3074 u64 64),Z7503,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z7827,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4582 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2498,Z6870,Z2498,Z2498⟩⟩,⟨⟨(R Z328 u79 79),Z3725,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1190 32),(R (R Z4931 u15 15) u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R u53 Z2721 53),Z7077,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4052 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5048 u15 15) u79 79),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2140,Z6322,Z2140,Z2140⟩,⟨(R u120 Z2908 120),Z7357,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z871,Z4234,Z871,Z871⟩,⟨Z1544,Z5305,Z1544,Z1544⟩,⟨(R (R u109 Z2342 109) u125 125),Z6678,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3158,Z7639,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,Z4651,Z1104,Z1104⟩,⟨(R u68 Z1853 68),Z5751,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2579,(R (R Z6945 u64 64) u128 128),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z361 68),Z3776,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R Z4968 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2008,Z6090,Z2008,Z2008⟩,⟨(R u117 Z2745 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1435,Z5114,Z1435,Z1435⟩,⟨Z2212,Z6402,Z2212,Z2212⟩,⟨(R u121 Z2934 121),Z7430,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z916,Z4306,Z916,Z916⟩,⟨(R (R Z1603 u79 79) u96 96),Z5389,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u109 Z2376 109),Z6732,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3233 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z7756,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4496,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2441 109),Z6780,(R u109 Z2441 109),(R u109 Z2441 109)⟩⟩,⟨⟨(R u65 Z206 65),Z3641,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,Z4705,Z1129,Z1129⟩,⟨(R u117 Z1913 117),Z5802,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2646,(R (R Z7030 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),Z3839,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5005 u15 15) u79 79),Z1320,Z1320⟩,⟨(R Z2053 u56 56),Z6178,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2788 117),Z7195,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4115 u15 15) u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1496 u125 125),Z5201,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2252,Z6526,Z2252,Z2252⟩,⟨(R u121 Z2979 121),Z7475,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R (R Z7796 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1023,(R Z4554 u106 106),Z1023,Z1023⟩,⟨(R Z1764 u106 106),(R Z5671 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2478 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3692,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1166,(R (R Z4915 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨(R u120 Z2693 120),Z7063,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u91 Z522 91),Z3878,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1340,(R (R Z5026 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u120 Z2076 120),Z6270,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2846 117),Z7299,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4178,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5265,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R Z2290 u106 106),Z6630,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,Z7518,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,Z7834,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,Z4594,Z1077,Z1077⟩,⟨(R u4 Z1822 4),(R Z5710 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2504 u128 128),(R (R Z6882 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3750,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1211,(R (R Z4936 u15 15) u79 79),Z1211,Z1211⟩,⟨Z1981,Z6006,Z1981,Z1981⟩,⟨(R u53 Z2726 53),Z7087,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4058 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R (R Z5055 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2154,Z6338,Z2154,Z2154⟩,⟨(R u57 Z2914 57),Z7373,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z882,Z4252,Z882,Z882⟩,⟨(R (R Z1550 u78 78) u96 96),Z5333,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6690,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R Z3182 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3586,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,Z4668,Z1110,Z1110⟩,⟨(R u68 Z1860 68),(R Z5756 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,Z6972,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z371 68),Z3784,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4973 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2014,Z6106,Z2014,Z2014⟩,⟨(R (R u117 Z2752 117) u125 125),Z7133,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4093 u15 15) u79 79),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1450,Z5137,Z1450,Z1450⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z7444,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z938 u27 27),Z4378,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 Z1612 32),Z5402,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6738,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z7726 u64 64) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R (R Z7762 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4506,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2455,Z6786,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z213 65),Z3647,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,Z4722,Z1137,Z1137⟩,⟨Z1929,Z5810,Z1929,Z1929⟩,⟨(R Z2661 u123 123),(R (R Z7036 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z444,Z3859,Z444,Z444⟩,⟨Z1328,(R (R Z5010 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u120 Z2059 120),Z6210,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2818 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4119 u15 15) u79 79),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1500,Z5229,Z1500,Z1500⟩,⟨Z2258,Z6546,Z2258,Z2258⟩,⟨(R u57 Z3001 57),Z7480,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,Z7804,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1044,(R Z4565 u106 106),Z1044,Z1044⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨Z2482,Z6844,Z2482,Z2482⟩⟩,⟨⟨(R Z280 u78 78),Z3710,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R (R Z4920 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1965,Z5958,Z1965,Z1965⟩,⟨(R u120 Z2699 120),Z7068,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z541 u79 79),Z3882,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1372 91),(R (R Z5037 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2091 57),Z6286,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 Z2892 120),(R (R Z7306 u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z817 1),Z4190,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5278,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R Z2294 u106 106),Z6646,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7551 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3527,(R (R Z7841 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1090,Z4602,Z1090,Z1090⟩,⟨(R u4 Z1831 4),Z5722,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6900 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3757,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1988,Z6022,Z1988,Z1988⟩,⟨(R u53 Z2735 53),Z7103,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4074 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),Z5072,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2161,Z6354,Z2161,Z2161⟩,⟨(R u57 Z2921 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z897,(R Z4275 u106 106),Z897,Z897⟩,⟨(R u32 Z1555 32),Z5362,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u14 Z2361 14),Z6702,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z4676,Z1116,Z1116⟩,⟨Z1871,(R Z5769 u106 106),Z1871,Z1871⟩,⟨Z2606,(R (R Z6991 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z378 68),Z3795,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R (R Z4978 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2023,Z6122,Z2023,Z2023⟩,⟨(R u53 Z2760 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4098 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1471,Z5158,Z1471,Z1471⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨(R u57 Z2949 57),Z7448,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4410,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u32 Z1620 32),Z5417,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2409,Z6744,Z2409,Z2409⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,Z7772,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4513 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨Z2461,Z6791,Z2461,Z2461⟩⟩,⟨⟨Z225,Z3672,Z225,Z225⟩,⟨Z1155,(R (R Z4904 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1939,Z5842,Z1939,Z1939⟩,⟨Z2668,Z7048,Z2668,Z2668⟩⟩,⟨⟨(R Z487 u78 78),Z3863,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1332,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1332,Z1332⟩,⟨Z2065,Z6226,Z2065,Z2065⟩,⟨(R u53 Z2822 53),Z7254,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,⟨(R u32 Z1504 32),Z5252,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2273,(R (R Z6565 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 Z3013 57),(R (R Z7487 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3455,(R (R Z7814 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4572 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1803,Z5692,Z1803,Z1803⟩,⟨Z2489,Z6859,Z2489,Z2489⟩⟩,⟨⟨(R Z303 u15 15),Z3716,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,(R (R Z4926 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨Z2706,Z7072,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z554 4),Z3886,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1379 91),(R (R Z5042 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2901 120),(R (R Z7342 u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4214 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u14 Z1520 14),Z5296,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u109 Z2328 109),Z6662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,(R (R Z7850 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1100,Z4613,Z1100,Z1100⟩,⟨(R u4 Z1837 4),Z5742,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3761,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z4949 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z6054,Z2001,Z2001⟩,⟨(R u117 Z2740 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4079 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),Z5087,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2196,Z6370,Z2196,Z2196⟩,⟨(R u57 Z2928 57),Z7401,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z911,Z4291,Z911,Z911⟩,⟨(R u91 Z1590 91),(R Z5376 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2365,Z6721,Z2365,Z2365⟩,⟨(R Z3209 u125 125),(R (R Z7696 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3614,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,Z4688,Z1121,Z1121⟩,⟨(R u53 Z1883 53),(R Z5781 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2611,Z7009,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z3806,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R (R Z4995 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2027,Z6142,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7159,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4103 u15 15) u79 79),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1476,Z5175,Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z6470,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2953 57),Z7458,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4473 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5536,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u109 Z2428 109),Z6764,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z7751,(R u1 Z7 1)⟩,⟨(R u4 Z978 4),Z4488,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z5553,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z6775,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z181 1),Z3633,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1126,Z4698,Z1126,Z1126⟩,⟨(R u117 Z1907 117),Z5797,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2637,(R (R Z7021 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5001 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2035,Z6162,Z2035,Z2035⟩,⟨(R u117 Z2785 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4112 u15 15) u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1487,Z5186,Z1487,Z1487⟩,⟨Z2245,(R (R Z6490 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u121 Z2974 121),Z7471,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z7790 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4542,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨Z2472,Z6819,Z2472,Z2472⟩⟩,⟨⟨Z251,Z3689,Z251,Z251⟩,⟨Z1162,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1162,Z1162⟩,⟨Z1949,Z5855,Z1949,Z1949⟩,⟨Z2681,Z7056,Z2681,Z2681⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1337,(R (R Z5022 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2071,Z6250,Z2071,Z2071⟩,⟨(R u117 Z2843 117),Z7295,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4164,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1509,(R Z5258 u106 106),Z1509,Z1509⟩,⟨Z2285,(R (R Z6598 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3075 u64 64),Z7508,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,(R (R Z7829 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4585 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,Z5706,Z1816,Z1816⟩,⟨(R Z2501 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3727,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1196 32),(R (R Z4932 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨(R u53 Z2722 53),Z7078,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4054 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5049 u15 15) u79 79),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2147,Z6326,Z2147,Z2147⟩,⟨(R (R u120 Z2909 120) u128 128),Z7358,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z873,Z4242,Z873,Z873⟩,⟨(R (R Z1547 u78 78) u96 96),Z5306,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6682,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R Z3179 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z4652,Z1105,Z1105⟩,⟨(R u68 Z1854 68),Z5752,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,(R (R Z6958 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z365 68),Z3778,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R u117 Z2747 117),Z7128,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4086 u15 15) u79 79),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1436,Z5131,Z1436,Z1436⟩,⟨Z2213,Z6406,Z2213,Z2213⟩,⟨(R u121 Z2942 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z917,Z4310,Z917,Z917⟩,⟨(R u32 Z1607 32),Z5397,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u109 Z2377 109),Z6733,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3234 u64 64),(R (R Z7717 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R (R Z7758 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4502,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z6783,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z207 65),Z3642,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1132,Z4706,Z1132,Z1132⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5805,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2649,Z7031,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z431 65),Z3840,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5006 u15 15) u79 79),Z1325,Z1325⟩,⟨(R Z2055 u56 56),Z6186,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2789 117),Z7197,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4116 u15 15) u79 79),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1497 u125 125),Z5207,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,(R (R Z6530 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u121 Z2981 121),Z7476,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3427,Z7797,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4556 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨(R Z2479 u64 64),Z6839,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3696,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R (R Z4916 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1959,Z5867,Z1959,Z1959⟩,⟨Z2694,Z7064,Z2694,Z2694⟩⟩,⟨⟨Z523,Z3879,Z523,Z523⟩,⟨(R u91 Z1368 91),(R (R Z5027 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2078,Z6274,Z2078,Z2078⟩,⟨(R u117 Z2847 117),Z7302,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4182,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1513 32),Z5266,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2291 u106 106),Z6634,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,(R (R Z7521 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R (R Z7836 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4596,Z1082,Z1082⟩,⟨(R u4 Z1825 4),(R Z5716 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2505 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,⟨(R u120 Z1212 120),(R (R Z4938 u15 15) u79 79),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1982,Z6010,Z1982,Z1982⟩,⟨(R u53 Z2728 53),Z7091,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4060 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1405 32),(R (R Z5056 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2157,Z6342,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7379,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z885,Z4258,Z885,Z885⟩,⟨(R Z1551 u78 78),Z5338,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,⟨Z3183,(R (R Z7666 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z4670,Z1113,Z1113⟩,⟨(R u68 Z1862 68),(R Z5758 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2600,Z6976,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z372 68),Z3786,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4974 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨Z2753,(R (R Z7136 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4094 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1458,Z5147,Z1458,Z1458⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨Z2946,Z7445,Z2946,Z2946⟩⟩,⟨⟨Z940,(R Z4382 u106 106),Z940,Z940⟩,⟨(R u32 Z1614 32),Z5407,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7729 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z7765 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z992,Z4507,Z992,Z992⟩,⟨Z1720,(R Z5653 u106 106),Z1720,Z1720⟩,⟨Z2456,Z6787,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z214 65),Z3649,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z4726,Z1146,Z1146⟩,⟨Z1931,Z5816,Z1931,Z1931⟩,⟨(R Z2663 u123 123),Z7038,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u14 Z453 14),Z3860,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1329,(R (R Z5011 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2061,Z6214,Z2061,Z2061⟩,⟨(R u53 Z2819 53),Z7250,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4120 u15 15) u79 79),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u32 Z1501 32),Z5233,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2264,Z6550,Z2264,Z2264⟩,⟨(R u57 Z3002 57),(R (R Z7482 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3443,Z7805,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4566 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨Z2484,(R (R Z6847 u64 64) u128 128),Z2484,Z2484⟩⟩,⟨⟨Z281,Z3712,Z281,Z281⟩,⟨Z1178,(R (R Z4921 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1966,Z5962,Z1966,Z1966⟩,⟨(R u120 Z2703 120),Z7069,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z546,Z3883,Z546,Z546⟩,⟨(R u91 Z1373 91),(R (R Z5039 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2093 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 Z2895 120),Z7328,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u1 Z825 1),Z4198,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u14 Z1517 14),Z5283,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u109 Z2322 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7563 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3528,Z7843,(R u4 Z150 4)⟩,⟨Z1093,Z4604,Z1093,Z1093⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6913,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3758,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1224 120),(R (R Z4943 u15 15) u79 79),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1992,(R (R Z6026 u64 64) u128 128),Z1992,Z1992⟩,⟨(R u53 Z2736 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4076 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),Z5074,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2162,Z6358,Z2162,Z2162⟩,⟨(R u57 Z2922 57),(R (R Z7394 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z901,Z4278,Z901,Z901⟩,⟨(R u32 Z1557 32),Z5366,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2362,(R (R Z6706 u64 64) u128 128),Z2362,Z2362⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z4682,Z1118,Z1118⟩,⟨(R u53 Z1874 53),(R Z5771 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,(R (R Z7000 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z379 68),Z3799,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,(R (R Z4991 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨(R u53 Z2761 53),Z7154,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4100 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1472,Z5163,Z1472,Z1472⟩,⟨Z2233,Z6454,Z2233,Z2233⟩,⟨(R u57 Z2950 57),Z7449,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4414,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u32 Z1623 32),Z5525,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2418,Z6746,Z2418,Z2418⟩,⟨Z3319,Z7734,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,(R (R Z7775 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4518,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨Z2463,(R (R Z6792 u64 64) u128 128),Z2463,Z2463⟩⟩,⟨⟨Z228,Z3674,Z228,Z228⟩,⟨Z1157,(R (R Z4905 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1942,Z5844,Z1942,Z1942⟩,⟨Z2670,Z7049,Z2670,Z2670⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3866,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1333,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1333,Z1333⟩,⟨(R u120 Z2066 120),(R (R Z6230 u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7256 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4142,(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1505,Z5253,Z1505,Z1505⟩,⟨Z2274,(R (R Z6566 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3052,(R (R Z7488 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3456,(R (R Z7816 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4578 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨Z2491,(R (R Z6862 u64 64) u128 128),Z2491,Z2491⟩⟩,⟨⟨Z304,Z3718,Z304,Z304⟩,⟨Z1182,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z1972,Z5978,Z1972,Z1972⟩,⟨(R u120 Z2709 120),Z7073,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3899 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1381 91),(R (R Z5044 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6306,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u120 Z2904 120),(R (R Z7352 u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z849 65),Z4226,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,Z5297,Z1531,Z1531⟩,⟨(R u109 Z2330 109),Z6666,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7596 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3536,(R (R Z7852 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨(R u4 Z1838 4),Z5744,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6934,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3762,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1253 57),(R (R Z4950 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨(R u117 Z2741 117),Z7120,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4080 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),Z5108,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u57 Z2929 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z913,Z4294,Z913,Z913⟩,⟨(R u91 Z1592 91),(R Z5380 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u14 Z2366 14),Z6725,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3211,(R (R Z7704 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3615,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,Z4689,Z1122,Z1122⟩,⟨(R u53 Z1887 53),(R Z5782 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2613,Z7010,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3808,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R (R Z4996 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2028,Z6146,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7162 u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z4104 u15 15) u79 79),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1479,Z5176,Z1479,Z1479⟩,⟨(R Z2240 u123 123),Z6474,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2954 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z966,(R Z4474 u106 106),Z966,Z966⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5544 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u109 Z2429 109),Z6766,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3333,(R (R Z7740 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36569 ok36569)
