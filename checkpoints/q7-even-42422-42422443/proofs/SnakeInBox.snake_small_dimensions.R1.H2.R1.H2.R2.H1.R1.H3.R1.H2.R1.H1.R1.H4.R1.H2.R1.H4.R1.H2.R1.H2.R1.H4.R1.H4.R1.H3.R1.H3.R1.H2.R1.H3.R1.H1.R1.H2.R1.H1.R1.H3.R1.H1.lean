import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37447 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2089209) (lf 855787289937690684) (lf 90117)) (node (lf 55528894341157) (lf 1035922481221517356) (lf 1044938478380875808) (lf 55528894341157)) (node (lf 9224227823600260169882) (lf 14630551642) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350219) (lf 1080976068271964236) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1384581) (lf 3260711) (lf 7674521151578461880332) (lf 1384581)) (node (lf 6862972516324592599178) (lf 102263507550266) (lf 990910677089189936) (lf 6862972516324592599178)) (node (lf 55531042021443) (lf 8855401020266358947884) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101206689) (lf 9372026973210245202010) (lf 15101206689) (lf 15101206689))) (node (node (lf 11879587985) (lf 3277145) (lf 8191327224318187470862) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 119855827943514) (lf 1044953874765119568) (lf 91882494582086001678942224)) (node (lf 121510062301387) (lf 837768493448773684) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 1022425976996937748) (lf 7584194637) (lf 7584194637))) (node (node (lf 7969822190145161576596) (lf 119855827861509) (lf 7969822184643240591382) (lf 7969822190145161576596)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522516036) (lf 1035927976699265078) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056371) (lf 1022424878290599968) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1138823) (lf 3178761) (lf 127558584074300) (lf 1138823)) (node (lf 56628540203047) (lf 1008901982968873006) (lf 8191327234213792120864) (lf 56628540203047)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 123160135155916) (lf 1080983764853276750) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 9597722763) (lf 3178809) (lf 7674638245168773726220) (lf 9597722763)) (node (lf 130304007577765) (lf 1008918475777507404) (lf 1044943977549709368) (lf 130304007577765)) (node (lf 98530627489893313900199942) (lf 6862999539014284247086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400238163494748198) (lf 1022398488668962828) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14161207443) (lf 3424613) (lf 1044923084412551188) (lf 14161207443)) (node (lf 3691421747) (lf 131950321729636) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 1144013269855010868) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 1022418280549646358) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805797013) (lf 688133) (lf 8191291199919214952470) (lf 10805797013)) (node (lf 9076653869361651925158) (lf 136351656640566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 981886979388637242) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 1022420480512458788) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155205) (lf 3293455) (lf 1022435875957178438) (lf 1155205)) (node (lf 2751782949) (lf 1008905279020367879) (lf 990895283120865316) (lf 2751782949)) (node (lf 140200551866543) (lf 9371756731943835041836) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479638) (lf 1144031961552699476) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 9887797121270329483268) (lf 3178821) (lf 990910674673270796) (lf 9887797121270329483268)) (node (lf 34637770743823) (lf 131950321729614) (lf 8191291220809935880252) (lf 34637770743823)) (node (lf 5973286981) (lf 981880382318821422) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110232232) (lf 1130517865075179532) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10256632912558071889926) (lf 3482023) (lf 990899680093700116) (lf 10256632912558071889926)) (node (lf 31339638579221) (lf 112161729380396) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192721) (lf 9372062981116543303732) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 1022407285701640218) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832279693) (lf 1106020) (lf 6789140497428692369440) (lf 14832279693)) (node (lf 11511308765289750265880) (lf 119860458373196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426882133) (lf 1035930175722520634) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130793) (lf 1022431475763118118) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 335879) (lf 3244315) (lf 1130525566756962392) (lf 335879)) (node (lf 8560118009301034123428) (lf 963870384875814966) (lf 990899681301659686) (lf 8560118009301034123428)) (node (lf 12416589985) (lf 981879282807193644) (lf 12416589985) (lf 12416589985)) (node (lf 15101321437) (lf 1008923970986836054) (lf 15101321437) (lf 15101321437))) (node (node (lf 2214731791) (lf 3244369) (lf 1044923084009897998) (lf 2214731791)) (node (lf 131403384938639) (lf 136348368306260) (lf 127558114328638) (lf 131403384938639)) (node (lf 6107553867) (lf 1008901980754280494) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 124809334865934) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 3416479) (lf 7969714098252183502870) (lf 2214797333)) (node (lf 134702591025301) (lf 11677630510) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1080963973643927606) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1022439171539320858) (lf 974899) (lf 974899))) (node (node (lf 15100813465) (lf 810742494416699397) (lf 990888685782564896) (lf 15100813465)) (node (lf 9150418326558640242840) (lf 14362001492) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 136903762043033) (lf 1117004865827668044) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 127558583975984) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286727) (lf 2040033) (lf 891816086956720188) (lf 286727)) (node (lf 95119098552483) (lf 1116987274514333740) (lf 8191210140623480274976) (lf 95119098552483)) (node (lf 4094124077) (lf 139652607492186) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 9372026965513663807564) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1646737) (lf 3522861) (lf 6051252709085342334988) (lf 1646737)) (node (lf 24741897609229) (lf 981886982274367546) (lf 7010609525898806263864) (lf 24741897609229)) (node (lf 97926090784102505085681668) (lf 981879283478380588) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 8855473106447699329120) (lf 843875) (lf 843875))) (node (node (lf 1204243) (lf 3391835) (lf 5903633724897170210836) (lf 1204243)) (node (lf 11879702701) (lf 1117012563281772634) (lf 1044957173836922968) (lf 11879702701)) (node (lf 114912724033677) (lf 918833286741590068) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1022435872601735188) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270046982567772170) (lf 11678048302) (lf 7010609507207108591638) (lf 1270046982567772170)) (node (lf 101717107957911) (lf 136351522422836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 9371981917422762115126) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1022435873407041568) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1022435875420307518) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1144009971790233646) (lf 1044957170078826528) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 6715398563727063498796) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 1035951066443415630) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403045515) (lf 3309881) (lf 1044936278015410188) (lf 10403045515)) (node (lf 130304812884109) (lf 1117004866700378188) (lf 1044949475107930168) (lf 130304812884109)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 1130491476795719692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3408231) (lf 990888684977258516) (lf 1220629)) (node (lf 3691405331) (lf 1080990363332509798) (lf 3691405331) (lf 3691405331)) (node (lf 100949364581849158054887438) (lf 9371909858729212428340) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 1022424877619511318) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684845205) (lf 14362001413) (lf 127558114000918) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 12482936890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 8043744288718243676218) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130743) (lf 1022431475628900388) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1105927) (lf 3227925) (lf 127558584156230) (lf 1105927)) (node (lf 3825541157) (lf 1035926877187244039) (lf 8191291207615796346916) (lf 3825541157)) (node (lf 1564861) (lf 819749696892747820) (lf 1564861) (lf 1564861)) (node (lf 139653010940118) (lf 123152013983828) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 13758505101) (lf 3293509) (lf 8191020979543525720078) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 117656670355540) (lf 999920076172542012) (lf 91277957943850287122137102)) (node (lf 14564270279) (lf 1116988373153202222) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 1130525561656688652) (lf 909421) (lf 909421))) (node (node (lf 118209782161559) (lf 3506547) (lf 8191327227616722354196) (lf 118209782161559)) (node (lf 33538661720085) (lf 119858310889516) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 7896125297933001785398) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 1130504671874973722) (lf 16175177961) (lf 16175177961))) (node (node (lf 990879889287708812) (lf 15436144742) (lf 8191093047033168429088) (lf 990879889287708812)) (node (lf 101717107974297) (lf 131955086458956) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865737) (lf 9372062984415078187066) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114409) (lf 127558583894054) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 335889) (lf 3244321) (lf 15571116252) (lf 335889)) (node (lf 3959808043) (lf 100064618643510) (lf 1044957170481479718) (lf 3959808043)) (node (lf 855787295642878112) (lf 1116987273641574444) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025179297) (lf 1080981565830103126) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3288473613) (lf 3391829) (lf 7969741115451901263886) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 981902375571374166) (lf 1044953873959813188) (lf 8781505959783715651726)) (node (lf 14698520779) (lf 9371954891426951331886) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 1022405086275698708) (lf 2056431) (lf 2056431))) (node (node (lf 5972959257) (lf 3539325) (lf 7674584207470803320854) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 11677761582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 8265105215404137693238) (lf 5704933395) (lf 5704933395)) (node (lf 1666396739890462770) (lf 1130493677161185312) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2617548835) (lf 837764092583575557) (lf 7010591498306157215776) (lf 2617548835)) (node (lf 34638576115739) (lf 15435874388) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962432152) (lf 963882477154910284) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 25502253116) (lf 1130507972423172152) (lf 25502253116) (lf 25502253116))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 972880880249536572) (lf 548875)) (node (lf 6641602578041397330052) (lf 1144008872412823596) (lf 7674737335355692335136) (lf 6641602578041397330052)) (node (lf 12685107373) (lf 136354475212896) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 131948912214094) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7379454317793767374980) (lf 3211569) (lf 7969714092754625363980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 1144016568860000314) (lf 8191201146618365050936) (lf 33538124849165)) (node (lf 918844288368394372) (lf 8855446056262632734764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 9372063005305799114848) (lf 1859779) (lf 1859779))) (node (node (lf 5570207763) (lf 3375457) (lf 6051252713483388846100) (lf 5570207763)) (node (lf 16174686383) (lf 123152013983751) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898132676) (lf 1008905279020580916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1022439171136667668) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550627475) (lf 12483338298) (lf 990896381692985366) (lf 12550627475)) (node (lf 135802102669463) (lf 12214452278) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 918836585276473402) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 1022439171941974048) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3244301) (lf 127558584090686) (lf 1597587)) (node (lf 127005875298467) (lf 837768490630152197) (lf 1044931881579446308) (lf 127005875298467)) (node (lf 12819325111) (lf 9371729710346070769708) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 126450683117646) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624369291) (lf 3473723) (lf 8191201122429109239820) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 8926167118) (lf 127558114279480) (lf 8707709976289488486540)) (node (lf 8486466154191170060422) (lf 9371765740242601426990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 1022418279878557708) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10182981044251920580612) (lf 3359083) (lf 990893083023835156) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 1144040758250029158) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1008905279289163828) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 1022435872735952918) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832607387) (lf 14630821978) (lf 8191075029336124031002) (lf 14832607387)) (node (lf 66524279136297) (lf 12483067962) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 9150548933142830039098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 127558583877668) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 581639) (lf 3162391) (lf 138003474939984) (lf 581639)) (node (lf 12416524455) (lf 1144013270459334708) (lf 1044931881713664038) (lf 12416524455)) (node (lf 12819243169) (lf 8264979109117012951084) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018337) (lf 131948912345172) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9961593089371192508422) (lf 3227975) (lf 8191029986742780477454) (lf 9961593089371192508422)) (node (lf 105015240155303) (lf 123151745449991) (lf 7969930293024530235454) (lf 105015240155303)) (node (lf 15638012101) (lf 1080959575597416494) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1022408384407977998) (lf 909411) (lf 909411))) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 7674539171474529533974) (lf 7896026202252887867526)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 8855355989767643299894) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177905) (lf 1022424877887946778) (lf 16175177905) (lf 16175177905))) (node (node (lf 990895282853150860) (lf 16643981317) (lf 7010510433512864399392) (lf 990895282853150860)) (node (lf 16711622839) (lf 14362001486) (lf 16711622839) (lf 16711622839)) (node (lf 103971162662587912732344344) (lf 1008918473160114252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641107641) (lf 1022424879364341808) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598057) (lf 3178789) (lf 6493893502061884063756) (lf 598057)) (node (lf 11611234467) (lf 1144014369366392837) (lf 7969840213335401267248) (lf 11611234467)) (node (lf 13624713411) (lf 94564711563308) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 9372062999808240975958) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436219409) (lf 3359063) (lf 8191183109130111352846) (lf 5436219409)) (node (lf 26941189365801) (lf 1080981567239487574) (lf 8191291226307494019142) (lf 26941189365801)) (node (lf 1679437) (lf 8855473078959908634670) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1022413882368851988) (lf 1859755) (lf 1859755))) (node (node (lf 12416393367) (lf 3441023) (lf 990883187553255446) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 9371909859828724056118) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1130500274231050272) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 918828891043889196) (lf 990893083829141536) (lf 11208532131)) (node (lf 11584834534455804051482) (lf 119861129461846) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909905947) (lf 8855419052257054507084) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884563640382) (lf 1022431476971077688) (lf 1720444884563640382) (lf 1720444884563640382))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 138003474776124) (lf 1138821)) (node (lf 810742502202318980) (lf 918829990421299246) (lf 990906277968871456) (lf 810742502202318980)) (node (lf 12685058221) (lf 16643981412) (lf 12685058221) (lf 12685058221)) (node (lf 123709890977997) (lf 117654455763022) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 2885787659) (lf 3424565) (lf 7674584201973245181964) (lf 2885787659)) (node (lf 97318390292645) (lf 112159112200268) (lf 1044939579503132728) (lf 97318390292645)) (node (lf 1630279) (lf 1144008871808630828) (lf 1630279) (lf 1630279)) (node (lf 13134568224772871192612) (lf 1144050653250650212) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 12013707411) (lf 3490145) (lf 7674566191972782178324) (lf 12013707411)) (node (lf 16174686377) (lf 1144037459715145824) (lf 16174686377) (lf 16174686377)) (node (lf 8707854107422429315212) (lf 1008905279020630068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 1022405086409916438) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698373275) (lf 638981) (lf 1044942875756363798) (lf 14698373275)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610110882003) (lf 981886979388588090) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 1022408385884373028) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 106501) (lf 3162383) (lf 124809335308356) (lf 106501)) (node (lf 8486322021408760414342) (lf 98964972666932) (lf 1044936279626022948) (lf 8486322021408760414342)) (node (lf 17114325175) (lf 8264952087519248678956) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 1144046255204073550) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 9887652990688889487364) (lf 3162431) (lf 7969885229540465754124) (lf 9887652990688889487364)) (node (lf 26941189349415) (lf 123154228576334) (lf 8191210156016643063868) (lf 26941189349415)) (node (lf 4899528773) (lf 8855274920576303972398) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 1022421578413490188) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12147925139) (lf 3375473) (lf 7969840197942238478356) (lf 12147925139)) (node (lf 12550824099) (lf 95669054717996) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 1035926877187637300) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341934) (lf 1130525562327777302) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684894349) (lf 15033475168) (lf 8191210137324945391642) (lf 12684894349)) (node (lf 11511025036863824265240) (lf 139650460008506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061472918) (lf 8486511182484352008250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307161176) (lf 1022420480646676518) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1630343) (lf 3293463) (lf 138004280246352) (lf 1630343)) (node (lf 15637749925) (lf 100064484245558) (lf 7674692302657953431590) (lf 15637749925)) (node (lf 1548473) (lf 918828888695078956) (lf 1548473) (lf 1548473)) (node (lf 1585320401457315872) (lf 8265123247394833252438) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95667176464518) (lf 3457357) (lf 6936696425724523053070) (lf 95667176464518)) (node (lf 131403519221903) (lf 131948912214021) (lf 990910678028714046) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 9371909855430677545006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 1022424877082640398) (lf 811051) (lf 811051))) (node (node (lf 1677910037) (lf 3187075) (lf 6936696430122569564182) (lf 1677910037)) (node (lf 103916265447573) (lf 100067235512366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823225868432) (lf 100062269653046) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16174948529) (lf 1022435873004388378) (lf 16174948529) (lf 16174948529))) (node (node (lf 158336117121048) (lf 17046741118) (lf 1044926383752790048) (lf 158336117121048)) (node (lf 16711622837) (lf 15435874382) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509769) (lf 1008918473160163404) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 1022435874480783408) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384583) (lf 3309861) (lf 6051198665889813790732) (lf 1384583)) (node (lf 12550791339) (lf 918836587491065914) (lf 7969930285327948841008) (lf 12550791339)) (node (lf 14161633475) (lf 8043744281021662281772) (lf 14161633475) (lf 14161633475)) (node (lf 15101304993) (lf 9371954915616207143002) (lf 15101304993) (lf 15101304993))) (node (node (lf 14026940559) (lf 3490135) (lf 990900779202691086) (lf 14026940559)) (node (lf 62125695672361) (lf 1144031962157006934) (lf 999920076843630662) (lf 62125695672361)) (node (lf 12248998395249496195084) (lf 7527109350565335220276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023323630321834) (lf 1130506870495608852) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877013) (lf 94567060045829) (lf 990888685111476246) (lf 14563877013)) (node (lf 34638441930791) (lf 12080234548) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369477) (lf 1008906378800791606) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 1022420480244023328) (lf 2023635) (lf 2023635))) (node (node (lf 12013854883) (lf 1008900883457245228) (lf 7674692299359418548256) (lf 12013854883)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 8855446073854818779212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114783967) (lf 124809335210040) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 548869) (lf 2089201) (lf 882808887701962812) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1035922479140667399) (lf 7674701306558673305632) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (node (lf 122610379350171) (lf 1144026463994675276) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1646725) (lf 3309863) (lf 8191029985643268849676) (lf 1646725)) (node (lf 1417261) (lf 102263641767994) (lf 8191327243009885143088) (lf 1417261)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 1035951066443448416) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 14027071633) (lf 3293529) (lf 999920073085534222) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1035947769988956250) (lf 999920077514719312) (lf 11216124826914795126800)) (node (lf 114912724082829) (lf 9371783757939645825076) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1130512368053829652) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 11543814188) (lf 990893083158052886) (lf 1269787)) (node (lf 65424633159703) (lf 12080414772) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531272257522515988) (lf 1080963973644058678) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 1022425977802244128) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204359) (lf 3211529) (lf 1022424880303865918) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1008901983103090734) (lf 1044953871543894048) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 136355548954736) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1117012562409111630) (lf 1826911) (lf 1826911))) (node (node (lf 10403029131) (lf 3211577) (lf 990888684440387596) (lf 10403029131)) (node (lf 103915728511117) (lf 112156897542149) (lf 7969930289725995352120) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 8264952088618760306734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 1022399588180606988) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013756563) (lf 3457381) (lf 7010501419716539875348) (lf 12013756563)) (node (lf 3959857203) (lf 136348368306276) (lf 3959857203) (lf 3959857203)) (node (lf 52232238784527) (lf 8043744285419708792884) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 846759199962005526) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805797005) (lf 1089620) (lf 990910675344359446) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 1008908577555513402) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114800375) (lf 1022421580024102948) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1220741) (lf 3326223) (lf 124809335324742) (lf 1220741)) (node (lf 3288670247) (lf 98964972798004) (lf 8191201135623248773156) (lf 3288670247)) (node (lf 140200551833775) (lf 6863008545114027376684) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160269373654) (lf 1008926169741606996) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 11610988683) (lf 3195205) (lf 999920072951316492) (lf 11610988683)) (node (lf 34637770711055) (lf 136348368306254) (lf 1044949475376365628) (lf 34637770711055)) (node (lf 5973352521) (lf 1008901980485697582) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129196200) (lf 1022435872064864268) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10256777027746147745798) (lf 3359091) (lf 990906277163565076) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 11543363628) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553310987325458780586000) (lf 8264979114614571089974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194345) (lf 1022408385213284378) (lf 16175194345) (lf 16175194345))) (node (node (lf 14832607381) (lf 15435874309) (lf 6936714450018637217824) (lf 14832607381)) (node (lf 11511308765289616048152) (lf 123158993305676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1080966172667314234) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 120957419937830) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 598023) (lf 3277083) (lf 127558584303704) (lf 598023)) (node (lf 1400875) (lf 981884783251111990) (lf 8191291208715307974694) (lf 1400875)) (node (lf 1515697) (lf 1008900880974069804) (lf 1515697) (lf 1515697)) (node (lf 123710025212065) (lf 8486511197877514797142) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288473615) (lf 3260753) (lf 8191093037137563779086) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 136348502523988) (lf 1044943978355015748) (lf 7010555477762724118670)) (node (lf 5302214667) (lf 8486511175887282241582) (lf 5302214667) (lf 5302214667)) (node (lf 1941707) (lf 127558583697422) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 3441021) (lf 990879889018322966) (lf 3825410069)) (node (lf 103915996881045) (lf 117659421818926) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1116992771199762486) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 1130525562596212762) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 810742499852582956) (lf 8191147090228696973344) (lf 1319057)) (node (lf 1531963) (lf 14630469716) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 1144026463994544204) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3113068) (lf 846777891659677752) (lf 3113068) (lf 3113068))))) (node (node (node (node (lf 548871) (lf 1974497) (lf 936852083230507068) (lf 548871)) (node (lf 99517145063587) (lf 1116987273641295879) (lf 1044939577892519968) (lf 99517145063587)) (node (lf 4094074925) (lf 15033204832) (lf 4094074925) (lf 4094074925)) (node (lf 122610245001371) (lf 117653516222542) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1384601) (lf 3457327) (lf 6493974566855176880140) (lf 1384601)) (node (lf 33538393350181) (lf 102263507681338) (lf 7674692312553558081592) (lf 33538393350181)) (node (lf 97926681079912863791333380) (lf 9371927868729675431980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075))) (node (node (lf 1543675923) (lf 3440987) (lf 6789077440436839301140) (lf 1543675923)) (node (lf 132503030849709) (lf 1117012563415990362) (lf 127558248792158) (lf 132503030849709)) (node (lf 121510062301325) (lf 8486421107193269551156) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 1130522263658627092) (lf 893005) (lf 893005))) (node (node (lf 1270064574753816586) (lf 12080685108) (lf 7674692293861860409366) (lf 1270064574753816586)) (node (lf 105015777091751) (lf 139650057355316) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721043) (lf 9372026953419035902006) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712114357) (lf 1130522264463933472) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335435) (lf 3326217) (lf 124809335259198) (lf 1335435)) (node (lf 127005875314855) (lf 1144009971924451374) (lf 8191102056431446442020) (lf 127005875314855)) (node (lf 1432179320012849198) (lf 6862972516317008347180) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690001999) (lf 1080987063388209230) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476787339) (lf 3359035) (lf 7010609501709550452748) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1117004866834595916) (lf 990910677626060856) (lf 6936768500368374268044)) (node (lf 127008023044291) (lf 8043600166933097791534) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 1022407284762116108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801122323) (lf 3424615) (lf 7010591491709087449108) (lf 46732801122323)) (node (lf 12282405043) (lf 1080990363466727526) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 8265123228703135580212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1022425977131155478) (lf 7449731119) (lf 7449731119))) (node (node (lf 14832328853) (lf 14362386518) (lf 1044957169407737878) (lf 14832328853)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8265105217603160948794) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 1022435873675477028) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3277077) (lf 1022435876628267088) (lf 122887)) (node (lf 3825606697) (lf 1080962875541815348) (lf 990910676283883556) (lf 3825606697)) (node (lf 12819308721) (lf 9371765739143089799212) (lf 12819308721) (lf 12819308721)) (node (lf 139652943790294) (lf 1035951066443415636) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 13758734477) (lf 3342661) (lf 6124994650483552600078) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 117656804573268) (lf 8191237178713918963774) (lf 91277957943849737030778894)) (node (lf 15638012103) (lf 1144009971320078382) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 127558583681036) (lf 893027) (lf 893027))) (node (node (lf 118209782145171) (lf 3539315) (lf 1044953870738587668) (lf 118209782145171)) (node (lf 11363464596172608782372) (lf 123156845821996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 132505178579145) (lf 8265060179407863906358) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 846761398985261082) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990895282853200020) (lf 16107044869) (lf 1044925284241145888) (lf 990895282853200020)) (node (lf 136901614297269) (lf 136353133035596) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426865689) (lf 112155823816780) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114393) (lf 1022418282294476848) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 598033) (lf 3277089) (lf 127558584352862) (lf 598033)) (node (lf 3959775267) (lf 1035927978913873974) (lf 7674674293757002055728) (lf 3959775267)) (node (lf 4765294659) (lf 1144008871808450604) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 1144031961552814166) (lf 15101321425) (lf 15101321425))) (node (node (lf 5435957261) (lf 3424597) (lf 7674638246268285353998) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1008923973335646294) (lf 999920076709412932) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 1035923578652753966) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 1130491477332590612) (lf 1958091) (lf 1958091))) (node (node (lf 5973155865) (lf 3359103) (lf 8191093041535610290198) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 126455514972206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 8486466144289054965814) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1022408385615937568) (lf 2023669) (lf 2023669))) (node (node (lf 2885984291) (lf 837764097616855084) (lf 7305739403486046912544) (lf 2885984291)) (node (lf 34638576050203) (lf 16107044948) (lf 34638576050203) (lf 34638576050203)) (node (lf 9150593986187843141784) (lf 8855401037858544992332) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 882806688678707256) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 1022435875286089788) (lf 286739)) (node (lf 774711505958748292) (lf 810743599364210734) (lf 7969885240535582031904) (lf 774711505958748292)) (node (lf 1548475) (lf 139653010145376) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029609626) (lf 136347495596110) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1138699) (lf 3244337) (lf 990879888347234316) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 1144016568994218042) (lf 7674701319752812838968) (lf 90673421238059478307651620)) (node (lf 109964384813188) (lf 9371954890327439704108) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859747) (lf 1080990361923141732) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 3408225) (lf 6789122476433113088020) (lf 1812127763)) (node (lf 11879686313) (lf 123154362826848) (lf 11879686313) (lf 11879686313)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1130525562193559572) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698111123) (lf 12483354682) (lf 8191210135125922136086) (lf 14698111123)) (node (lf 105015642841239) (lf 12214501430) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 8855355991966666555450) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 1130525562998865952) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1022425980218163268) (lf 1597603)) (node (lf 127005875364007) (lf 837768495663366196) (lf 7010591500505180471332) (lf 127005875364007)) (node (lf 12819325103) (lf 7527082324569524437036) (lf 12819325103) (lf 12819325103)) (node (lf 69825364451415) (lf 131948912345166) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 1044938477038698508) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 117656804573262) (lf 1044957171689439288) (lf 8707709974640019669132)) (node (lf 1035945575462789254) (lf 837765193437495342) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870067985174806694) (lf 846753702403866636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 83418980840614172431630340) (lf 3391851) (lf 1044936278552281108) (lf 83418980840614172431630340)) (node (lf 12550856883) (lf 1144046255673950320) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 8486511179185817124916) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 124809334931478) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805747853) (lf 14630469639) (lf 1044923084815204378) (lf 10805747853)) (node (lf 66524279136281) (lf 126456320278586) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191327264458147414166) (lf 8265123232001670463546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1022413883576811558) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1171591) (lf 3211543) (lf 1022439175163199568) (lf 1171591)) (node (lf 15637749927) (lf 837769595174993974) (lf 7674674288259443916838) (lf 15637749927)) (node (lf 1564849) (lf 9371783753541599313964) (lf 1564849) (lf 1564849)) (node (lf 53332689952801) (lf 139646433263700) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9961593105863934074886) (lf 3260743) (lf 6125039686479826386958) (lf 9961593105863934074886)) (node (lf 97318524477583) (lf 123154362794068) (lf 990906279982137406) (lf 97318524477583)) (node (lf 14564335817) (lf 1116988373153251374) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 1022413881966198798) (lf 909387) (lf 909387))) (node (node (lf 963870386017198214) (lf 3424633) (lf 8191048005539336503318) (lf 963870386017198214)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353681) (lf 100061195911222) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 1130512368456482842) (lf 16175145169) (lf 16175145169))) (node (node (lf 1318945) (lf 16644087928) (lf 7305658338692754096160) (lf 1318945)) (node (lf 136901614297257) (lf 14630469710) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048106303450790821912) (lf 112156897558604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712016089) (lf 1022425978875985968) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 79791760605869320014184452) (lf 3195173) (lf 6936615359831718608908) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1144014369836744758) (lf 8191201142220318539824) (lf 12550774955)) (node (lf 14161584323) (lf 1080958476085788716) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 1008926170010091610) (lf 15101305049) (lf 15101305049))) (node (node (lf 9731956877) (lf 3408215) (lf 7010609502809062080526) (lf 9731956877)) (node (lf 62125695688749) (lf 1080981567373705302) (lf 1044949476047454278) (lf 62125695688749)) (node (lf 42336231399437) (lf 9371981913024715604014) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 1022418280415428628) (lf 2056395) (lf 2056395))) (node (node (lf 14563877015) (lf 3473791) (lf 8191102048734865047574) (lf 14563877015)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1022418281220735008) (lf 2007219) (lf 2007219))) (node (node (lf 11476967587) (lf 94566926106668) (lf 8191183119025716002848) (lf 11476967587)) (node (lf 11584834534455803985946) (lf 123159664394326) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909840411) (lf 9371927886321861476428) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563509310) (lf 1130517868027969592) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 999902478013808700) (lf 1204357)) (node (lf 1368103) (lf 95666437734446) (lf 8191291205416773091360) (lf 1368103)) (node (lf 1548469) (lf 17046683748) (lf 1548469) (lf 1548469)) (node (lf 15101305051) (lf 1144031961552699470) (lf 15101305051) (lf 15101305051))) (node (node (lf 5033271307) (lf 3522869) (lf 8191093036038052151308) (lf 5033271307)) (node (lf 95119232770189) (lf 963882479503720524) (lf 7969876246530466807864) (lf 95119232770189)) (node (lf 47834058006599) (lf 9371981911925203976236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 9372063014101892137072) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3514795) (lf 7969714097152671875092) (lf 14161191059)) (node (lf 16174686353) (lf 126452763508836) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 1035926877187506228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 1130491477466808342) (lf 8523751535) (lf 8523751535))) (node (node (lf 120409073868947) (lf 1089614) (lf 990900779739562006) (lf 120409073868947)) (node (lf 135802505322647) (lf 12214632502) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 1008908577555464250) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 1022413883442593828) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 172037) (lf 3211535) (lf 1022439174357893188) (lf 172037)) (node (lf 8486322024707362447494) (lf 98961684070407) (lf 7010609514903689986084) (lf 8486322024707362447494)) (node (lf 17114325167) (lf 810742497637990444) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 981902372551442516) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 9887797105876965343236) (lf 3309887) (lf 7969930265536739541004) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 8926298190) (lf 1044942878306500668) (lf 34637904994343)) (node (lf 5436416071) (lf 9371783754641110941742) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 1022424876948422668) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147957909) (lf 3408241) (lf 990895282047123476) (lf 12147957909)) (node (lf 12550824083) (lf 98967589650476) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 1144013269855141940) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 127558583762966) (lf 1974385) (lf 1974385))) (node (node (lf 14832377997) (lf 15033171975) (lf 1044953871141240858) (lf 14832377997)) (node (lf 11511308765289750364200) (lf 13690847308) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 8855446063959214129210) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161144) (lf 1022421580158320678) (lf 206716307161144) (lf 206716307161144)))) (node (node (node (lf 57349) (lf 3326231) (lf 124809335472216) (lf 57349)) (node (lf 12416589993) (lf 100060793061383) (lf 7674701309857208188966) (lf 12416589993)) (node (lf 12685025441) (lf 8855355984270085161004) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401457250336) (lf 981902373222563926) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95667109314694) (lf 3490125) (lf 7305631307199385174030) (lf 95667109314694)) (node (lf 96218744414351) (lf 131950321729620) (lf 8191327250706466537534) (lf 96218744414351)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 13355938164704931299370) (lf 1022425976594284558) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214797335) (lf 3219847) (lf 7010483406417541988374) (lf 2214797335)) (node (lf 134702859493557) (lf 102266258800686) (lf 134702859493557) (lf 134702859493557)) (node (lf 1080987069898653840) (lf 1035927976699084854) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8892402629997261095088) (lf 1130522264061280282) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 158336117121040) (lf 17046683655) (lf 6936768493214165762080) (lf 158336117121040)) (node (lf 136901614280873) (lf 16107044942) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930391) (lf 112156897607756) (lf 136904298930391) (lf 136904298930391)) (node (lf 9187586568371679461560) (lf 124809335144496) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646727) (lf 3162407) (lf 7231790286609372577804) (lf 1646727)) (node (lf 11745452171) (lf 918836587625283642) (lf 990906279042613296) (lf 11745452171)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272273) (lf 1035947767908565082) (lf 15101272273) (lf 15101272273))) (node (node (lf 10805715085) (lf 3178841) (lf 1044943974731137038) (lf 10805715085)) (node (lf 62125695672337) (lf 1008926172224684122) (lf 1044957172628963398) (lf 62125695672337)) (node (lf 12249124497688531386380) (lf 837768491972378676) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 1022421578950361108) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 100064484048903) (lf 8191147084731138834454) (lf 12416458905)) (node (lf 34638441930775) (lf 12080283700) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972369429) (lf 8486511180285328752694) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023603) (lf 1130506871300915232) (lf 2023603) (lf 2023603))) (node (node (lf 12013887651) (lf 1008900880973791239) (lf 7969840204539308245024) (lf 12013887651)) (node (lf 9224227824150620029082) (lf 136353804124246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 9150593979034708475980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114587327) (lf 138003474743352) (lf 17114587327) (lf 17114587327)))))) (node (node (node (node (node (lf 90119) (lf 2089185) (lf 1022424880169648188) (lf 90119)) (node (lf 88255274378863047984037892) (lf 1080958477495304236) (lf 7969849211738563002400) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439131) (lf 9371981929517390020684) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1253521) (lf 3326247) (lf 7305604284502109274124) (lf 1253521)) (node (lf 26941055131685) (lf 963872580610506759) (lf 999920075367235632) (lf 26941055131685)) (node (lf 55531042054213) (lf 9371909854331165917228) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 1080987063388242016) (lf 1859683) (lf 1859683))) (node (node (lf 14027202705) (lf 3342681) (lf 127558113935374) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 1035947770123173978) (lf 1044957173300052048) (lf 11216124826914795094032)) (node (lf 121509793849485) (lf 918833285265195060) (lf 121509793849485) (lf 121509793849485)) (node (lf 893029) (lf 1022431474555158548) (lf 893029) (lf 893029))) (node (node (lf 50031738707987) (lf 11543830572) (lf 8191183113528157863958) (lf 50031738707987)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531270608053633044) (lf 1144014369366769718) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 1022431475360464928) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335431) (lf 3227913) (lf 1022431477373730878) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1080959577006932014) (lf 999920074293493792) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1144034160575987790) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11476770955) (lf 3227961) (lf 8191147079233580695564) (lf 11476770955)) (node (lf 103915460010125) (lf 112156897542151) (lf 990906279579484216) (lf 103915460010125)) (node (lf 98531217821735768226848774) (lf 9371756733043346669614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 1022401787203895308) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161240211) (lf 3506533) (lf 7231862348601457147924) (lf 14161240211)) (node (lf 3959873587) (lf 139646903238756) (lf 3959873587) (lf 3959873587)) (node (lf 52232104501263) (lf 8265105214304626065460) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 1022420479572934678) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832378011) (lf 688135) (lf 8191327228716233981974) (lf 14832378011)) (node (lf 9076626847213796245654) (lf 112162668904506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1116994970223018042) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 1022424878559035428) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1351813) (lf 3178773) (lf 1022439174492110918) (lf 1351813)) (node (lf 3825541159) (lf 98962757812231) (lf 8191210142822503530532) (lf 3825541159)) (node (lf 1144019321196298414) (lf 7896026213243641315372) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479638) (lf 119853479051348) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 13758472331) (lf 3227973) (lf 127558113918988) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 139646433083399) (lf 990910677894496316) (lf 91276186993368266130636814)) (node (lf 13490512069) (lf 1035923578652573742) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 124809334849548) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 8191291198819703324692) (lf 84023517546404981246148614)) (node (lf 33538930286613) (lf 11543412780) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 837769592960401462) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194321) (lf 1022413882771505178) (lf 16175194321) (lf 16175194321))) (node (node (lf 14832607373) (lf 15436128358) (lf 7674584212968361459744) (lf 14832607373)) (node (lf 12416639157) (lf 13691027532) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 1144016568390025274) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 124809335062566) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 204805) (lf 3178785) (lf 124809469722718) (lf 204805)) (node (lf 3154485291) (lf 981884783385329718) (lf 8191327237512327004198) (lf 3154485291)) (node (lf 1515681) (lf 94564711514156) (lf 1515681) (lf 1515681)) (node (lf 123710025179345) (lf 8855446079352376918102) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957263) (lf 3342673) (lf 7305658328797149446158) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 139646903238740) (lf 990906280384790596) (lf 8781505959783715651750)) (node (lf 6107521091) (lf 8855446057362144362542) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 1022401787740766228) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 3473789) (lf 8191075027137100775446) (lf 5972893717)) (node (lf 134702322458773) (lf 119858445107246) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 1144014369366638646) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 127558583795738) (lf 811059) (lf 811059))) (node (node (lf 15100813457) (lf 810742494416699399) (lf 1044931881311010848) (lf 15100813457)) (node (lf 34638710399027) (lf 15033172052) (lf 34638710399027) (lf 34638710399027)) (node (lf 1008925627905540248) (lf 8043744298613848326220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25502253116) (lf 1022420481854636088) (lf 25502253116) (lf 25502253116))))) (node (node (node (node (lf 155659) (lf 139654621692128) (lf 1022431477239513148) (lf 155659)) (node (lf 99517413499043) (lf 1144008872278605868) (lf 990899680899006496) (lf 99517413499043)) (node (lf 1423171021246464044) (lf 126458870415456) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 120410684874907) (lf 123151745450062) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1646745) (lf 3522863) (lf 7231844329804901122060) (lf 1646745)) (node (lf 26941055082509) (lf 1080966174076698682) (lf 7969840217733447778360) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 1008900881242652716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811043) (lf 9150666047623862812768) (lf 811043) (lf 811043))) (node (node (lf 1812111379) (lf 3490139) (lf 8191029990041315360788) (lf 1812111379)) (node (lf 11879702697) (lf 1144034161046044762) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323533) (lf 8855355988668131672116) (lf 130306155323533) (lf 130306155323533)) (node (lf 892973) (lf 124809334915092) (lf 892973) (lf 892973))) (node (node (lf 1270064576834265106) (lf 12214902838) (lf 8191201127926667378710) (lf 1270064576834265106)) (node (lf 105015777091735) (lf 102266795671606) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 9372062982216054931510) (lf 52232775721031) (lf 52232775721031)) (node (lf 16645005492) (lf 124809335013408) (lf 16645005492) (lf 16645005492)))) (node (node (node (lf 1597579) (lf 3178765) (lf 138003474792510) (lf 1597579)) (node (lf 100617059360931) (lf 819754097153851444) (lf 1044926384021225508) (lf 100617059360931)) (node (lf 1432213954964701238) (lf 7895990184446622285868) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825498701911) (lf 1117015860944044110) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624270987) (lf 3391803) (lf 7674692288364302270476) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1144026464464650316) (lf 8191327247407931654200) (lf 8707709976289488486564)) (node (lf 963880284776317062) (lf 8264961095818015064110) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394278) (lf 1022408384273760268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801155093) (lf 3457383) (lf 7231952420594004721684) (lf 46732801155093)) (node (lf 12550840499) (lf 1117019160351539302) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 8855419039062914973748) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1022431474689376278) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684845197) (lf 14362402902) (lf 7674566195271317061658) (lf 12684845197)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976533143) (lf 963872581550260282) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 124809335046180) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3293461) (lf 1130522267685158992) (lf 188423)) (node (lf 11342766245) (lf 1116991672560844852) (lf 999920074561929252) (lf 11342766245)) (node (lf 12819308705) (lf 7527109346167288709164) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 1080987063388209236) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 6936651389728249266190) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 123151745449989) (lf 8191246185913173721150) (lf 97318524510375)) (node (lf 14027399365) (lf 1008901980485746734) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 1022398488803180558) (lf 893003) (lf 893003))) (node (node (lf 819738705199775878) (lf 3252619) (lf 999920073488187412) (lf 819738705199775878)) (node (lf 11363464596172608782356) (lf 11543543852) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 132506252353741) (lf 918834386253217846) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 1022420479841370138) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282853200012) (lf 16107217008) (lf 6789149504627947126816) (lf 990895282853200012)) (node (lf 12416639145) (lf 139651667968076) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769417) (lf 963882476215320652) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238745) (lf 846773493613166640) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 335897) (lf 3293473) (lf 138004280361054) (lf 335897)) (node (lf 3959775243) (lf 1080963975053443126) (lf 1044936280431329328) (lf 3959775243)) (node (lf 5570601027) (lf 963864884029325356) (lf 5570601027) (lf 5570601027)) (node (lf 123710025113761) (lf 9150621006130030886998) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 3473749) (lf 990888684574605326) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 117656804687958) (lf 1044957172494745668) (lf 8781505959233624260750)) (node (lf 14698504387) (lf 1080959575597547566) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1022407285298987028) (lf 1958059) (lf 1958059))) (node (node (lf 10268893333) (lf 3383707) (lf 7305658333195195957270) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 131953073193006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 8855401025763917086774) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 1130494776672829472) (lf 2056437) (lf 2056437))) (node (node (lf 3422855203) (lf 918828890909671468) (lf 7674674284960909033504) (lf 3422855203)) (node (lf 32439015923739) (lf 16643981396) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454455960) (lf 8265123241897275113548) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 69826438225983) (lf 1022424879901212728) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 120958896332860) (lf 548883)) (node (lf 810740302977712260) (lf 819750798618968110) (lf 1044943975939096608) (lf 810740302977712260)) (node (lf 12685107381) (lf 15435874404) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 981902372551442510) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1006739467) (lf 3260721) (lf 8191075021639542636556) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 112159112151116) (lf 990896383974686776) (lf 90673421238059478307651596)) (node (lf 112163408068740) (lf 1035922479141126188) (lf 112163408068740) (lf 112163408068740)) (node (lf 1603340847750594628) (lf 1144040757645852772) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 10134659219) (lf 3440993) (lf 6936696429023057936404) (lf 10134659219)) (node (lf 11879686289) (lf 1117015861816655968) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 1144013269854961716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 127558583746580) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627467) (lf 13691297868) (lf 990899680227917846) (lf 12550627467)) (node (lf 100617327796375) (lf 117659958689846) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 102260219166778) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 127558583844896) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 1022431477776384068) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 918833288956182580) (lf 7969822192339821985828) (lf 6715398561535624495238)) (node (lf 17114325179) (lf 810742496161595436) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 139646433263694) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1155085) (lf 3244349) (lf 1044942875085275148) (lf 1155085)) (node (lf 8707709976289488437388) (lf 119855693643854) (lf 7674701321951836094524) (lf 8707709976289488437388)) (node (lf 1035945575395639430) (lf 8043618181331607306286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 1022420478901846028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981059645284720644) (lf 3457387) (lf 7010609506107596963860) (lf 10182981059645284720644)) (node (lf 12282388643) (lf 1144046255808168048) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 8855446060660679245876) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 138003474464790) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684894357) (lf 14630838362) (lf 6936768489915630878746) (lf 12684894357)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 981886980059775034) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1022418281623388198) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3227927) (lf 1130525566220091472) (lf 1237127)) (node (lf 11879653541) (lf 918834388467810358) (lf 990893084231794726) (lf 11879653541)) (node (lf 1564833) (lf 918828887218683948) (lf 1564833) (lf 1564833)) (node (lf 53332287299617) (lf 1144046255204073556) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 783705509597364358) (lf 3293511) (lf 6493974567954688507918) (lf 783705509597364358)) (node (lf 131403519221927) (lf 8926298196) (lf 8191291221909447508030) (lf 131403519221927)) (node (lf 15638077641) (lf 8855401021365870575662) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 846754801915494414) (lf 909355) (lf 909355))) (node (node (lf 963870385950048390) (lf 3449251) (lf 6125039690877872898070) (lf 963870385950048390)) (node (lf 99517816152213) (lf 139649520484396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 981884780365332534) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175145137) (lf 1022431474957811738) (lf 16175145137) (lf 16175145137))) (node (node (lf 158331889188880) (lf 16644104312) (lf 7969741125347505913888) (lf 158331889188880)) (node (lf 12416622761) (lf 15033172046) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584074776) (lf 1144026463994495052) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712016057) (lf 1022431476434206768) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1187975) (lf 3227941) (lf 7674485122781442850828) (lf 1187975)) (node (lf 11611234443) (lf 1144014369366392839) (lf 7674701315354766327856) (lf 11611234443)) (node (lf 13624729795) (lf 1116987273641623596) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 8486511200076538052698) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10805715087) (lf 3424599) (lf 7674692289463813898254) (lf 10805715087)) (node (lf 62125695688745) (lf 1117010364392734806) (lf 8191327255104513048646) (lf 62125695688745)) (node (lf 44535388872717) (lf 9372026949020989390894) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 846758100450377748) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 3506559) (lf 6789194535126662774806) (lf 10805780629)) (node (lf 34638441930803) (lf 102266661453876) (lf 34638441930803) (lf 34638441930803)) (node (lf 14698569875) (lf 981884781036519478) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 1130504672277626912) (lf 2056439) (lf 2056439))) (node (node (lf 12013838499) (lf 94566926155820) (lf 1044936279357587488) (lf 12013838499)) (node (lf 11584825526706189451290) (lf 14362116182) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 50033349713947) (lf 1008918473428697164) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884026638398) (lf 1022435875017654328) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1130525564877914172) (lf 1335429)) (node (lf 30239724216359) (lf 95666437783598) (lf 1044949473497317408) (lf 30239724216359)) (node (lf 1548461) (lf 131956831289446) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 1008926169741606990) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812062219) (lf 3424567) (lf 7305658327697637818380) (lf 1812062219)) (node (lf 103915728511141) (lf 981896877879017548) (lf 990899682509619256) (lf 103915728511141)) (node (lf 56630151028807) (lf 9372026947921477763116) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 138001326563388) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10403111059) (lf 3375461) (lf 990879888884105236) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 126450683117575) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 44535523139655) (lf 1080962874132299828) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 1022408384944848918) (lf 7584211023) (lf 7584211023))) (node (node (lf 120409073868939) (lf 638983) (lf 8191246163922941165590) (lf 120409073868939)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 102261292908602) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 1022418281489170468) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 303109) (lf 3244303) (lf 127558584139844) (lf 303109)) (node (lf 8486322024707295297670) (lf 963869285229969460) (lf 7674692301558441803812) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 8486313016404165951532) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862871) (lf 1008923970718318676) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 990906276626694156) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 126452763508814) (lf 7969930291925018607676) (lf 26941189316623)) (node (lf 5973286983) (lf 8265060175009817395246) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664621465800) (lf 1022425976460066828) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 810731505810817156) (lf 3441009) (lf 8191201126827155750932) (lf 810731505810817156)) (node (lf 6863008549520194945170) (lf 100067101294636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 9371981916323250487348) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171728) (lf 138004279771158) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14832607393) (lf 15033491552) (lf 999920073890840602) (lf 14832607393)) (node (lf 11511308765289750364184) (lf 13690896460) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777753) (lf 9150593969139103825978) (lf 1777753) (lf 1777753)) (node (lf 1693419988264353848) (lf 1022424878693253158) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 139271) (lf 3162395) (lf 138003475005528) (lf 139271)) (node (lf 15637815465) (lf 100064484294710) (lf 990896382766727206) (lf 15637815465)) (node (lf 1548465) (lf 9150503889449974857772) (lf 1548465) (lf 1548465)) (node (lf 1585320401054597152) (lf 8855419057754612645974) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187857) (lf 3457359) (lf 7674566188674247294990) (lf 1187857)) (node (lf 105015105904783) (lf 131948912214023) (lf 1044953873557159998) (lf 105015105904783)) (node (lf 5302231115) (lf 981880382990008366) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 1022431474152505358) (lf 1958125) (lf 1958125))) (node (node (lf 3825410071) (lf 3375485) (lf 7305631311597431685142) (lf 3825410071)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898621072) (lf 981884780365381686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 124809334964250) (lf 974947) (lf 974947))) (node (node (lf 1297089471455625232) (lf 17046757502) (lf 7674638256163890004000) (lf 1297089471455625232)) (node (lf 16711622825) (lf 16643981390) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509721) (lf 1035940071327039564) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089211) (lf 1022439173015715888) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187973) (lf 3211559) (lf 990873291277369356) (lf 1187973)) (node (lf 12550758563) (lf 102263507501114) (lf 8191291214212866113584) (lf 12550758563)) (node (lf 1613893) (lf 963864884968865836) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1080983764853358682) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456909) (lf 3211609) (lf 990906276760911886) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1008926172358901850) (lf 990910679236673616) (lf 11215841098488869093392)) (node (lf 12249124496039062568972) (lf 837768492375031860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 1130507970007253012) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563942553) (lf 112159246352389) (lf 1044931880639922198) (lf 14563942553)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 8855446061760190873654) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 1022421579755667488) (lf 2056419) (lf 2056419))) (node (node (lf 8338730055520019054755) (lf 1008900883591462956) (lf 990895282852429856) (lf 8338730055520019054755)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 9371954907919625748556) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9408965512754617893054) (lf 1130525564609478712) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155655) (lf 2040049) (lf 1130511271226540092) (lf 155655)) (node (lf 88255274414891845003001860) (lf 1080958476085460999) (lf 990896382364074016) (lf 88255274414891845003001860)) (node (lf 4094124085) (lf 136354072559706) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 9150666036628746534988) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1384593) (lf 3457325) (lf 7674539165976971395084) (lf 1384593)) (node (lf 33538393350187) (lf 963872583899070522) (lf 1044957171152568368) (lf 33538393350187)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 1144037459110953056) (lf 827491) (lf 827491))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 1044957168870866958) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 1080983766262743130) (lf 999920078051590232) (lf 11216124826914660876304)) (node (lf 121510062301381) (lf 8265060178308352278580) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1130517865612050452) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738707979) (lf 11678031918) (lf 1044936278686498838) (lf 50031738707979)) (node (lf 101717107957927) (lf 131953475846196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522401300) (lf 9150620988537844842550) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 1130517866417356832) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597575) (lf 3260681) (lf 972881979761164350) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1116988374025961518) (lf 127558114082848) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 123152013983822) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 13624254603) (lf 3277113) (lf 8191183108030599725068) (lf 13624254603)) (node (lf 130303739076749) (lf 1080976069681348684) (lf 8191291218610912624696) (lf 130303739076749)) (node (lf 98531217821735768159698950) (lf 819750794927980590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 1022405085738827788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 990882087907393556) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 139647037456484) (lf 3691405347) (lf 3691405347)) (node (lf 100949364644900102929465414) (lf 9150548929844295155764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 1130506870629826582) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094669) (lf 1106004) (lf 999920073622405142) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 12482887738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1144016568389894202) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 936838889090973732) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1613957) (lf 3195157) (lf 1130525565549002822) (lf 1613957)) (node (lf 3288670245) (lf 1035926879268028468) (lf 7674728330355460833316) (lf 3288670245)) (node (lf 12819341473) (lf 8264961094718503436332) (lf 12819341473) (lf 12819341473)) (node (lf 139653010940122) (lf 1080983764853276756) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 11611021453) (lf 3260741) (lf 1044957168736649228) (lf 11611021453)) (node (lf 91277957880799342247591950) (lf 139647037456462) (lf 8191327249606954909756) (lf 91277957880799342247591950)) (node (lf 14027399367) (lf 1080959575597367342) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621220008) (lf 1022439170599796748) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10256777044238889312262) (lf 3424627) (lf 990910675210141716) (lf 10256777044238889312262)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298454544) (lf 9371783759039157452854) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 1022418280818081818) (lf 16175194289) (lf 16175194289))) (node (node (lf 846764701211852940) (lf 15435874311) (lf 990882088712699936) (lf 846764701211852940)) (node (lf 101717107974313) (lf 126457528238156) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332377) (lf 9372026955618059157562) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456441) (lf 1130525563401519142) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 204817) (lf 3211553) (lf 138003609256030) (lf 204817)) (node (lf 3959791659) (lf 100064484425782) (lf 999920074696146982) (lf 3959791659)) (node (lf 1450145) (lf 1080958476085739564) (lf 1450145) (lf 1450145)) (node (lf 15101321433) (lf 9371954913417183887446) (lf 15101321433) (lf 15101321433))) (node (node (lf 2214731789) (lf 3375445) (lf 7674593210272011567118) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 139647037456468) (lf 1044949475913236548) (lf 8781442908838841073806)) (node (lf 13758980291) (lf 9150593962542034059310) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1130488178797658132) (lf 1958115) (lf 1958115))) (node (node (lf 3825475609) (lf 3506557) (lf 1044923084546768918) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933443) (lf 8043744286519220420662) (lf 5704933443) (lf 5704933443)) (node (lf 679987) (lf 1022407286104293408) (lf 679987) (lf 679987))) (node (node (lf 1843361) (lf 819749699107340332) (lf 6936804522011184791584) (lf 1843361)) (node (lf 34638710399003) (lf 819284) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 8265105227498765598796) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3113020) (lf 1022421581366280248) (lf 3113020) (lf 3113020))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 1130517868296405052) (lf 286731)) (node (lf 99517413531813) (lf 1144008871808172039) (lf 1044942876427452448) (lf 99517413531813)) (node (lf 12685107381) (lf 131956428636256) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 6711574606) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1646761) (lf 3178801) (lf 7674566187574735667212) (lf 1646761)) (node (lf 33538393350157) (lf 1116994971095728186) (lf 990895284463042616) (lf 33538393350157)) (node (lf 112713432342723) (lf 8486511174787770613804) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 9372026976508780085344) (lf 1892579) (lf 1892579))) (node (node (lf 3422724115) (lf 3318163) (lf 7674539170375017906196) (lf 3422724115)) (node (lf 11879702673) (lf 1144034161180262490) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 9371864822732938641460) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 138003474448404) (lf 7315497005) (lf 7315497005))) (node (node (lf 1270064576834265098) (lf 12214919222) (lf 7674701301061115166742) (lf 1270064576834265098)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 7896125300132025040954) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 138003474546720) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1130525565012131902) (lf 1335443)) (node (lf 127005338427555) (lf 819754097288069172) (lf 8191147092427720228900) (lf 127005338427555)) (node (lf 1432213954964668462) (lf 8264925065921484406828) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825498701903) (lf 1144037459110920270) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 11476885643) (lf 3440955) (lf 7969840193544191967244) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 1144026464598868044) (lf 999920075904106552) (lf 8707655931444491223180)) (node (lf 1035937878814244998) (lf 8486322024702932336686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 1022413881831981068) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182836929063844724740) (lf 3539303) (lf 7969822183543728963604) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 1144040758115811430) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 9371927873127721943092) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 1130517865746268182) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832328845) (lf 14630469637) (lf 7969714100451206758426) (lf 14832328845)) (node (lf 66524279136309) (lf 123157785346106) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 8855401027962940342330) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 1130525563267301412) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 319495) (lf 3326229) (lf 124809335406672) (lf 319495)) (node (lf 11879653543) (lf 1144013270325116980) (lf 1044957170347261988) (lf 11879653543)) (node (lf 1564857) (lf 7896044227642150830124) (lf 1564857) (lf 1564857)) (node (lf 53332690018385) (lf 1144037459110920276) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 7305586271203111387150) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 123154228576340) (lf 1044943977952362558) (lf 97318524510351)) (node (lf 14564270277) (lf 95664223191086) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022405085873045518) (lf 892971) (lf 892971))) (node (node (lf 963853893275631750) (lf 3375481) (lf 127558113984532) (lf 963853893275631750)) (node (lf 11363464594523139899412) (lf 126455380754476) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085556881) (lf 8486421108292781178934) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177937) (lf 1130506870898262042) (lf 16175177937) (lf 16175177937))) (node (node (lf 990895282450497676) (lf 16107233392) (lf 6936723457217891975200) (lf 990895282450497676)) (node (lf 12416639129) (lf 688206) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 981896874993238092) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641238713) (lf 1022420481317765168) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598041) (lf 3326241) (lf 5903597691702104670220) (lf 598041)) (node (lf 11745468587) (lf 1116992772072472630) (lf 7674692308155511570480) (lf 11745468587)) (node (lf 13356277955) (lf 1008900880974118956) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 9371981935014948159574) (lf 15101321377) (lf 15101321377))) (node (node (lf 5436088337) (lf 3490133) (lf 8191147080333092323342) (lf 5436088337)) (node (lf 1450033) (lf 1035945571099918422) (lf 990906280519008326) (lf 1450033)) (node (lf 14698504331) (lf 1144009971320258606) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1022408384810631188) (lf 1859787) (lf 1859787))) (node (node (lf 10805780631) (lf 3408255) (lf 7674593214670058078230) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 136351119769646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 9150548930943806783542) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1022413883174158368) (lf 2007267) (lf 2007267))) (node (node (lf 3422871587) (lf 918828887084204039) (lf 7969822190140798730272) (lf 3422871587)) (node (lf 11584834534455804051498) (lf 17046683732) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 981896875664425036) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640414) (lf 1130512370469748792) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 124809335242812) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 837765197128482862) (lf 7969930276531855818784) (lf 810742502000967812)) (node (lf 12685107373) (lf 16107044964) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1008923970718318670) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812045835) (lf 3309873) (lf 1044923083875680268) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 112159246368844) (lf 8191210153817619808312) (lf 90673421238057828838834188)) (node (lf 112163609419908) (lf 1080958476085919788) (lf 112163609419908) (lf 112163609419908)) (node (lf 1603340847750594596) (lf 1144046255204073572) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 10403094675) (lf 3473761) (lf 7231844334202947633172) (lf 10403094675)) (node (lf 16174686381) (lf 1144037459580928096) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 963869282075836468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 138004279754772) (lf 1957999) (lf 1957999))) (node (node (lf 14698111115) (lf 13691314252) (lf 8191237156723686408214) (lf 14698111115)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 963872580610670650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 138004279853088) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 3326221) (lf 1022435875822960708) (lf 1089541)) (node (lf 8486285992611741450374) (lf 98964972617780) (lf 990893084097576996) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 69825364418639) (lf 1117024657037197390) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 42334217707533) (lf 3309885) (lf 7674737324360576057356) (lf 42334217707533)) (node (lf 1433647) (lf 119855827861582) (lf 7969849227131725791292) (lf 1433647)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1130506869958737932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268876947) (lf 3285391) (lf 7231970434992514236436) (lf 10268876947)) (node (lf 12282388627) (lf 1144050653720461432) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 9371954894725486215220) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718383) (lf 1022439171270885398) (lf 17114718383) (lf 17114718383))) (node (node (lf 14832378005) (lf 15033171973) (lf 7010609509406131847194) (lf 14832378005)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076770979996205891734) (lf 1008908577824047162) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 846767996055027750) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3277079) (lf 127558584238160) (lf 1368199)) (node (lf 12416524453) (lf 918834388602028086) (lf 1044936279760240678) (lf 12416524453)) (node (lf 12685090993) (lf 8265060173910305767468) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401457315920) (lf 1144050653250650196) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79174434898054) (lf 3342663) (lf 6789122473134578204686) (lf 79174434898054)) (node (lf 105015240155279) (lf 126452763508820) (lf 1044949475510583358) (lf 105015240155279)) (node (lf 15638143177) (lf 9150548926545760272430) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1022420479036063758) (lf 811083) (lf 811083))) (node (node (lf 1253401) (lf 3473785) (lf 6789122477532624715798) (lf 1253401)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 1008906378532208694) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132506789224625) (lf 1130517866014703642) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1297089471455625232) (lf 17046683653) (lf 8191102054232423186464) (lf 1297089471455625232)) (node (lf 12416622745) (lf 819278) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297449857048) (lf 981896874993287244) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16711884985) (lf 972874283179769904) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1253511) (lf 3260709) (lf 5903624713299868942348) (lf 1253511)) (node (lf 11745452195) (lf 1144014369970962486) (lf 990899681972748336) (lf 11745452195)) (node (lf 14161600707) (lf 1144008871808499756) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 8855446081551400173658) (lf 15101305041) (lf 15101305041))) (node (node (lf 11879456911) (lf 3473751) (lf 8191210130727875624974) (lf 11879456911)) (node (lf 62125695688721) (lf 1144031962022789206) (lf 1044953874094030918) (lf 62125695688721)) (node (lf 12249124497688531386436) (lf 9371765743541136310324) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 1022420479438716948) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 3539327) (lf 7674638250666331865110) (lf 12416393365)) (node (lf 31339772796967) (lf 112162266251316) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380672499858) (lf 8855419040162426601526) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023651) (lf 846764697520144416) (lf 2023651) (lf 2023651))) (node (node (lf 11476983971) (lf 981879285692973100) (lf 7010609512704666730528) (lf 11476983971)) (node (lf 11584834533905444192282) (lf 126458199326806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224275530) (lf 8486511192379956658252) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 14093884494345342271550) (lf 1130522266074546232) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 127555966099516) (lf 1597573)) (node (lf 56628003282983) (lf 981880385204600878) (lf 990910676015448096) (lf 56628003282983)) (node (lf 12685058221) (lf 136354877866086) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 119853479051342) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033385995) (lf 3522871) (lf 8191102043237306908684) (lf 5033385995)) (node (lf 97318390243469) (lf 1008918473160097799) (lf 1044942878038065208) (lf 97318390243469)) (node (lf 56630687948871) (lf 9372062976718496792620) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 1022395190134030348) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12013723795) (lf 3391845) (lf 8191075026037589147668) (lf 12013723795)) (node (lf 1466419) (lf 126452897726564) (lf 1466419) (lf 1466419)) (node (lf 52232238784583) (lf 1116991671688134708) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 1022413882503069718) (lf 7584210991) (lf 7584210991))) (node (node (lf 981886983751221386) (lf 1105998) (lf 990906277297782806) (lf 981886983751221386)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1080966172667134010) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 846766896543399972) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 565253) (lf 3260687) (lf 1022431477910601798) (lf 565253)) (node (lf 1384489) (lf 981883683739484212) (lf 7969840206738331500580) (lf 1384489)) (node (lf 140200551866551) (lf 8855247897879028072492) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 117654455763028) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 1044949472155140108) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 126452897726542) (lf 990906279847919676) (lf 34637904994319)) (node (lf 5436416069) (lf 9371864819434403758126) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621465768) (lf 1022431474018287628) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1237015) (lf 3457393) (lf 8191210134026410508308) (lf 1237015)) (node (lf 1482805) (lf 102266124582956) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 9372026952319524274228) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171696) (lf 1022405086678351898) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12684796045) (lf 1089636) (lf 127558114033690) (lf 12684796045)) (node (lf 94300641405253634983526424) (lf 117661435084876) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287348821) (lf 9371954898024021098554) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716306915384) (lf 1022425978204897318) (lf 206716306915384) (lf 206716306915384)))) (node (node (node (lf 204807) (lf 3195163) (lf 1022439175700070488) (lf 204807)) (node (lf 15637881001) (lf 100064618512438) (lf 8191210143922015158310) (lf 15637881001)) (node (lf 1548449) (lf 94563637772332) (lf 1548449) (lf 1548449)) (node (lf 123710025212121) (lf 9371927891819419615318) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1140973581) (lf 3178833) (lf 8191075022739054264334) (lf 1140973581)) (node (lf 105015105872015) (lf 131950455947348) (lf 999920076306759742) (lf 105015105872015)) (node (lf 6107537483) (lf 8855419035764380090414) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 1022435872199081998) (lf 1941731) (lf 1941731))) (node (node (lf 5972893719) (lf 3391869) (lf 7674566193072293806102) (lf 5972893719)) (node (lf 134702591025317) (lf 11677581358) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609772716176) (lf 1008906378532257846) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 138003474497562) (lf 974931) (lf 974931))) (node (node (lf 1297089471455625232) (lf 783720902088310828) (lf 7969786161343779700768) (lf 1297089471455625232)) (node (lf 16711622809) (lf 17046683726) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 1080976068271833164) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 1130525564072607792) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253509) (lf 3227943) (lf 8191020978444014092300) (lf 1253509)) (node (lf 12550758539) (lf 102260219002885) (lf 1044949474571059248) (lf 12550758539)) (node (lf 55530505150531) (lf 8486466138791496826924) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101272225) (lf 1144034160576069722) (lf 15101272225) (lf 15101272225))) (node (node (lf 14026940557) (lf 3227993) (lf 8191291195521168441358) (lf 14026940557)) (node (lf 11216124826914795126824) (lf 119855693725786) (lf 8191327260602071187536) (lf 11216124826914795126824)) (node (lf 12249124497688531337228) (lf 8264979113515059462196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 925805) (lf 1022424877485293588) (lf 925805) (lf 925805))) (node (node (lf 14564139161) (lf 117656804573189) (lf 7674674279463350894614) (lf 14564139161)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 9371954895824997842998) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1130507970812559392) (lf 2056403) (lf 2056403))) (node (node (lf 1351717) (lf 94566926286892) (lf 8191201133424225517600) (lf 1351717)) (node (lf 9224218816401005428890) (lf 123159932829786) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350227) (lf 1035940071327170636) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114800369) (lf 127558584041528) (lf 17114800369) (lf 17114800369)))))))
set_option maxRecDepth 524288 in
private def p37447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50d6a1a8072a87301cca1c8202a8cb1c14343836d06d607fc201869728c71f94a30c92112aa258aa2fc17101210b46168823691f723ec428c95910a125164b089450ed1209e4138072a8bb075ca23d44710a94d862eb813111fa211e4ad8846905f20bc9b08306a8b7101c62854599882101c62945d78982175aa2bd4451045515643481dea8a7042c0a14e5f8fba397c70dd4530c4a189c3148e1aa8a7514c71786311ccd514e31986351c2d397e3ef87dd1cbe39e4a28ce1d0c6e396272fc7df0fba3854712ce5f0c56389270ac62d0c5e3852a27c173029951360ea9385a70a20ba2a9c553012122764aa889c928f25544a3876891ff253447f544b90ca20e64ac8838a893075c47f9447929a21a247bc79f0b2a23dc34e544592b620baa21c17d020202424f1c409080e278aa20c103012150fe417895b10a550f63148e5aa87711f42c0543990e6208a413c827026224dc425538b80e64e2c4805435a86a2092a1bc8ff286b25344704875929a21d2a19c0f9012150c60bf8090a85f0c6c18c809087e7099c20483f2a85b0c2ca15c73105d150a69ee9318a84f15b423b84aca84b502c30a86f90aea15cc13a82710069508e19d833909cd4d262128918920f4d2448348f592aa23d2a10c105012122ce45f88b2925b2504496539d884a4e724b5c96b1156507e3f8941d8ec20fbaa0dc9130cb150669a7895ca82f1cfc17782e4a82b25844895413882606649f7541183324d0aa07c41327dd50363cc87210fdd502e37787830c29502624f869ca77324249dc540781ee035aa02c5ad0751500e2688090a7831f8498983ff262a0ce419d93c0a8030624432885d92b221729ffc86b27fb4e2c03953138fc21bdc13e827f26254fee43488a5929a22929d2c333274922a648788a8a7f315ac2cb53f78d4e1b0a49ac71b0fdd1b6e49a86daa77f1f843c3833906764efc30b53f58fc2186c0cc86130c221bdc3c38400903320644af53f38a621d029f8c70b2759207e40f895d0fc94fbe3f0827908660ff29f6c4e70df14fae48493ab27714fa63f0827908821cdc1fc877b0ff94f9638a93e4a7cf09cc20b93e581960ac29d5d3ab120d4f8e4b68906a77317ec2fc86d327714d163f0819d09de4d149f0c7e104fe06741ff53df8e4e1fd248cc79d0fe524264b5896f103e20644ae890927bd206e40d8918a71b01cc9c683c2a7bf17ec9eec6cd0fc54f6e08e8154a7b31c6c3ce87eea63b1c3498e53d78b7e165a9eac3ab05de11a22f3c70d0bc74f343f745b98bc602342f345b38b721de42d953d38e521e7421487f0a7a31f8c9d393cf8f321c843f846a38d121a8a9e6d3a70fd14f2e3478693046d24c640f89310db54f2636d895d12da24c2486c81b12194f1e38593c58c6a1f8c4ae881f120e25ac99b455b8ab617da9e1c96112114f0627793bf89da00d2273c4eb09ce00d22adc55b12114ef60588479024a00d29ddc92b12e14ee63af87eea76f1a443498034a76b1e6c31b87eea767259446cc94111b14ec639f93af92be258449d53ad92d64eae40f895d0fc54ea638d87f0a74f4e544b5488d87461e1c2dd481d903a2232495c955125523de496894111ed4e9637686e908620fe29d1c31705594e8620e82aca73f032c159539d864a0fba9cdc269064a0fda9ccc52d0e794e5e483939592da2572445c94111154e4e08a813ca7231ea41e887daa71f0f04039938d914e4e2e49b8826a7130cdc3c4812107451a9623784ae85ab015c35282d5046d0dc6022824d03e208521b3c3670ee60dc29c3c847270b256c433418f8ada18420c6c18f001a06329c1c0e703a9046608d81190f114e0619683f8a6ff05343da814ea6fb0cac1d1530f8f664c3a9bdc4c70ab14de63bd87870b614dde2cc85a10f11485e9bb92130976485a8f2d1e5049647d2911d223098648729bbc4bd098648429bac04302ee02429afc6a709964d7a354c68f0d521be29b9c1f1042522b620488aca6e3015c1378271046d4dbe9b586f90fbe067a9b6c24f049a0ab2907d2150972483a9b5c7e104e61be29afc05726bd4da612583b8a22b069c0d691148003003c000824904054d9e30586f8a6cb09bc38a936389d21be29b0c95b11214d7e11c803309614d763a9855ea6b701642658090a6b313543ea87530d8921ce4ad8872803b015c00e5357849a015c0f88238803b08e400e8090a6ab015c127823a919b256446653538a9202421eec3dd07be02429a8c4d501214d3e4b688aaa69b0c943ce83f726621fc29a5d32d0cad4d264b689108ab720644b745558aaa02242ad53478a5e137427d53458f0e185a988d3110c2d4d0e3f0827308220ff2994c6870e124ca29a0c32d06dd4cfe2df8656a67b21544a6883ca6771ed43c453398fbe13a430a53378e4e13843f7875f0bed4cd61ec836aa65b4c5c48853258e1a102c3f248ada65a207c4ae9325115a20644b793338fea1b243f2533192de4cbe4b088aca65b22ac4b583f10ec21fca995c32307dd4ca61008698a64f14bc32b532587e61b3c3f253238fc2104c1fc5321920e242440f881912ba25bc98fc7e30d921fba98ec72904ca1fc4499c6db12de2584499531b864a0fd298cc5650bed4c5e4b6896aa62b18543c383fea6271854988c5730aea00d2987c68f0e6a08cc359530d88ea12d235fc7af0ff91af635e808f0d7d) (ReplayFast.packedGroup 6 0x1b4c3f75509890e1c1c2b1858111da248c34a55078b7a1ee2a82c19908264f02a81c8ef12cd540623784aca97752d429794bb12cd0fc63f2941907e153fe3ca85c1263253b448554fd8e661eac26484d70d5553ee39987ab0d661aac12986c6a9f3094c11a54f7823a4dfaa7ac489117a01caa79c95b29e31ee4a77c8f1129d53b648787b8a9d725144b754e987560da2415c90d1055539e05480d4a9cb20644a854e3823a05c40a654e182fe17b2a6fc27307fd506ea65941aa9bb10541ff54db8b8a532c4a887bca9b3208c4418222a9af0ba417582770471535613c83f8a9a702a406d54d19046225c182539b8e0e4e6aa36d46d2629533e38687e4a99b09144a654cba7862064a1454c9902220eaa63c0a901ad5316187830d0121530e4778924a96b1c2c3f153ab8e164eaca5a54c181f20362a5fc5c50cad52f62cf85eaa977206c32b54b58ad6137c2fb54a78c32183aa46c25d0d81521627085f6a8df0c541898090a8db1604a33c8eb1215514e08e814ca84b17143dc54099046225c183539f8c7215b4307539b890e1a529a6c167271d4cde2e087b8a62b137c98c5311807251ba88ac7df284925b602994b491ef1a2447b49618fbe4c424adc79f281125663f0931492ab18d499b4953884a4d324a6c689294d252e026945292931a24a3349438e2652324a0c71329090b4602b82d0927f0ccca3649378e2a4e7a493c4232735247e0d191148d431a2435046958d0e1a52097c03b025d1a76344869c840b00f41024207807a081a101c03d0405122e01f848a891300fc244448d807e123205ec039017902fe01c80be817300e405c40bb807202ea060c039018105160268144828701340a14147809a051a0a0c04d028104ce01d8132819f012c06740d180960342069c04b01a508960278224844f013c1134223809e088a114c04f045104d601d8134826300ec09844a380a2128a250c0510941129e02884a6894b014425248e992c223a248dc961123d20a64b6882891e325b449348e392da23c200bc937002d231e49b88c6910324dc4404877926e21da419c9371065225649b8894907f24dc41f48d3926e238a468c93711a5204e4a68812918b2534462487f929a21fa42ac94d10a921264a68848917f2534468489f917e227a44dc8bf1135222645f888891f3246c47c48ef923623ba46dc91b11b51b6e4a086da9243250449f490f92aa254a44cc955113123ae4aa88ea9197255449048bd917a232a482c8bd1209239645e88e491af22f446b48bb921e22ea45bc90f116d225e48788969107243c4414879921e21e2408c95b1021230e4ad88c290bf256c42f480f92b2203a45cc959117121ee4ac887a8ed3252c3b4482b92921da2414c9430ed101ce4158072904720a40394821904601ca40ac82100e5005e40a8016902f205c00b48139026005a408c811002d52e6243870709fa02d415981ff0d3152de38c869f8d121a7a34bc6870d2d1a663438698a9470164a5154a180a65282a4ac6912929513e02a944ea80f014ca0353e78e2a4f9aa13c059284d50b6137942ca6ff01549bf42d5849e0b529c9c04327251a9602c86a4a7b701549ed53b58e4e4ed20c7c7df031d4e063f09380a6e709349b9535f84a64d7a9acc25f26b108d602b8234846f015c11b423980ae08e211ec057047912c602c84b0896b016425a44af80b212ba256c059095912ce02c84b2a61b016498647fd8fba1ff235fc7dd0d7d08ee02b823a8427011410946138fbe184a308c7df0c2110063f084008c2f1f7c30b460f8fbe183a30ac7df0c2907f634981fc88f71a4423d40db80a6036a359c68f0d65053e02a814e82a301540a8415580aa05520a9c05502a5036602980d881ab014c06a40d780a6035a066c041019904f6021813c829b01540a646b18d1e1ac2357c68f0d5d1ab634786ac8d571a3c3554211808a084210cc045043108560228214842f011410b4491808e124224ac0470929124e0238492892f011c24b43f98fc20fe21fdc7e107f50ff63f083fc87ff1f841ff54a580a65292966c045259951e63899478a8171f7ca0553cb80ae4f2a407c80f002d52d606a80ab296702b437c54b189621a4423b8788a95f1bc413f827d0f1252b62b78571006952ae37894aaa6c3059401f9360a9571bbc05993b6a95307440e580a30199529e390869ea94b03e4a5054a388ea12baa50c0ad01ad527e029805705cd527638482010525526e02c85b2a9331374297852aa92f09cc20b81a30561525626484cf08f547268e4911f068e47ca966c079004a085287bd0f725aa1484966549380aa015c1d454918d121c943d09490a91709a4a0ac4272915257ea0a895ea923088434f548f80820114201948d13c628cc20589eaa91b0c5c15a548b8e5225aaa44c163271d521e38287e4a90b0c5c13982ae910f2504443548389c24c629cac85d03114cae134932a92d71f949ca896a91bb250446e54818c661fba455c0430082006c00c81d1038e180c0cf481f903e22aa9b0c57f26c151fe10d82e4a8fb0cf43c4547780860114a3b547b80860114196841506dd51e60208045061609bc157547787b251d620d8366a8e708047d0547184823f22a2bd45700e551be0399457018151b61e88431074151ae9e289f292472504491546990d60772a33c7210d3920964a6882500e5)) (q (ReplayFast.packedGroup 6 0x4cb432c56d596be18bc5b353bf8f0e4efab69c6f704fa09fc4b05693890e5a4aa85c5650c6a542ab68c79d0fe15b3e274860ead9b00bc10a56cb8e0a53a2b64c83f10c5506e2e2941aad8f253c3de495b8d12256a989c16f029d18263c385ff0c124c4c20056c5a72e17f2b61c7e3272e5212483c907297d5b063f196bfa9ca1ee2b5ec69d0f7212642de85b0ad7718fc3fe54f38e3a1a24a7956b982e2054ab5bc8f112b95ad64b289210e794efe30b84ef277d5ace2b685b0a9031e6ca4056b18c124f02b57c82528a95ab61a18696ab431f84ad056ab88320da2b54c639031d5a9eb418696ad4b18e4a5356a381d20bf405c944511215a86b4187b8ad3f1fc436a83eead3b22644878947069a15ec3de569b8f765a66487893cad2f1ec4355569586660fe2b49c69509ee236e46d8924ad23096410c568f89a2125ab46c9150cad5a2e1958788ad13099c1f756878f661e22b42c1f1046953a64b989711246243c34b87bb03fe53a2b3ed67d12e5246e48d893aa58f4b1c4b8568392362542b40d3170fe159fe198813906d559f6490873eacf71de43ed5679880e1f92996d32d0fdd59de2b6952eaafb1f84abe489fa9220884497889f07091f3608f81210f8b1f343e28788aceb03840ea5673868e080ab38c121023e1e22421c8d7108559be13b822f2cdb1cd4172562382e6588ab35c6dd0dd61452ab6c6c12ada1b1a28dc51b0dc6144ab34c0150915599e19c827d07fd599609783b92cc722a44265637897211ac098963709115986073803902c204d4425883327fa001405d565f82e209441c783e0acbb21440a0565b807203ac40a56598dca1bdc28b565786ba04f2b2ac7d92ca7135c361565191ae216ab27c051009a4672b26c7330ff90c0641188970601592e2449649917a20dab23c1050abd5916285855eac8703fc2ae56418282004c111563fac6e04c2b1ec61d2a7158ee36e86eb0a2d58e6b1c85c50b8631b2b1ccc750b7e320ab1bc8bd109d57fe08695feac6b023c043855cabe71bfcaf95633865657bab18c7b30e6a08cc35643a78dc61bdc156439f874e1dec1cf55ed81e657b2b17c1230f1158b60858130ac5707d410a56298ce21792b13c06f00d601c41018879109a20d4b12c12f001a02e2b0cc06f00d6003c0099618ac4716940a75621872a1e22b0fc8791069587641880b8ac371f4c2f65619817256c40985617821a04c2b0ac8470261584e085961182622114428894aac1f081cb06c22710f621c2b05c879109958261be81e9044d581ea22883aab7b04bcade8142ac0b1d4c2ae560396ce2d7c3178b7090c3044c0c5814310aa2182b00c46f092557fe04b80b90316217441655fd814203cc06b541fa62e4d3ca0f55fb8f0a1ddc1d255f98eba1d94afbc7f126620fbaafac255042957ce9d887e2abe3095c10955ef8f520e82484c6291211500e0239402abdb028406655eb8c3e5452af4c56d0b694b1e48787baa57b18cca9451fba58e4af432991faabcf1b243f855e59052253aaf1d4610d29578680e864f201d577e0898140abbb038c07091dcabb7027406855d981de039486a55d7807600fc01e9124abab130c82b55d3a9ca1f9aae8c799279e4eec4a455cf8ef61e1c2da55cd8c3e1442ae5c1e90405572614f8212ab8f3c541a48fb0ab8b124c288543d9cd650f47304c7d8e0a1c3463e55c38f3a55e2ad7c3332b5d57060b78152ab7f04bcadec84710a556ee39487f6ab730c84ab355b790361962adac33308620feaad9c7071a2556c6419884aab5f10f413c8400ab5b137c27e55ab8f221fcaabdc333087a55eaad4c2330751569e08e814eab4b1d7c36985f6aaf709e4abd94d4ab471fd436487e2ab430ccc3c4559f866610c41fc559d84021a5aacdc321128d56662b287912a15565e203932aaa631044a9855958f26251aac9c335046d564636783f4ab1f0cac1e58368ab1b09bc158558b84de0ba2ac4c0e70181561e0f88936ab0b083411b55838e0a1c3464b55818aca17e2abfc73708821ff2689c4870d313436686852f1a25559620a9564aafb0cb4a579380aaf706c420055798fc64e9c3f95577a95e0ffaabac7b10f1155ce36b85f6aae3028401a55438e6e550aab7c70d0fc555b63d286b299e31ca4678556b8866558274dc79d0f2e3a6a9dcc5c10b2d4c8699093b8aad305b40a655678d121e844a35565865a0fea484c9090fe5558e13f83fcaac309e4a8c555f921e1ef2aaec0cb0e2a09bc18482b0aab71b2c3f1555990522572aabc0ef27ff4ffc0ea5555880e2e1aaa9c08f011617b2aa8c79729b54f5e2b193d6a66b1e2c99a554f8dee0ac2aa6c17302a5552e36887eeaa930cb41b554df882e537aaa3c4530ff955160b7814caa8710ec3fe5541908e2082a9fc0850bd954f6a5a9397262954ee0cc93c0aa7313a4a8a5537833254baa9ac26706460fd2a99c5630b0154c613983f8aa5f13a430e8614aa5b0cb43c4552b8b7e1f9c4af8658868323ac48789470b060d043de55298f22544aa93c8190fc5549638287e2aa4702ac06d552184e65462a8fc20d055954762b2950aa94f13a4a53551b8f3616fca878658aa33103c9c0551788665352a8ac7150196145aa89d3210bee1b3436987e3274e1fbaa85d4cb264217dc4b7950aaa231bec3f1550f9226244440c9317263d543698b85f72a17) (q (ReplayFast.packedGroup 6 0x1f4c363580d81fe60329a8c25d26a1613e05880af0df1613627897e0b097041412e875706396126081855eb08f1424bf05845865e00d2c21c46f2e0d610607c8556b07f1c4437c544182de5102a96c7e12a594daea6f936b307b06540c893b6b07703dc4b6583989ba13dac1bd3af0e815aae19596aab06b131c257583397fa2f7c3188c0885d720e442880d1001a0502171c2eb0dda0b8ac18c7370e663312c17c6890e3224c2c16cbd50c7a2f42c0bc7a9302d60ae30986150ada1922c14c737087609e423382e8b04f0ccc21895308a275804289582586665352c11c0f5298d60862b6863f0c1d607e188942ab03b0f149be581b8ee60e8ac0cc79f0b8253cac0bc3d10745605637f9678a5ff09a44a952f5a2024bfc29092f4b02712fc235851f2f8958b60ac962caf234dfcbc88788b02305c41c6814cb01f5114bec580d8a120332b17c1252c5d602e04a80df0175602614d86f8afaf147cbeb5807807e12fc9fe5805ae4202eac01c4c901215ea604e97a8b00300e407797bb82b65eeabffc4f12fb15ff602896aeaff703e406b47c38f961f0cb3857f9812e5f6abfbc34707855fd642688a907855fce33a82b582fa17b2155c2ab0dca0ad2241c09500d6511442380bb090604c2bf8d65109455a1e3d986c2ac2b00bc11a8237066e5a1a2e9c5d32c2a23f2bf7c6a704715fb635397eb899612babf4c4cb09615f9e0bf87d909ae17a2256c4cb09595bdeb7b81d4afcb5f2c09757e381ea035abf0c46f098a1242befc5090aad5f7626785e4afb703ac27a80baafb3025c05d57d789761282a2ec15b28ba050abeac25f01215f4e4548858afa3025406f80d0af9f59c40a757cd83aa4fec1e057cb908e219c0ea57c987260e6c3c457c790ce077abe2c59309415f0e08a814ea6b709649ad57c193ba276404848a381d2228a1afc019004202421a8c35f06a21e22b12d4452c49228e0b1824b051e0d141e0966511460034b8457bf82c60d149b497bdacc604d2bddc04d27fd5ee62388490af6f143c24857b580a211aca7a535d89aa19dc9ae57b384be1b0a1a9c13d06a60d843c457b18a12125a053c1612c2d029605280a70df15ebe2d197a4af5b148c06857ab89a2124ab6ec24d2db95ea629080d0904f00ec41357a7812a13d405e57a582e6569abd1c04101f60242431c863106602ea16cc47309290b3e16782d90df15e862c881428a0703fc28180a7019902fe05f961f2b955e7e0868347025d5d7e122975eaf3b132c35394a2af3705cc2d1814eaf33013cbcbc8232f2b22a41dc579382b6044ca2e8140af2316a4090814eaf1f0474a27561382b2584a001c8d127fa000c250578d8aba155cbc5c7110a315e260eb9387026154062629500a6a304149a85787807e13049fe5785813a033abc1c5911e755e069b682d1074608e2bbfcebf0caa3b0a1dec16707795df6814865520495dee831865120d55de605493b6aeef121c81e57759eb219547aa57698de25da2bb9c3cb1e8d5dc602a80572bf55dbe7f886551fe95db67768f9d1fca0d24779576b81c23b72ba3c4b72e8e5d72bb4c2b32e9a0ac2bb3cee902ca3e22bb2c4f501d60302bb1c34502c604babb0c15902160502bafc37907715d7681e84bf20ad51c6a388fb0aeb70d24ae557598eaa1af2babc16902c23c22baac6f12ea61e0c3c2868f0d261dbc02b936d04720dc49db836b071e049ab9ac0f32e695d4e022804105655d46073974f812e02e2ba6c6932be95d2e0bc85ecae9303c40718edc9ddb5d2477b83431dd95d261a283471f413bbe7dc83451ddd5d1e33b9644ae8b403432a9012a87307a4a1c574389ea4c42b9ed73d10415d0607380ef1d7d5cfe4128821106258964239624ae7b211c09a573b8a1e1252705c7770f0616c47748f851f063e24b878e0b1f215ce61ae8f46ae6f415c32a90629da3013c0258ed0ae6b028406a57339fc2090c7e45731809e3f22b85c4c92e155cbeb978f891f22193c7c2572fae5e412c3289052ae5f1954329905eae5b3c2432a8f04ae5705fc26485ecae5304349b05727ae12219a705c51f0b1a382a47dc14311f61742b92c839019d5c8e073809701725c869c281d6adef59744324f478d265bda7a0cff11fda13d47584ee59e8e3d041a38ee4ae3f056c0a1571d80a20134795571b81da5022b8cc7770f061a3c34884af0b6d5c5e7c69715a09e195482d57138d265c4612c8214ae1f3e042bf8f888bf318942b585f8ae1b1a44249570b8d1e1a442cf84b0ae13511405c57078a0e133424856f180865bc2b82cfb11e2a0d1c7ff5703899a124ab80c4cd01fe14242af56ff8d1e01ec03c86c0ac8b03fcb2256fd86e20b92b7dc0ff0aad5be631b8bd4adef095c10a56f592e24f3aa28c7eb1c365142b79cf731ece0d1c7745045a08a417c2c88f36ade3045c05193b6addf1a3cb76c08d01161b02ac8c96512ba24849a795910e795bae26a87572dd304142ae56e7832e064c01a56e58e361e443f853f789964fda9c5d38b0ba15b8e4688900867b07e419e53f784a64fda2d7c5ab0b5e1e22b70c1dd10ce211c09756df84a208e2b10d37f2c4205329c9c16d27255b760f88210adb70ccc3d983a286730ce413e83f8a9f31acca7c86aaa4e71c54159419d833a558a858d0b124860a3493956d98eb211a2b6bc1990c3a4f02996c5c50f22) (ReplayFast.packedGroup 6 0x5e1c43558e38a2e638c28c595d8dde1e22cadd8450f11656609d97c2b2af158cc7c59558db21d941f755e98a5a1a0a689c1ff1a25176e2ed87a72bd162ce19a98b3045a07cc37598c0b2a718c4a415417845e505aca8c04100860722b3dc7712cf5537619694dcb29f060cc7747a58f4a1aaaca6c1630b05652e3b9877b0fb5652634181cb0b7a6452ca3c72b0db565169f186ff31de13841f5982eb28714c496959418a3e1a72c9fc7b90af2620ac9ec05700b21aca440c2231102215ac9dc7190e7d64e60478236b26f64cc4b187e6b1df1594c7759338f2e64cac9ac70b09be13eac99c3212d3964c60f88236b25f1c643c9869e83fb09dc0fe592d92466412b59c7ad2d6564ae199843f2a6164a630d81992d51512ea2581d6b24f025cc02c0e7300956feadf8140b24b043409756e1821a0584b705923a70e075ac90c03b007e1612c8fc66b0a92629c24958f98d1263e2c8ec335316551f6018803328f9646e13d8277006964662989838b22f13bc2769845006a08341b4558f8f16563ac8ac1290b05644e3848694b223032cb2c93e491b7236cad6590f8c7262aac86d37306cd642e2b68788b2131c8c4985907866e00d2358c7b30d6164162439882b20708cc1d0514389ea450a99bc795266d6406077945cb1ff022c36348bb91762162c7ec5310e79246e38e86fd090e14c4c41891b0e7963ee2c280b50252073a294c4990a5163e63cf8946b1ef086c1d583a0ac77187c06581e12c7563d62e08582b1e7045c09e58f1abfa4e4c0e441e1883e078409d98dab1df13842fe563b8e2a1bb4b1d92732ea6083c9a958ed8dc61bdc15958eb84ee08bc0fe587f8a361314289562fb0fe58bc37c827b033d63a602280410555639eb2686bcb1cb1cdc22186bea7731e549dc58e38a92124ac70c031033d4d8e3889362ab371e5cacd58df81fa0332387c70f0db5637610682b2b1b7187c06581d0a7e71c749f958d9ada64efc1ff58d78c22184c3c386f707fd49862b284df0bf9465637e98831057246c39f437f8aca1a1c243837e88e31b743758510870711c424a437f89be465493085fd07060dfc41558d5899e124ac69c71f0e7d52a60e880fd2951609621e9824b1a3186cb5458cf8f2a17043de58cd82f204f2c65c059095600d249cc251046d23c64788938b193531c17158c782e6053ab36c2332cd956a63d995a8a53b4aac898857f253963162b285fcb18711e42bb58c185ca501c1765379a6f2513c2dd5695ad2a1bb435f58bf8a36145c02384e6b17b15944a258bbada64efc200455ba90215ac319855aaa3f09c4a8f58b9884a2e4ac5bc92312421a5c145873eb16b08cc3d983a107561eeaa0bc735282d62ce13b822d03f962c636a87f0b15f1c1434b58ad8c3662aec5396e70c22184c2ba98a989de00d2c53c57309da183ac52c4e901961c5428c58a3865a537a9a9c54f26a5628627684ef2dce00d409c81cab13f627c3c3860eb1370d9c1d382ab034e1852b3ed67d2dca0bd417b89733136222c027804b0595627e309860f0ee215cc1b4820d2dcd626eb7289731246620c4b8890f2cfa1e44c4d87b902d65e1c4539368b13b1c4c13982acb1374b1cb72567d8e361bf4b3e96e4b1331cd41199416b12f09bc38986f8b12b4c3c2569630aa77186ca9d56a58ada5a92afac71524e657d4158569bad361cfab41c709311e5a0cace5893881609941799325293a222644489688aa74f343f845518aa2154ac48d6792832565ab44c323080a5a22c47c3af0f2e1eeaabbc7e12aed61fe379987eb0fb1bfcc3e588d89a65ec2241c1610905174e0b285d2af6b12e4bda40bf848202fa1a9c17706a5000e0288002aeab1b7cbaa578982c25e22b32c1632cc953ce3cf94f2a95f1f84a5754b180b252c2a2ec11328b958569e59614aceb1e442f1565582ce59d244fc25f2ca91e863d0889ead6317fcb5855f98da257e2a36c56528d95b4638d96d0b0d71eb4c35585782c6615ac28c4d730a1510602a9440ad570f14b55579f82c65e7abd4c0e52f515eb607297acaf43057cbd057a781ca5e9abadc2412eb5622e0b08130ace70924b3958898f261eeac43c4cf0bd1619e0b99866b0c70964c31588582da5f0abf7c2532fdd5ede26797b6ab970904ae558838dfa1a52bb4c6df2ed1595e0bb9656ac670f2cb19495b8e46256aae4c2552b91577607295dcabb303c4aec54cd8f325332ac1c6ff2b05557620e955c929b1e644a6494b82b2252a4a4c79912910b4612782d0927f1ea449f572581c60c14b92888ead0b0934b425601898a5802c40c4cf2e1959363d5964ca947131ca5146a5898a1a929b9c04526e524ce3448933279d61feb1780b1033d61f69d696d0b08b0cc4c22587b89ce508c0c883feb0f3060c88a587784360e82ac6c30b2b1961d645989690fcd61ce274861d0c2561c636486cf2bed61be3d986b2b0db135c2f6586b8e6659342d686b2a80b4c3c1199404a863096ca18586984aa0842c33c5a702a1619626180f11029618e26886c2adc7163432798632dc61742c31c58d0a3e1282c30c7b10d61617e0f48204ac9301c403480c12c92122aa59c27b05c252cac2ec0f9298d616e389875ab0b300fc462882500161222b13c0f729cd4e169c29382ac335864b135857868e04d2c2ad4fb0d79225644a886ab0a71e9c2dd58518ea6)))) (q (q (ReplayFast.packedGroup 6 0x593440186eb0e2e6084ce199c91b73069460786ff0fc6303c37f896512c624844878c0d11c762249ea873e87530c343d7832b1b72106c1e2981d10060e8409f9959321a0d9c107820d075259343118bf30ac64ee4471894f266d38ae30e98a4875336e41d482369c531024a674db986561ebc31f99d52d76593420d83c50dba1bb437583a13042670c0d5990d06ce4db4ac2430d88720c32646c40726550c36646830d0c865932688c3232ab259e2646c803061a3234b2648f384de0c24b36430d90060c3420e8bff11e6303c37f87e312ba2d9c5d7826917aa666c6064c8d8c4616245ff8c0f0dfe1f8c4ae93e3305923ce137873706126774ac5890d2bfa259ca8882b091574e5cac043a986561ebcc728623334e5574ceb430d9006323421c830d1c560ea4b2686231c521bfc45585650fc6258c4ae93e33312520c2fb85c10f2a344436b834091571bfc3db85b91b66321c66d8e591a5659e420482f30ac617043ca832312c6251c808845d1fad0ea621c88030f5e0ea473a86ff3322086c47988ab064634ac68886311a4922ae45585650fc6258c4ae896927c636e2479c3a90dfe23ca73ac3a92f861bfc3f1896512ba24b49f1992f1b7336e47314e2b88720c3432198e49c5339dc7158e6509c253fa479c8f30756671c4a88819299659e46954db9b2a638a21d4cdbb1a6a0c8c1d448f387420e7c18f813f07521bfc455856529961f8c479896312d24ee473148ab9b66321c72c8e750812533c26cd95712c50ea673b8565192236ec7448409299e25a44b1430d861a0ea440187af09b2303c37f8bff0aca1f8cb17896312ba0eac1d08b67063e25a46478db9081222aab17c6ff0fc6258c4879889181952b60e581d10146067a455d34f04d20fbc5ff8bd5328a30321d4c21b10060ea426cd64d181e1bfc3f1895d27c6662a1d4cc0f0dfe1f8c4b2892d33b50c3664687af0fba1cdcc7299df061a1194231845911560b9417186e50de209ec13b80532bfa52b426c83a90ee60cdcb178353038d13669c9814b033e071a186cc8d33be1edc40198e50e6e1ebc3ee83a1073e1dcc3c28055272661ac0a485ad0b460c34201845f08ba0b9417186e50dee09ecafe962f01ae072407c86210a2a11f43f3896512ba248c9f199dd1cee620c739430dafc6119c186830f1156024426c86e531820bb405495fd038d1366b1781cb038e1884285850f0d7a1362bf1c2e505c611a413d97e2b3bf200c119821b2f86677448689670fc61c3437f8c90af87321ccef8d2b2d6e4c92646cc8d078a0cac20d87af08720e84c86813b2f866072a02d5830fc54f263b7937306d13236a02832b078a1ebc21c83a10436200ccf08baf2b0610246438c9118c6323461787e30e3e1384343826927916786ac187e512ca257449693e333165934cedcc0f325e3032cc5c62333b62ffaa02c8032b061ebc21c954306560f141d082330436200ccf086230b120cac3d7998b0812321c6489405299624a4c9759e18fca25944ae892d27c66774cefce77325e39d2ceed8e50c46676ea418bd4b39b673468359d98332537acebcde71bf23744c0c8df6b3ab18fcc725907866a641ace9d5fd05cd23a66f38df51bf2170447459d1abfa0ac2ce7c6f709da13bcba98034b39b34d42988d1087e750641f959cb96322c5c01a59c98c1e06c430b59a7a96a25944b1892d11ea243ccd383ab338f633cc448e62b34f0e8c1d0813f043665bc70b99a71cc567163119578b38715b431f8616b3831bdc30a59bf808a010c1b759bd8e6e5aee3d696bab377232c9cd59b98e52154acdbc967296955de3d89576b36b060c93059b38c6a520acd8c947278655cacd7c6332a3966b639487f0b357093411b56f9adf22fca661c729198566a638d86ff0aa55a06b40895cb34f1e4c391869ea6cb1f7c3989364abf322bcafc47698db21da44a388b32bf325c4b4f46d98db257e2cd2d8b51819330e3938cc2a65761d49955599982656645ff59a398262ffc31a8bd49b3736cc6df99a30c6a366acd1cdb32b3236fa05ec09501be02f2c4bc731312d668626785ecb33f16d42d9856f095d667606581ccb3371a242709908b3332c5c57d8ab9332f1e44a855995b09e067acc9c1992ac966466d58d9b303236e2cc7c7dd0e6e4d92cc6d69d12c5662ecc38baeb257321cc958db2b313188c72c982da90660b2cc2c41f3309646e274861d2a5e502c2b9857532361be2cc3c32d082a5352c7dc95d27c6258c475896511b215949308487030663ecad65985861609bc9f25983883e0cb4139936b126e0834c3d5981816a0aaacbfc7e32a4a1c2c6fa53dd8aca4f0c40c93dd0bf965f610d992eab7f042c0ac95bea80b323ca028c7ab2f7632ca7c5979925a64ba483c5370c4e241ccbb58ffb0da135cc7f54d5888253521e4c32b02760f241b555e58e661aaaa61c7952bca4cda474c6fd11d21efc1d5836929860daa474c95712a2248c47486970b0607fc094836ea98704a40ff858329861a5acbbc627290565d615581c106cd65ce03a8034b2e315d4a9758f58ac663d2cb7c563277165b6137958b318257f40f882aeb2d71534388861932d313a428b596792c623ac2c0596582ee04f2cb1c19904f25372af5c4e92bd56586344872309c21b6aacac14b0ae2049a4b4c6892b29226e3f3889b12d152be3da94aeb2bf) (ReplayFast.packedGroup 6 0x1cb406598a52a72250cb0087532d0a1aba459c7df1926315c631952f26c61c9c0c1826312a522c63cb88b31b3622c474589f91cc522c645988b10c3a25dc38594b527a2258ccab8e6691631e5ccf588b31b3627f43db85b925b222c42e0870b27a2399a4fecc9318f627e62b199da91673034cf588b292ef37f49e887051be922ce459870b27a2304a458c8b11bfa379c9e7856312ed22c618b841d2aba4f94458827504e215842ba857312d25bd4ce54977b1f225c2459c56d13f2107418b97e3178622c6ac2952f27ca188c0c1826307ee22c4459892d12ee4d24745949119d127e63ef8c9313fa27e46478c570e424f3ca97896f0306065c0c9932f12a6249c9db8263185e1cc49b144d99af21a7440199eb16961364b26863f1b66187460786ff0fc625944b189231fae379cc828e609b671edcb26863f0b724b646d985c10aaa39946f399431c2d1366cf58b4b0f2e36e46cd8e850c3a13646fb8e63296a158caac44d989b21bfc3f194c312ca258c6f38923121e6414cc844d99bf2399426c94b49d0b1edc35e92e09b7310742b696bb0c7e642437587171b72185a6d9d8a527aa54e26bcc2ff17311a7617f83250ec21a746bf8d790fc6257498b87f10e4e355a6bcc7051af11a7617f83250ec2200c6be86ff0fc625944b1892d121e1a746bd964d0c7e3f5c6b4469d85fe1c6499b869d0f7235a424c85bd0c7e5aca6cdc7b70b721a2481385c11cc50fb63db83ed1d0a20346cd8e891b6567a60e6818312a53a263cb8e88b3cf4d24cd889710da2251a744c5651d121a1c36586d10fc6257498b87f11d0d3a26ced894712c654947434db39b361e5c6d98e7933d6321c389841d1d121f8c4b2895d1246236498b87f10da61ca466d955d04de37b4a5c8e729d131c147394d9b864a366a742c3ed1006679ccf487970aca3a1437f87e312c625744a3896927c61a1ccf18e829d0b1594742896312ba25a49f199e31d113a16a928e84b3db170481359e9b3ce1e5c73b86ff0fc625944b18923121e67a44a3993f1ce567ae13384091c5250641f759e98d0e39cacf3c325175d0fb617f8d731a860fb4cf2cd7f0f22542c6ab43ed8aca0bfc4018d7d0dfe1f8c4b1895d27c6678c6bd83ed12d1678e2b2964d0c4652145ea43ed85fe355c3b293e309c21c74c7783ed12611c3e26e870eb3c3158c2e09027128d4cc699883f6b3bf1b541fb59dd844264bacedc945128e25bc4b195e6b3af243ccab8375319d674639387eeb38f1e4449a54818e365202cd8c7ef12e266c44b754c38ac6530acd3d37307496696191834eb3370c8c3c895f7884e1ca413495f691a7234c4534d138e0e344acc8d3371cc1662e4a3890b0bed519e2c194670bed6626343879112e625c4491890f32b364fc4a35195890e0bcc8ca5953a6e60e7aca3d34f123964ae19583c507416426b5d86eb304162a639584dd12615f8e20e966cad3f1384ca3567d86220b8aaccc333087f104ca8b430da88e051a17fc2ff08620bfc186843f0842304c3c884372b31005e0ef801710d51a6637682b0887f0cfc17f8421087e0c341b98c130f2210dc20d8b67175e1ca413487f112e625bc4918819296a38a45e18b4b0c3a032cc528c0b08fa1c14b3e8699181e07fc4a155858c3a5b3a17fc43f26560bfaa88c713055d46d611683a085ff56143c882ff2a2246d45f985630b825f8c278969f0d0e302ac35c787320e13b430b582d8e4e385abf1cbaf1786109c5b3955d169638a4be1cfd712c554ce4b188eb0b0546d6186843f2b0a1edc17f85b92a222fcc2e083c508362ebc2138b67236a18745e194b512c623aca998487181546d6962905b236a2032a88c7b705fe16e4ac28791087e54445f985630b82409c96c861d2d3d579eaf387e2ad3f2f0c5c094b50682258aacccbaf16ce2e04c488407064661c2a88c30d05fe1edc2dc95850f2210fc20d83c517e6170481492b7101a46d45b387290fe23f5c4b851b58fbe0c4423481e3175e10245a59897294250b21dbc5cb076e1ef24dbd8a73152183a17fc43f265610fc3da9585175e54445c084070fce25944b1895d125a1edc3c8840706464c5c9a7969f084e2d9c48789bd13721ed42b68bd50e4e1fbc31197c30c3a2f0c38584dd102e0bfc1d58e752d3a0e2434499a485ff2f543c88323262e4d3cb4f842716ce243c4dc87b506e65f8c17f8335066e3034c65930e902f065c277861685ff2d9c19189bb136e1a244b495992d3a159c2b4826b04da099c1f583b5101e205c5a5888f11061074184822308d264bc0d282ff23695f8e3c898b50742303410d894caf8715b40c7860f3156065cc59572b845a6302a88c79106560f141d08c0b043654944b2896312ba24b44879317129a3034c5a9510ad2b1c4c158566d862e1c4ca16826f33a156663449908ab171c8435154158812099c3869414ab0b0c34609443f861a668c21f551196ce53fe21399ac887f5664186c30d265610faa41d825067208da995c1991c3b104cada443f861a10fc19983e31006104cada95172d2a060c3118c0f0dfe1f8c4b2895d12424f8cac08b671c3a64ac39582f30e7d39d62da972b0b750ea6191826907e90c3621c830d075239d4401932b1b7636ac37f8fd712c61f8a9eac4cd2a0253ea995cc0f0dfe2fcc7eb89632cf22e027ebc90f266d39d62b6863f2d76)) (q (ReplayFast.packedGroup 6 0x23a40e6802100ea628c0664c879b72338473c8cdb190e35cc38693ac99c30664511c4e90c3a60aa510c1db06fe104c21984350f2e10846f68ce11bfa06643cb81db084237dc1ff8d691446288438299c5277d23a60cc995103964f0401188e899c3338473c4dfd9bfa385ea928df9b376258a6fbc1990f2e076c2108df71ad335a46b94df79446288438299c52da537b61bf841317fe26e44de96d698af207c1f7437f86fe15945d783250f2e315a1bfc37f17fd3396ced86cb0da25a043f14ce18c4265fc4ae93171ae61fc466d8cbd19c21b24c7d4cc39d1e33946618df886ff0dfc5d783251bda303a6fad975313537b63cb8c0b1a271bfc3f18d7d12ca258c491890f327d27e60aa93db32e10dfe4fc841d06fd330ea5a93a71ae527f6138971093f3200c1bf83170e2627e40ed82ff088a09bc15681ff175e0c9466189fd1a6e258c1d784071a0f22641a54cc397021b6620386d886ff076c2108baf06fe2d2a651c61d333927e63cb81db08420bfc5d7832533d62d2c6518bc3296a257498b89f917e6158c62bcd7d181527e62108c5713f21fc262bcc5710060c5c3898dbf088a37f44fe826f12ca0ab474389231a25315e30e8c5699476614401844498af13a4cc2982108890dfe19299ea85b3632c35941db85fe2e640ed84131986076c16c95310ef6200c9a1837f2c9a1ff436e871718ae525c651846898af0bbcaf98c0e86ff076c16c952106fe4d0c0c186231a0e315ccbf4d0783b654841398339019657d2651c3ab2c5e303a474c07702790dfe0ed941105b337b41bf8df705b2076c661879711d20ff41fd86ed063e1dec70b87fd0c4615944bb940491d3060c6618d070c465934a02896512c62574496890f27c623a42b298c50dae566c65194911a6537b61bf8df705b2076c66193e927de188c0c18d07a80a315e4b1895d121e4f8cac088e9b11e34aa1bfccc303b606641fd83fd0dda1e1ca9b96bb05b265fc4b1890f311e341a16cc1db332655940c18df51bee064419c82ff1c4e06ac0d3813b029a315c0ed81831bea0cb4ab58ded0aca4f745b3892905b235e447442d983b60cb4cdf938104fe1bc4376956b0672330c17f87ad32f654b4abe823d05b20dfc5894ded9cee37b466d4c5783b60ce40c18df51c4e04a49c086f70de21b9466196590a32133423e849308e654b43d68c57280a540c2c24e27aa924d041ea82129c2f39dc72c8cda9bef200c661437f86fe52446fb4df583b64e04376956b19861dac40187fd0c4637d47134ded8e3e321c73991951bd937d670b8df51cb31c7c6438e2f85e657ca713cdf519b5385e73b8df5915650126f3c085063917f69e185650bfa1b5cc5e4db9862e4f9a661ccc3182535f634395592a4935e6a5a939724c1330e66185ef333235f43cb81db05fe104c19c85650bde54743198db9063e1dec19d8db307fa1bb413f8d790d0e1a24a1e997b1d0535e6ced89470852258c6bc4db988260fec6d9c1831b3535f66d98db92aba35f26dcd97f12ca302c5e18923273536ce66181db081e0cb41fd81832ad61e5c6cdd3dd16ce25bc6b9419b8676066c1fd4d7d98162d2cb418b8099872ffc0ed841303320fec3c387971986304a6bdc5ed0b6d35e6a928ce09a0f34946988d070b8254226b9c4293359330e20981992a6e0ff49f786f71986185c31187ef1ad325bc40c997e9aaf0664ce083fc9a9715b4aba46d9875e109419287912bf21b64c994ce3884a0c9430786150c46060c99887f2991f6624b724c578aca158c72c49f98e4e2f52459c7971256243cc9783790f75165e2b199c712e223d4487859687db05ccc3641db85fe0fb45d788b303b627e46b988031afa1bfc3f1895d27c6678c6bd99451aad27e61f68baf13f2076c4598c5698c7106c1b54c57864a2ffc60785650dfe1f8c4b1895d2ace4f8ccf18c0c93f3200c0ed497792c625744a393e32ae5165e3cb85c1319e0dec2cb41db91660bfc4bb99e51ae507660ec806703b522ce17f8b9913f222cc4018bf30ac6315c4b188f5121e675cc678c0d06f6593431193b898af303c617c6ff0fc527e645982ff13f235a46bf8427195a30bc4ae9317276a355a617ce29296a311caae8d4a93f322cc2128e67084a108c67489f913fb38a4a5a8c932aba37f24fcc563084a0c943cb896318c6251a459c2ff13f266f4b5d88030e2e1ccc4598d7d195a35ec37f87e32be6259415d99789167108c6728ce30dfe1f8c4b28963125a243c45949f985fe2e644bbc425182522cec448379325d22c613b94168d3b18fcb2643ed87da2eba26cc71b30f90fb63db83ed09b220346bc87970d3a67ac45888b30b7227e44bb94b512c6257498b99e11cce60b43f849778f6e16e417f8c2f12ee18746f385630b82409cced49778f6e16e417f92d912ee17046f349f98f6e16e463d99ed13f922ce3db84d9101a1a746bc88b10e5a1a3ccf5879705fe22cc20e871313f252d44b2895d1246236498b8c570fe21b4c3938cc304de52e47134c579af21e5c26c87b7101a1a74cf588b10d1e1cb445982ff13f21c2ca5a895d2fc6315c631c6871d0d315e7178ce904d262a24fccc2f13f21874cbf895d262e1fc43938dd093f310744fc4c2f9bfa187461748b3992622cca5a895d262e1fc43938c62916715b44594c2f9bfa25deaae897693f359b45e18977883a) (q (ReplayFast.packedGroup 6 0x15626b9c185064a67ac1d88797064a344c6b98ded12ba4d3c4934ded883633bc6f68c989c9b0ec46124e478e3a14dc39e4ce58e321cf20c3c4231949061667288030f2e061c0ed81851c8b1bfc4bb87e29c1f243ca12418599ca06146024977a9ca509244ed5252d6e52421d9c79733ba0e16a779424830f20146724185900615943d68797064a20140ed85c51c1e389c36586d70d161a343f1896312ba25dc475889d121e4f8c31186273242160c3de98c52a860ecc0c3818516be04bc2118845070a203a713cd7d128e258c3f186ff182d384640282fe9c1f1e5c1d784072ba61ef26efce03193255746774ce5876233946044dd3917a213c0974d738fc652d437f8e0899cb0c943cb83b1183615946be4ce3821656f266ec26907dd31c638093f298c316cc263999e98bf391c3148e4c98ab14dc3a0470f8e361cf22cbc7270e1d0ec61d88e650b2e10943cb8c7118c2187466e95790fc618bc4b18c5518ca66ec62f4c7198e20ec47328cdd076239942cb84250f2e55e43178b4299bb1c2c3828c5898e31e5c63084e9084a0c9466e4c61876239942cb8c610e0a322497f8c7098c31e5c21285971cca0ec466d93ad084a1fc43938c6099bb33942b08ce30c1e1b3cce24ccfaa1e195a651c951129e206498b95e6954b14b432b4aa3912a07521d8c597084a1e5c1d88705154652d4abc89630c5e66ec5e74aa38f2e10942cb83b10e0a336c55195252af2257431793171776109430e955d19452a8e1d887050b2e10943cb8325154a2a8c66786230fc633944ae8561262e4d3c30887f10306677a667c797084a0ec4660c7052af12a8e3828cdb15452a963828425154a54e4c5284cd09266714c534aa5aaba10943828aa5275a35ca552ccdb2af218bc6604aa3aaf218bc6e743b18b2e10943cb83b10e1655e4299c62f17ad0ec66ef8597084a1e5c6678cdd1bb62a9455185c51c1e1b243f8897112ea243c40d8dd30f7a18bc74183b30762195c077853327fd383eabc862f1ba533763cb861d2aba391466e85c51ae637dea768970999f377c2cb8e670f2e333c2e28bc5064a10946728561019637dcabc950f0cb21b3c36481d333d137de311862f2b0a387a6efc59725fe2f9a66dc6292af1333e6678ddb1c8a09a42749539314a338c2668573092523ee0af88fa870b013c02683848b2f109426c8596999f376caae8cce999b07c4b884ca38fe235cc3938cc092a7202c17f45979cca165c4a98be50bde10943cb832519463334343880b18e6377c382955d19b63844668897309c2341a666c80b1ca1328e65187072af252d467285f112ba4c5c9a78e2699474f1c70749538b2e10943cb83251985165e7328e6707c6165c99389531ce6390c5698acf18de376418b87132aba13a430e93e5199a1bb4c3c8df692a7399c1f1859703ce202c7238c731bbe5574651895319a14c9e73383e30b2e10943cb932727e21fc43938e0ca64f399c1f1859710162faa732c4091cc94c763758518a5ff1e5c7e15195816a4d1a683c72904d21b6a457cd07115d409e3b185f504ce1c0c36d4fc3864a18a42b299e69d1718bc32b4d058a763412744c62f27bd3a1629d86569d071c9c317932c9ce7076c7264e6984de0ab2733c4031cc90c2e137873106160b92732c797197904ceaa0813299b7391c66d8e109cc718bc9934cdb8e4e18d43fb4cbd864a1094c3887e5197a336a730c087010a0f8272cc29905421be2713d8b107ed1b6639f873d30ca1ee235bc11731991abe39686ae89531adc3d8872d09521aaa2cbc7eb05fe202c2cb86d915e230126fcc80b1809254e0c18df68db31fac2cb82ff1016254c36c4af1884a13624a9c2ff0fd6165c4a9842505fe1364192842510161e5c578856319c92bc6192842533d62bc45798c811c4e62b41068271126e37aca5a8df91cd1389e192842533d6320430d86230cd64d24a9c896f1bd62064a5a46d9884a1b6426c8b8692a7202c30d96a912a637f638d872717b5254e0c184250f2e1fc44a9896f0d9e549a6fbc72925fd37b637186f72ea61bac18483a7293e0834c5045978b2e2ee43cb8bad2a162e9a193c68d064e20a26cdc7b90e7a16f4af44d4b818a13ac28b459785fe00842cb48e98f6216d2010c1990c36079cca8950511d20084c6b807b004e5374274866b0dca5712471c71911c5165e17f880b1a9637b45dc8bb5085237dc30d87971b36264c4c88b5b1756258c4ae85630b82165c48788b30f7a188c5d9837906ea62b41178fc3105137de210861b2d5218e49cf81971b36264c4c88b5b315a1bdc3758963318222cc1178bb29bdb202c5dc96a5176a2eac2cb8637174d36ce0b681509a970bfc6a58bb89ad31214b574d4b9016352c6b496e512de20646cdd4b5174935a63cb8d93296a257498b87f10e4e367a6a5c80b2d4a2ed4b728971121e4cdc5d542ff85fe076c5cc4ce1921e1a1ccac4cdbb0e2154a661c56519c932f64ae86d5269e4e72643c12906cd28863478d4a8be71cd4b4b437fa74e54920edc37f03b610d46098a2106fe076c2198797084236cc2b28ce50be60c7ca6f45f38aca366ca8e8ce50be62d2c3b2931d16cd28865108ded03b60dfc21a8c1306fe076c21984350f2e108426c8cc294430dfc0ed8433086a1e5c5108c871d0e1e5c0ed84211ad232f438596d52af100860cc99512782) (ReplayFast.packedGroup 6 0x25cc49699dd182d2c6e58f8b1b2a75377e60a880b05fe4cac4bb8d810f22377c2108ca32849161e01d803f0b0d377ea908b9b0852377c9e84d9d813e306c4bb8791282e0bfc4058729182a305c37f958b27a20aecaf94c59b3b254dc62c4d81813e306a37dc791282d027e04f8e108d4710e4675465d8cb2195c0b380ef2f2d027e6c0809f0b8a25dc15b876b1b3a1e4c3928e93263210e4c95880304361bec4b28967125a206c351865d0cb2147c71946fba96a1f8c3f394051c021bec20180cb1d06547c155820f046d4c661f1959c9d27027c6c083e32b3a074c4bb8d811b3a1c943c982b70ed610e4c9583c51006086c74987e312ca24b434f4e938e16560c700841908d23a0e189823726e2561a6cec8031d2536064bb809f030a171437f871f2ba61f8c6c0896512ce10e41e28921103636740e98e832bca1d02741c2ef05e611a420c8c949b3b579432e409f813e17145d8876b086a546440195210dda50143fe89670c4656da04fc5c5013e3a0cae98d9d1cfb200c6a68e7c9d072ecc73d8e31886a664a6d6c4352a321bb43fe4d9d9006370a04fc5c5013e189c71895d3116b200c60b409f8b8a0cfca658913297e03bc04f486daa7a15943f3956f2852103448588b511d6212446285830b0204bc25f9668813f1594436896311d6160c0b0809e90db15943f3956f2852242c475858302c2075420688b710d93536cc987fb19db1dcc3b8841503320ffc37b861698935394a5a409f8aca258c4ae88eb27c6160cac09319021a04bc04f9395108925de4bb82ff189233b44028cee99db25dc17f88051a9a33b4624897705fe1dac74a992b0436202cac58e969a9b33b46248d4d2ac254b26a6c9771c2133b6624956b086e10eca964c4992ee0bfc5b48ced2ad610843c887711d064f3c4b8896f11ea2064a5a8c491b2235346da96a5294e36b431185630b82165424f8d9c9a9b547431a8d9c989320647148185296a3534aae84371891353621b8d4c9d072ecc0c284371b01377e3868b4c99db30545b4897705fe55843b58ceb3256086cac5880b182d33ae5d88185173525de5b48ceb182a1e4c6768977296a55bc6ef4ced99da1714ae98c17086e0f14a788e8317ad53c618895729ab31e4ca78894c99db1e4c6ac872119da579e3f7957f9c1e25c26acd56b2a5933b6317956b1b3a0ec46ac4ceb8b8a1dac6768ceb2afe188c4018e930dfe1f8c4b3881b0cae579629b8e30aaff6394abf8d81030a2ecaacdc5a30b7133b62e295d32b3633b2ae9c7932b7b1bfcb604ced99da55acacec8031b07370c0c28d8299db200c676559b8ee61dac1e2843910060e8410d958b19da200c3b984390ed60f141d0821b2b161e4caa186232b362544a12559b8ede2064a6594b5280a39f4cc78e00ab171bfcc9796b70fc555d62079827321955ce0e9841b08d1559e39386350fdd156e270855aaa7f079c20d876b32560f14c0e84fd310a07441b3829f321954e6a538bc69a9b36440c28d4ca58f1e4496399c6aa5b36140c28dc499971c7438f8ccaaa4f61dcc9744fd8836079c2344289851213f2a87c6192bd6647c7155503899212c2a77c3172d29530ea68824b0f75527e4018646a92f1354bea455b8e4e156aa42c62d288f1e6c49a543d8a6e1bfc32b895f0fc550e63c887eea82f18a4a8e53f38c521fd4a65896ea7bb13a4ce153d5848250e243fc85510fe59029e4c095019d054e0a9814d0f4e59c29e0c1d7288e5d823e8c7d10b3a1e22099c165021a04ca46dd39b090e236a9dfcc852d4a322a9dcc4bd2dc54e7609e81c6a72f2594a5a5381921a66da9b1c56b0c6252129a1d8af28c25492998d4572ea14cb63c293c8a64f6754c4a531b8fbe4d8a510c7df144123ce21b88f2a3471e64ac545db8c72176a734c7092b39397601e97989cb70c247344e458e0e22ca713c4d30aad37b60f3861f083a032c38a98db039a045ccca4de98f565792493c42316e11b2e31d958483b702346f64185924e1b2c2b1818503b62df2493c6cb0ec60ebc203993683b7249c40181db1c4e18743658563030a1e5c1928de9296a258ccdd8bf49bd337ac6898de883b7249c401880503b6389c20d85c50f6e06142dc86cb0ac615843cb832520b64b142048e450c461fec96c842317f22d1c5e88b631a26663ca5d8de89c8b0dccac28611260e4f6c2aa91a325fa194c90f845508ca4b641bd92aa9c4f1b2c2b18565030a1e5c1928e5d1a26396a365ce451c4e1e5c36596c09c4f1e5c19289271006389a97fc6232a85391649385c51c21249e1d88185124e0ec43cb83251afa306a4a9c5c512a5249e2b18bfc830b06144018797124e076c7228c17124e076c3cb8e6592ee5492493c805030922ce2438e64830b22cc40583b1030a52d44b199bb183506161d88bcd03b617140c2856d0762187499c95850306188c4938b5504ce102471494192635249e30e82832a7214b432b8913265e206449395251bbd39ce04285569ccf0224a9f4e658a5e60e2728c9211c8d22ce45981db0b8a0ec43cb8e4d17be306c37e8d738f725a6472348b3830a5a9431c856d0762205c30d939f031e629c37b86eb1c9a35cc210842313b227745e68b712dce52d4c608963045e22cc6104d73830a5a9430d939f0c72063c0c18e4d03ce0ec41928d730dfe0fc42038d151a1e246c69d4ded810a))))) (q (q (q (ReplayFast.packedGroup 6 0x31d4a068d810fea4f7c3948cc898eb18bc5ee44f796de4f4c5d043a79b86360c20483a708061e2c5a984f700061c143f1896511b2248c3c5876f0eda1c4ccc2989704de136ca5c8bca874f370c2018d8718b2000c27b878b0ede1db46d2840918ea0c5c632896512ba248c98b8dd319a6625c1d381ff315d374e39484270fea18bc7094dc38f162fb42018dbd80061c1462c87e312ba4c5c9f1878b1b8255ac6de4dc198b2361c3c586230c5233b46034dbd96de4f4c5d0932b2b6a301c0c1958099cf4e9c3fa4c5999ce31626dac1af0a2136c62048cbc9b3b109c3fa4d878f16361c608428991b2137414485969b0f202c27b4d758fea1fcc36a941c99cf200c27b4cd784d25a7a2c2c565090e1612667c877114d21b618482aa89ef1e2c5f68ccf10da13dc66b862f0c461e2c3b88ce70c1e35d430d8e8c9aeb1dc4001891b2b0a1e2c5e54ce78f1613a45e580030f16246c6114cd78006549427b8d750e361e2c4ae9317281a1fd43f7879d0f36361c7368d6f0f161a8c673842719ad361e27b8d750e36257498b87ef0f3a1fd46678421281a1e2c3b9876b1b02360c20793e1265655ac0cd83f90672361c53786ed32f5360e3c58bb69b031e2c2138c1f17421a8c5b74ccf999e1e2c6034d758f16308a1adc78b176e307c1ad8b6e9a8b1e747e14ceb8f3666ba673c3c50f161dac6d88431303a64acc429574999f13dc0018705278a21b264bc71b0fe913de27b886d8f162f7227bc4f718b21e2c611886d180e1e2c3b886cb1822000c3828c95aa4a39444b2486d8f16308c5f68c59192a2dbc21d880510d932563c58bed00061c14580952504ca09a44ae8b53176e4f8cca798a299131594b614c698a6e1f8c4af933e89ef1e2c5f68c5900061e2c64484f70e0a20146fd8e2d090e52d49d9991889ef322400187050f161f8c4b2892311b224845e580030f16121c29d95b3116613fc27b81ff016a1b4c3a082ef051a31a420c82aa9913000c3828c6512ca23643c58c59100a3a343c58e07000622cc71b4c65aa4a000a62cc78b184d22ae45587e2963f518c9cd4b018d0e5a7c4b2952495ff650439e4a69821a25de0b097e490db000ca92895d27c625942b287050d0e1e2c3b584e10e3a5b0ccbb86db0c46098caa1951919ce09a46de400380061e2c60c45338f3a32f228ec963121e259449687930ee61dac34f98f70f750bde398931a80072f9c00182f689cb14b4667400389ca1ca400182ff0f22579c27280030a660bfa001c4e50f22000c4ae931705ee1ca49e987f1084e14746008bb126562e6a28ec79112650bde4368b68800752d4001876b0a3a0bdc20f897685ef0bdc5d88e29169925de5e295eb1c5607842a4854f008e580424980272c76024435982530d55147617b84e50f2225dc20f851c92ef25dc6da8e291911147617b84e5296a1e444998b011bde58ec3b7876d1bd90bde27294b50f221dcc20a82f733b224cc57f8b011bde1c5428e42f789ca52d43c889772ade0bdc6444977aa1655bc632486daad621b21adc43d304a0d6c4bb491588425462436c00319d61a8e1e2843712ed139627282ff100a306a272c6a309ca306c60086230b8a18fc5fa8bd71fae52ec48a8963178a195cab7852d2c7a2d32351cc1b10da000c351964c916b257c3f344e59836000c272964d10da22d43f186ff0872567245ac95d27c665dc5eb44e58b8a0cfc311941b116a25749f184e4916b306c3f186ff116921b660d8a6912ba1f8c37f8e7d14d2257448888e707c617140018c1b067e15942c18b1f0c46196432b816110d929a653486231836000c58fc4352c9929a69f18a6889cb1594a6594292b024c542fb891312c6139432b88eb0b02160c25f810d02c2374c2454a698b8a000c60d87330ee6103c21a83fb100654840c194052b02258c4b38e7d1fae206c32b85371c3e5aec70c436592c62574487934f07ee1d84a12431383ce106c3b8876f0eda58ec0f098db1bda0d94af58df506264d4a4bbc7730ed6640a1f9c3f31c5124cea858bd68a3b58eccc142f78ee61dc462c409f8842664a001c09f12ee1dc45348b1f00063a546e087910e52109c3f8896f12ea206440d94b51c5237fc64a95852c7a543c311852d297e0bfa001c977013e29a4001880b05fe306c392879305ee1fc42138bb085ef1e4cabf421f80a2013c8d1400394d2027c4bb800306e60884a968d83325e4eec9e94003813e1e2c4068b1f14d225dc3b5821f05ee000ca96851d1d2d000e3b58003084e35146e1851db256086cac542f7813e25dc392879314d21dac4ab8951129e24b440c931705ee1fc421387e30dfe370a17bd52d1d2e65f4c95421f813e1e2c40689770e4a1e4c58f8a690ee2108410f8951129e206498b94b50fe2380c6e294a71c5219acaf58c98843f1154210809f0f1620343c98b1f14d225dc3b8876b00061ee499b85bd1cd618e42d8861b0c1e528c34140038e4a1e4c19f87f112de2064a5a80031b863804714950f192d000e39287930fe225cc490892d0dfe64bcc4487b92ba21cfc39e9337043e17242e582b905ee4da449988a70a3a000a58fcd9d180129a64bb8d9d1b0229a473d8b1b1aea4f4c4b9892d29212c6e207876b078a10c4ada992b290655d412781a108d129a66c0840f013e25dc3c5932b1bbe203458d8b1f14ce29a4a9d4b1fa7a6) (ReplayFast.packedGroup 6 0x8ac0018421013e378cb26952512ba4f8c31199931bae0c4e18983a783065592189c5fb09c2372a04fc42106b6000c04f83132c9a188ca92896312ba259c7eb93e3103613dc0c195811bca18f417f8dbd1b9e195c29b88031be10c4e1158df3122a08ac001870504c609e465f8b011ba908ae1ad8b1b0a3a0ec45c8835b076208ac1d383130c46000c3b8862f05fe529c5c78da11b01147658d800306261fb428e822b074e188c1ad87710ed6334c495956b174e18bc17f94a7174a368448c4cd38842188c15b8429131a2e3420793452a32066c19c86ed32f62e5431b8b909637000c3f6851d04560e9c99586a31256109c58d8e1717492c6e11583a70626188c1ad8771294e0bfc3178ba692570c4c11583a70c46000c3b88e1716ba529cb6a47ed874e000c3f6870512561f8c4b2892327362eea495c00306b61e443938cd28fdb0c4c31187712b0a08aa28ec22b074e0c4c1ad80030ee224ac28e86230f221fb49e7897312e2248c487939b266e50946ae8bbe8fdb188c6ac451d8ee2000c1ad83130c460e9c115892b163633b43f684210ed664ac10d851d1ab32fdc2e0862d2a1254e417f451d84560e9c189862306b61dc46ac851d1b7a1704a5a94a7177d33b63c88d869637188c1d884291b061704316950905fe529c5ae956b174924ae11583a70626188c1ad879100061dc458d8ced1b0e0ec44954d87aa4a25944b18923121e4e6ca128b8f1abb529c17f492b845617bc6c3892b171a55ac5ac492b92560d6c001952512ca258c496890f129a0de4c444ced963608ac189862306b635745ce83b119da2eca58dc22b074e0c4c311835b0f221dc458d8d5d17b21c9c31787f105fe25bca538819296a2f1a6aec3130c4635741ad4b1b86261fb4210835b00062c6c189822b074e188c1ad80030ee22f6431782ff294e2f1c6d0880b183935763c887710ed635721bacd5507623662115c22b067e000c1ad83a70f2215946be83130c5218d4a92895d262e2594491892112c6243c1ba82ff1aa7202c5ed422b86b6000c6fc822b16ca10dc3518c030e422c6e28e952484572c6c6fc83c50626188c3b8876b136a26c46a98bad081e567c9d284312b6a1b9437b827f04fa5b6cc95811d006a55d411598850356069cc6586ab0b6211ecc2885172d1d354e001872906b61e446a94b1b9bf2000c58d8705175a300c21393d09bf32e5c0018df916ca0dfc9e94df9aad62eb41ad83b1172d234e6f683b886eb1c143c8871b1b42620c39f873d0f725b94c5787bb090a091c07885cb06ea150c46983b89b436414a3094b49b2b10a426c47f7a62e4f4a1d3c313074e18bc5e743a786b61e4400183a70fee2d843948d53884e334e1bf87f08fef334c3fb932b17511fde3fb8cd397c60c4c31a8bce8fef2f941ad877117260ec43fb43a79aa655ac21b86a306b6000c5f48ba90e420e9c28e94870812334c5a24d539bf20d6c1898d950762354a6cacdf9062655ac6d086351b2937e66fc8dfa9abf368c1d88d5e9bf737ecab58ba89bf70d6c1d88b929bf337e418986230ee61dac1e284370d460e84a49822d074e2b5cc568e4a874f0e9c9e74df9aad62ea418984210c461dac5f289a3134e62e4c95822d31591fde3fb8ba89beb4f1c5e74d5daba24f3c24c89710b62243ca834d539aba18d46a94def852e03a41494ded849262ba6efcddf0cb603b407382949bbf03c407582949ba75e5442c4dc388fa57326e0d3e32a1936f62e282fe9b4b0dfca064cd599aa55ac6d7431380060dfc1894d87884210a45c69993172d0c4e1ad879106261fbc393872918c9360e5d5956b16c524ae5d9956b16d50e9e1d389708fef186c3fb491990162ed23fbc199338253721d3c90f12560d6c3b9876b129a63dcc44431386b60e9c48c82ff00060c4c38296750e4e1c6c39087f7076236044058b5f0d4630726c0c80b173d1fde001835b06261e4421387290fee33264b78cc19032521a1b0c16703be4fec1dc431388060d6c1d883e3074e246417f8791000654742048cc10842109c1f28d81199237e40f3880b00060c4c1b083c531b62e445cf891b171d0c4e30d8003062613f41848b6d16ba246c5af4d818ed626144c18b3d16922ce4c95861b045a643ca9f4cc186b61e44660800286271c540658e2b09d2638c023802706253326cc499c6923333245a2800306b61e4448c8705074e55e4669c421084e62e45f28b61078a0c2427e491992322ea2664c9191752000c382840929160d6c00187050f221dac20494870bc6257439093170fe61084c5c992b16c208cc5f44c5985f60be4bcb491986b61e44001952512ba4c5c3f7872919910e9e1ad8791123231641d3491992320d6c3c88c590fde4f4c3938c64999355ac5b04c6596be55ac5d34919923231664b7881918c924661ad879107620e9e3f786c90fc60d6c3c887ef0e52258c48783a712321a8ca128b609233258c4878791284a2e4a1d3c963121e50343c8942517d10d6e6698c5900060e9ca43895d262e3324a068d81056e1e2c5db835b2ac22e84210891899931e2c6644cd39b0e31643c58c75000631641d3948712ba4d3c98b940d2692334a6c0c3a70836000c62c87050f162fb45b78dbd2916360a669cd811ae933266e08bb689ef1084ab243a7874e361c001870518b21f8c4ae93171b861e2c6c184f706e6)) (q (ReplayFast.packedGroup 6 0x24ac32e800306b6245447082ff1ab20bd449581eb013e10845cb869d1739027e001835b122a238417f8d592a4a0bd404f892b03d60d940c183291aaa200c9ee8b9f1b4204fa194c35b122a238417f80032a4a027c1b2818307c6259446c8d5905ea24ac0f58e45027e4f7436c43278f2e0e14a4842f583d6200c495891506b6296c17a85871ad90bd604f892b122a0d6c00182f5190e10641d38c4f030a311217ac35b122a24ac0018da10652027c0f5833f0ee21b2c17a8326865335240c28d8e864f36a40c28d6685eb1c7c2b2952519a657cc4b2896312ba121424082f512462484475890f315e1e2c5ca95f30e0a1a1c3cb81851afa0c9c5428d970652138a52dc91503d60d6c001840f100a321a459cbab030a2e5232ed9771721161e0c28dae813f07ac4028587125624540f5835b013e19740c288031ad9197604f858703d6200c66a409f8b0e24ac0f5876b0cba18fcaa1809e827f04fc6a7409f83d618fc001891506b60bfca92896511b23564382877114b632bc65388b32b0a027a52dc1eb122a0d6c0c28d4d100632e232ec587125624541ad865d14b63254655818519693256001891506b60bfca92895d27c624accbb8ca7122a0d6c0c28cb294b7000c48a835b05fe07ac19f876b25fe147236ccbad030a2e5a32ec1eb330e000c48a835b05fe54944ae93e30db2337ccbb8cc68b0f000c1ad89150dfa161c4708c9505fd161e0f5880506b6000c37e892b122a07ac19f876b05fe36f4a928d5912ca258c4b39831124623ac487881b19b2161ca1287bf0f2e37b46ae87fd0c46296c32e4d5d900a11246434875848e0bf44498875104a2b16004820292a7013c9ea492b86b6245449588e105fd24ae001835b03d624544958953158a1c14a928d5912ca24846ae88031c8e2fe434e8c1c9abb000c1ad89152a4a259c40d8d5903d624ac4a98ac50b8a300cb2686230cae14dc4018c04958b2f4c562869d17a10d96134836499b3121434a492b922a07ac1ad80031256188c31389532c9a2b166ac8bd892a710e40f5492b922a0d6c001833f0a39245648a86d917d5245648a80030e0a54944b289211c8e2f3a48acbe511c320140f548d3a832521a36cc80303d508ae210981c83d708ac0f58bee8d4706142048c4a850b1cb4a7c41ed8e2656320f5c0032a4a254c1158c251b060d6c4b2892100061c1436c8e4705fe1cfc39e80f1124662bc12381ed0f2e1d7c6c08d5d0d2a121423e803d12c6243c99b895d11d608ac343833f0f16276c411887903d624c4270891500061c1439e852d04565a944958e6f1ae20a1438a93be850b08ac1d386a283d7091c14281eb04051b661ad81ed0f2e1d7c4b1890f11d6259449089230456000c19f878b158a1c1439f873d01e262bc1238695090a00f470b882511c2150c2e286d90f7d1e2e2e5994d0f7d1b66382873f0e7a03c4c57824711a61a520f6c0030e0a2594491869509021214c57803d06b6258c487892112ba385c1158687067e1ee43dd94250b9615e46f68d7d03da1e2c66c95f30e7a03c46cc86d91b0d3666382873d1bda001c19488d3b00e229c46946d98f72172c4ed84e38e7a03c401e86d91046203c43c84e304060a144984d878a862b14a1a478b92a61e2a66cc9531b061e2a351c6a319b1360e38e822b17bd36064a9822b1b021c643918e389b03000c1ad8963121e259449187050f261a543dc85791afa172cc448485124224b44a9822b0d3e0ddc6c0873d184936061ad879312ca24b434f8963121e000c49198891bda62bc115833f1cba03c4af98c249abb000c382896512461a5424298af12c6243c490892d1c2e254c115835b067e382409f8e050f261c64a5b98890f72338439f873d06ee09042e580f11cb935663c98e6492a7254c11580032a4a2594491939b179933b60f9828099a71c14af1952492a7106c4a949199232144265fc7051911254e4a986f70e220d6c0018705190e54942a689651246370c34a49538456254c5ef4b018f265af24a9c0030e0a0d6c115841b12a6321c2a687110d0e1dcc60489dd13b21594a9284e1191225944b1895d0c4660cc49188eb27c662bc34a98c503fe11f40c183ff1772061466b8ba316e2187cca4991d0a22146c0d98b0092a7106c3b7835b00064c6c3968953190f36f417f87050fc625944b1892311d6243cc5794250f7e07fc3af83ab190e160a4a9c22b06b6000cb528b1b08fa1c1434a892312ae4cdc737879312a61ee258dc7110a9a24aa580d59509cd24ae27486190a2124660e28514922b08ac60447ed8dee14423c5c22b184918f6cbb8e3889ef362c0c28dc68627186c9cf413f8626027e5de809f027e000c38284f70bf710e4b2644f78c4632245dd409f813e0d6c5d28185171d04fe001809f06b61dac40282ff1b7a54944b1896711ea206c2fd8b8f08726074b26813f0c4665bc32b84f7178117ee0c28ba48a3b1714a92896311d6161c4b3881b121e25944918705284a1a54c5787bf0ebe1e5c24282490b061974003966489ef18fc6e68537100637aa1d3c71f1c5d027e04f831384562f3204fc0030626027c21a964d0c4654944ae93e3074e560204fc4350626027c1ad80030f165934a9289631fae664c6f2863d1b7a188496c94fd0b3e200ca7d4313862638c46eb4313800610d4b2686232a4a25749f18312813f) (q (ReplayFast.packedGroup 6 0x3e847e7828d1d69326664c8e031d234c944b289231cd2306a701ce5d1c0539fe7e58f9d051a3ac2732c24904963e6a728c68f0d26394272ec41b171532667018c9912ad394618c8311046d326620e8c990d1e326c403880b193e324c6ac8c769c5b3e8c7f383471df5380e3c2877712ae3944378959f0ede224c3c283690dbe0ab42348421086e380c5c59325081625747d0934f04025a246e24e03993231046188c530e0a6242635c76f0f0a0da47ff8fb120420d0c1458c4091275dc44ab873b06e61ddc3c286930d220114635974d042a085c1b89713047e0a0c1d083a51ffe3f8422484552ed240847ca8e9102ce224c45283b9068a030c7168f1498d7255c3498e7f0f0a1dbc732836b008a5dc470190211cba04549db8e6d0de2567c36f8dc5081231ac64c4e658eee1e1420f93731cc93a4e3bb876f0ea61f6a748c24b01da0c1a746c68f0d2216942584e838c06191a73fc255062e084a728c31906224f2c7284e5dabf639741b84e7d881651ca738d83d07fd0b463bb87850d1e1a4c1d182d12bf538d6ba28f789c075dc4687c78506b61bc436f86930ede106c1b4967f0cba4edc635c0c30561255e61286f10dbe1a3c37f8c6b07560f441e28f470d7a255c687959f2042101c2058bb31b92314c38c8793055a0bbcb4d4d0f88b231aa4abc68f0d7a3d1c1d586ff0de21b7c69d8d3d1a821c64c44845908c6255c81082ad316e3102635c3731c06318c6358fff1e2a343cb828b8a9a1f1bc434986912e9a085410b8fe1011e107481093e52f7e0d142488d0f2eee34ea717c3472cc931ae7018c632e2631acbb68b8a98d731ac71787770dce1bc43c2845d08920e8412993cb01ae0ba2635c6912f561a3c35e88091c06318cb898c250dfe39c4bb68403083a12b44b28923124231ac7348e871c8e38d2635cc931c8e31aa738c6ff0dde1b7c3478d3b1a7a348470b87190fc6343c4b280c50a2a38c6490939898c71e143b78c629c075dc43bb86f10f0a1b7c34786930ede010c7018e31022a4e4c9db841b06d2197412c80c305620c2411b8e5188a60e82701ce711ca6010c0949771184a1bfc3bb87830f0a1a4c348876f1ca24e4440485bd1d0e1f8c4b188eb0b06159473f96e72a5e2a147018623297638d2728ce71184a1a3c74a871900865dc437886910ede203474c8fff0c9a079c7288f950806059cacf8dc50812101c64c8d3b2cfe4edc73e80c3092a380c765903d09ea1aea73ec09309e20314c028eca9cf700f412496ae9ce339c43bb878527260e8cafd8e3106e211247ff8fb120420d0c5c54e718ede1e1420d8e6f86d239b60ff93429c331a4c3488e1899e71c7c38c8cf29cd710641094e6588920e8272ec3c50eee1bc43c286df0d1e1a4c1d195fb086e1124996936d046d394634787b70d7a1ddc3c284ad20422594224892d2a4d38c63bb8785074657ec21b8e309c9f40fc81984f51d7938e61918407069538de778857f1fa138ce0dd85109c63094c9e54e2f8d1e022404386c09c5b045401a4e258d1e1a44bf54e1fa0ae41ac2918ee29c335b9ca054e138eee1e1416b82d30741381e08a94aa853b1a4c14e8e0584aa084a450cf811d763d440738161266110b6b3f80c3276d0b1e08e9778858b059c9c783c101c203b445082c5058e22e4134842c9c030d141a392409bff399c6fdc4d30ab937ae6f58c109bf3135448a4df3800666fcabe4df181ce37b60b081d49bd70bfc727455189a615442f64de589a650ca6f1c6ff27893756a0693bb2345373e17f8c10846300cc11884ae9b9b0bfc5674dcb8f2218a46de8dc12d8d370e6de87bc9b5f641c99d4dad8ad64af235dc70b2d6a52d235cc6b90d7602426d4d3032206148497c4da18ada5b3a6ccc07700f617926cbc7ad0ada36026c7c07700f61ffc2f64d878e4e50e26c1c705281a39444b94d7d80ee01ec2f447a58e661eacc9e46b58d6a1e926a7c04526b532ce5da8d4f1afa64a46594d8180aa01642dd4cb39966303c3178bda9afb353c5da8cb317f218dc5ed4cb38c462cd45998cb29ae31dec9bc4d67a99203426aec7b5066a1e226a7cbb5086a2ed46a78199195d355632792029a9f2f6c6a7862327ea303a6a7c62b17f135361be82269a930454ab44cd580b2600a663c14d1af532e65d0842916dd32d620996d69967066420998d8995f670c37596ba85931c349f542c585921b541624cab8816178a653c45d27d1325606a94e72ac5321e9e793bb1299313e26384b0988b000c3ef86ef09de656a542c7df32ba185a3b4c5630f361da252dc23130dd24ae2b28946903f0bcc63846cd903e0fd227fc0ff26b913e627f86cd09f1245634786c28fef1fdc4ae48e1a96a5184ad941ed862e07b421b81b308d122be21296d0895b1bfc3f244758d661ab423a84ac90271bfcc4846cb8646565c20388ae8d3b097c1f0465d84b2084a2c3c2011f451476051803489c71c149e844818fbe642a1c2c43705ca53140a483cf073d0d966de8e910b7e39c21adc003008a010c1b643299c36389217ad41907e904fe32992d0813f10e4c0e400380060d6c48a813f013d07ae424881300be04ba09fd7c32a49027e1ad8003122a2384a928963121e36f404f87970f71027e04f800306b6245447082ff125607ac19f876b0a3a188c6d68b8c813f000c1ad891511c20bfca92895d27c6) (ReplayFast.packedGroup 6 0x108419384510dce1bc43c2868f0ede1a8c17293570e4b106c1b446a385961084193830908ba1b9c37887850ede4cb41b492bd05c91a867ff83791f911a7e7ce8fb106f2224c7cc42c588a20b1422e87a11a8e1a846c5831718964af4204869e8d430b143d0845d08a21a3c6c486a119621c946c2870505de0c9c3c2876f0e7e24f449d88cb103262bca4381ff06d21a8a350c451058a0c9c3c2876f0612312c95e845d0f420da4351869f88a2361419387850ede0da465d42c5858a11443478d8914e229d46c283270d261a7c6c588071b1a1e4c7ff8fe11116086c11e9357056e315c201845f290e3e544b2896302ce03b4496890f29861a8425e87b88d3f1144162868f1b1229c453a8d85064e1ddc3b78fff1fc2092c44593570d3e315c3c9845f1b1a3e543ed80ed269a62046b284852079222e1628fe10596108422886e70de20b947e482bb19611a7e228868f1b121c646c2821b26ae1a7c62b892908063302162c2c519491a56347880910161af2162c4511b0a1c1437382cb08421bc444982e519621a3c6c487250806117ca43896512c6248c445892d1242243cc578695058a202c40387531afe36343c987b90d3e0aec7ea86551edd0b16228868f1b121c944498a7114ea0b2c1938d8b0d7a1cfc39e87b7048e0aec25f8fb5058a3daa415c7192be50b2e22882cb1b0a20ac228868f0596362464d88071b161c646c288091afe29cc53b87d32dde3374652845308ce4d44679d77d1ef932966528c5699bb1c14201844908be521c7be977d1c62259264dc451059636143478d891b1a1e4c64d97590d7a202c3a98d7f194a315c201844908be521c7be902512c61954a764c5788a2361419386f10f0a1b7c3b78c56997751cc67b4ca588a229dc1938d0f2e25326e22882cb1b0a20ae81884491cda20aa62bc2ad06d2312c73e8cf694571a3c349824f047128461ad8a4e85970b2c72e8a2b067e0b2c3498413083a371410b8c5304022842598ce2d14a3010c34986910152045c01a4a2b859610745aa9331183528a6192826718ad28462248fa2913b106c10b48938d1e1a4c129823885970b2c19384510f0a1dbc44e8f25112635241b5492f903a033a449c8931715234e3c286930ede0d6c1b4836b2b92381a44ec3271fca1144347869306fa2272449c4510d1e1a4c449889d9f7208e4129902091270c9c7f2833f08a21a4c1be8f2511260534045816d042a3bb2449c33f064e3f9408a8eed2e26408240ec83907ef21940ea42cb903a0b2c22886e70de21b7c347889d2ed2224c18483f70559224e3788785194a101c4498cba913b1bc43c291a32a2e224e51483fe90570c9c81884531125207616583270f0a1dbc1b4881d085b10b4193878506b61b0c5dc442d885a10245aa442d8ede0c9c3c2836903fe1bc436f858705621e141ad876f0859161e34782ef06120c5c6778cf50e0a33cc2c3481d88a21a3c9ab86e70de21a4c03c80531456084c18482e68b0f20acc5743f7a6ae674a165c2cb0d1e1a4c22882b7047a0fdc1108fbb08a611242c3889d1b89161e7dc8fb30de21e141ff881d0b0e3ab41478a108b0f3ee41938fb50f0a1a4c3b78587034e0dac10b8c4105163e6240ec7850de20ffc1938fb50dbe0a0cba982b10b0e1e1437883ff064e1dbc52881a72a91161e0d38eee87ef0b2c3478b31165e2ecc1fb868f1d2a1bc43c286932a3254c469e8c9b042e161a3d0c6f10f0a114c22e83f887ef112436142cb91a609a4192868f0d26114415b823d064e1c9411087a129223f247da8fbb125224bc2298455265e20747d98f6b07ee0b2c07681132caa0274432883910a20344b8f849f1c4a3efa469c3250d1e3a5438298911a7a39bc4698cdc9cdf1a3c74a83270f0a1dbc2018e6ea677108c5d9822119750c9e3c284590de2113c1fc86e708c6114472982e5064e3f248108fe120620aec65d8cb107ce0e047b294e31e753a66aea90629ce31a44b834e538d1e1a4cb6f4e378d1e1a442574dc9851e0a447cd4da79d763b0c2bf8ea09a0729dc59882211455327eb878ee898ef38dc7ec43278faa0c9a361c6f10f0a39c20c3c1871a051a8e67b84071a8d0c9e34784510d26097c11c86e70de21e1435e86c31bf2135c22c84631016119422783f905ca0c9c6f58e350d4649040ff93431d3254b472946a3993e314c3518c76864f11443478deb1c6a10246a38cbb176637241938da6a66339a4ca39688a633135c96852ff84be37e2968c25d12294af63498e049d0f3ea475584f51f49255e7b7828b1ef1114622892bd04be255c378868f07a20f143618df91e8e135c22c92412b3e468c7a384591f42490440584651ef25d147438d370402324a95ec4510de24af41e284592042567c8d152bd88a2255c37886df078a0c5c22c8f470559468e8d19458a4831bc436f93a2a347102c2048d0294a31b9c37787850dbe340c528936b18813f9e75a900509ea40327e1c705163d28a65148a2b30793beea3c8a0c9ca31a4c348807d32e528465088a0d3079380e15e8f6a9a83094c11b4d219ece3dcc1a18f789933135c48a4c6b849e4f2a449c6df0de20ab46358fe088a3255c64c88930eee1e1472884510741224e64c889312ae1e14347876f03ce201c22f83691df6380c6a08d371a7634f46ac8d209df71b7c37882ad16a9380ebb6840b0366)))) (q (q (ReplayFast.packedGroup 6 0x212c4508fd1022240d444882c500aa0aec7f6816300760d1cbcf812f1ea2001c00982c7104201044398ebb051a080a450c05505763fb40b1812914ea3e941a3979f025e3d4408482c700fe589c709814c912303c40778fd108ce3e02223c111206a21dc22380f101ca315c7e88ed91f7a1cfe12782d32795111e0889035058a0aec7f6816300764ff40289033088e132c81e44478076044481a82c505763fb40b193fd00a238dc81942c5896e130c25d8aa3206d04460888f51021a0aec7f681630e7e0cfc097884d115204a43c2876f06da0dac392868f2cca0dcc9ab8fbd2ebe408c16284471f010b160888f51021a0aec7f6873f067e04a43c2876f06da058c097884710ce29d4162473f82223d4408682bb1fda058c39f812f108e219c4488f8111420b161628fd091430aec0888f51021a3fb40b1873f025e21344548725078629c481e489188ce22447d281111ea2043415d8fed02c61cfc097884b10663f444508ebb051a2162450cfd111223e940888f51021a0aec7f681630e7e04bc42688a9109621dc450828b1251228615d8fed02c6572c7de903d26d20dcc449489182223d4408682bb1fda058c39f812f109a22a40948a7506e23f447de936906f211548114859812e03a405c473f85763fb4181c3470e123e92088c1110e7e3e02088c11101c20c0a088c2bb1fda058c08881d48e4b1a3c11f824b207a3f443ab84d50d81044615d8fed0d0a115c7d28709067e0442384d7132079044615d8fed02521a1422b8fa514ea3f441258869114a219c4238163007604bc09a83c30772001c088810f0f2e20944a285c912a21ee222bc869114a219c439884702c600ec124834730ae04bc1e183b9000e004c088810f0f2e2094101820710521c2448e8cd8860b1a4c32e84192e250aee3478b3105750c0ec2e8ed885770aec439803b06063ef40278c5708ae3f4412188591f02058444882b7057a3b64b9a892710b20c0c7de84571fa2090c027830500763aec39288a0924f115c7e883031f7a00ec02782bb10e6315c12188591f02058444882bd1db20adca69489199760c14a68485988ae3f4415d887306063ef462b944510b23aec0dd903890b31c94ba78f510e7f069481c47258d260a0c14695f11f49115e15d887306063ef462b944510b23b6422b8ebb012a1c947c080b905064af44938fa48e4b216476c84571d76025415d887306063ef462b804f060a40d4a22803b02c21c947d2980b04822094434883d01a214bc0eb445788ae1a4cae48fa506063ef415d8873108e40141a4975b05061cfc0518f51021a04bc0b088908e7f1bbc36f98df0a2206bc0dd8f511f02043439f4859857621cc1818fbd18ae211c0298ca51f4a21647c081611936010405093b702120a8c8028cc9869204ba151c6ef0dbe0a8c0e285112bd9326e1818fbd057621cc62b8ca51f4a3aec64d8457200933060d89038994b014c12d82bb288a1a4c0228f470426572419f82831d765894ba781591ea20b1c7944859857621cc1818fbd1f4a216475d8927924e401464dc2912eb5249e0de903890b306e449388592009315e81a869301e2039407580ef1fa23b6475d8f810372572449390051f4a2166141975a86070c1481a825127960c0c07880e51fa20b4c76c4305896e0c12181c3031ca60e3c794815918ae0dcc01d93fd10ae5d82181c25127960adc64d885910ae225c41f83031fa20b4c76c80d30a4240cc712903c860709449e582b71ca61a3c34982471f4a40f4bb982130d7a0a0c39d83028577214c15d8c9b9936394a448c4611f010c1634783052069113606f93c885770aec811844d08963f42226c2bb20462244076844c91233ef412188910faa40f2448c2bb20463ef4027803b0d1e224441084b72f6640f2448c161089b11347c0430589865d7481b87d92f650aee7de82bb1f7a22442318fd10486329481a80f1060a32ee347873b207a1f5435e4ca58d1e2cc69ac903c85770aec7e88b312079326e1c783732ec23ca262bc04f009a3ef41c78f2896631a3c3ea975895473a348194a758f0a1dbc14e836b2e9929c63db893d8d1e5d6249dc4b725a25d72494c1b92009249e37786df1c6657b2445c25d0eaa1b0239fc161025d1c9695e828301711a86076869f95460bf22c3c0e101da3b4a228c2531bf110b61e88e5288031e143ce842d080210fc3478bb31a021c8466487f088030dcc5158e5326e6015c200858708a211247d04587880211447d144018dce1bc43c2843308022cc41744451967e08045d8442d8de210843c2932306e6394c9b98b3f17621a7c5ba43278c5e360a165c03b27fd0b1607681d4847b0b2c1628587183608f4210832708a22e2c5dc8927085a1a845aa869f84021a7a351cc27100e3092350c4510596108411e82c50b0e2ee4493842d0de21b7c18493a08b0f0b2c21086f10f0a4c8a216c6e70de21a3c9ab974d05c908f635183270596108437895190e4a1a84677873f0d461a3c3498451047a1bc416584212a320b142c3837906f63c7402a86a1085a3ee239fc7850ede0d8ca3246a1858a0b2c2118bb88b0f1c940ff86f105961084a8c868f0d261144351823d064e0b147da933b0d42161c95e46a18d461a3c16582c50d26114411e83270d421a3c22886a30d2608f41938fb51a06343a392c3270f0a1dbc39246a38596) (q (ReplayFast.packedGroup 6 0x3d541ff8137058a38cc1b78f05204a0d241f38b748d4b1a4cae48fa9002611f437786df2de23c14bad82831b6a033209bc0ef1c6e3cb42c3905704ba360c029804101424edc06e87830f0a049c352885110ca076409b81c10122135cb8a46a581de38dc2c38d8300a6010405093b702121cfc7e0806702820e04352444b81de38dc00986930b0e57247d48d830e7e3f04029804101424edc084847d0546019c438887710963324796965d1ce20df4812844b1fe133268068041058a33247824e7180ce0e04b2e4e378b0e038465d8e371dc5326e033806b193539be1a48ce29cbb1a3c34898349c6f0284a0385869c670b5c06a4cbb89aa32ea64dcc9b0285128623584a0910322040a04c9b90ae23442504587993657f42c342a58d1e0a926a3c0ed03bd315e07380a72b625f6261dc10d2f11234e25d93fc8d4b409416b973481a7648c09a4013802662040098c5701a508e634997332b9251c2069cd470d4a01b4034823f0472004c0698e7118761a4cb9b8f151c663d1c109833f0506234c76596252f8d38ce0368069187651c47298373071e4f0479d4d478d4a08e400980d31ce230ecb9c960128e206ac729838f2e6e351a352c6a520c538c69c983c51a913896c0788209b1b3854652971c8d4b004c34786a51876004c0698e7120ae03bcb9b81691d32412402888d31d9600e4b5748d38026034c348973a8473004c069869104723634b9d8eca853b04344134239847e1a3c3498fff049609141248fe11f923ec402b82390e7e085414e8a7505a206ac4694d8d9c4a30ec6c6801301a639c474c8c3b01ce00e400996012ffa4122716c0511e01389661d801301a639c4b9b4d018d1e340448a4e07848e092c7d897391ffd371612f94029a033a4c36042c580aa0b122a1c4c30a8650dc2e840d380261a44bd580d299bb09047d9489583be225417e40d3802633740694c9b81da039c75744c582d2056c79840d39876381c6c180131936371474c97151dc6418c7d8804b02d200f40eb886510d220e44128d85056e5c3406984c51a013856028804f1f7d30d661a90429c0f004c37786df0d221254afe85169bcb373c5f24dc58dde1a4c34882132a2a12526c6c1691b17059c7fa4d85847e4f2ca384d8381de5daa6b2cc1105fe34626a3cf6520ae3cecc808cd3a0c65e0c8244c3b99a630ec8344c9b811e5c3261dcc9b0026334c34981bb036e06f4b86808f08ce119463182151fc23b2c7ff90211f620a3c61d8f1499a7315c0094c9b9936004a445c68f111530ee37887850dbe1dbc0ff834706da0abc6698c3a9a7b0cfc9c94d0f9efa3d9c39f8f6b02123ba43c187851e32049c1c081ad2cba3de44228cc89a07097c9ba4d01a0ae14848244cfb82b2338a67ac37d2cc933be31799a299bb1334b864cc19106210265dc68f0eae5232652c38f1ca5326e7ca8c578d225eaa61ad05b0b223cca598ccfb081230d2551c28b2b9524a670a9450924f4114493858d0b1e3caa493d0410b263cc2392c16f2b4d080e02a811d0a390446b0380b8802740e408880131dfe06dc7c0820302d219cc81b420380263bfc0db8f8103823aec0d58f510386249c802411180263bfc3478111154616245989037125205b408a85ad2066014425e90390356070c0db81c11ea240147c08ebb02d200e407382032ea2053441888ff104a051432a90350e4a3fb4b9c838f26b251c2627c7770f06015402c85b696632a8c08885a312512a8e0098eff310a24a6794903900263bfc0d581b71ea224a47c04a7180a655c2528c15b02265bda1fbc85107ed24a60ad80131dfe070c0e090051d76249e0738203289a5d42450c4d30bc922463ac96468e130afcb9244b189a65d2a223c17907b7134c2f542c5822a4eda15dc1152f350a963a986bc822340e408880131dfe0a9426981790bda1f4c81e42a5854a40ec0098eff206e194415d42a580263bfc16290370356070c0db81c11ea240147c08ebb02d20a92181c05314a10b1e3478691189d0b1608880131dfe1ddc3c184d302f217946c082bb00263bfc0e08ebb02f2134c2f2858903563d442f680430f0a1dbc073945d1e5204549c994ab0386379480283db1fda0da40b382552e460a3c7e84111822240d481d80131dfe194c15d411180263bfc08882bb836e3e02088d03500263bfc07781111ea20aec0b38fed2e723e940e181c103b2401475d886705225114ba742bb82223d440098eff038607048028ebb054b5c8c101c28305220a3c7d292bd1fa105162e88dbd0ba9044600981ab1dfd004e00982bb1fda04a412582491fa229d47d24013822240d415d8fed02c6004c794810b04063aec152812f1096051443b80f118ae3f447de82d114550a9615d8fed0d260cfc1a383451f4a401415282168407004c794810b022240d415d8fed02c603ac0a2812f067e0c0a0a2c10b009a40d415d8fed02c600ec3478691108a212c42893fd096e5d7425d9033096216240a2837306fa224c7de4013822240d415d8fed02c600ec02a82c5088e212c44882c71db2012c41088730e123e941a3979f025e3d4408480130406147475d82911982401228ec6930d22010428e470985763fb40b18447109604a43c2876f0e120cfc1b5812f021a33047a842c7888e212c02a82bb1fda058c4508fa5008a0b1c7a8810d025e0cfc38448a1888e) (ReplayFast.packedGroup 6 0xb8620383f085bf0c24c7442db8dfe4f42154c62331ca018404889b12f8218d44cd423b86560f141ad423180060caccdf41eb86462842030c62331ca0184be040f380ae014c37b86eb05d901860308063935a18dc4cf406180b2015431187b50b7615b402ec99f0c6a26d202dc04f2c9e45cc0f5805b0e22017202dd64f046203cc8d0804f22e601840f5806326e645ac02d908309ea27bc146917b0e9a46aa079c1eb00c61d2c8d54063809e45cc02e964e80c307ac02791732c9e1c4c02ec05d2355016e02d804b2e6a434202ec25309961a9c360405b80b6018c841405b80ba0a0c02d823b06e6012c868804f22e60b4c8bd800700c20a348b596dd067e0d5c1b191852cca4432031c2e100b5017602d81eb0096434402e908301e6028415482fd0199017602590d1009e45cc169917b056e001403096a280b7013c8b9804b21a20b4c8bd82b7000a01848c682df00b65a8c841405b85b64594027917300964344169917b05be0adc0f5805b00ba017c03182fd2bda0a9c0d9916b221a0d2443a42fd809e45cc11d823331ca07ac0288715141e375450142db809e45cc02590d105a645ec16d82df809e45cc141828b26e645aa16dc04b21a2013c8b982d322f60adc02e805f00c21a7a11dc04b21a2013c8b982df23260b4c8bd82b700b6001c002805d00be018c030823b26ae45ac16d82830b1e463415582fd10ea223c1a4885d221a069c8a983e70311163e20e82db809e45cc11d935722d6012c86882d322f60b6c146828b21064634170c1c5234d0b6e11d804b21a2013c8b982df03d61b74b278a0305b6283c3fe87ad26be46aa16dc04f00a2375211dc04f22e6163cb274231afc2465a0f5c04b21a2013c8b9964f1e723cdc0f582db05c21be4bce91aa83d707ac043804f22e6593c118823b0b1f1a9c8d54231809643440f580870112013c8b9964f1e7208c4025952321a108c611882370d5202b605680da83d7012c868804f22e6593c79c858f0cc5002602d800b0012001c002805d069207acb0e466381aa00b401580ab015a1aa4c9c84ae8b1f012c868804f22e63ce479b94b301ad1266b39960b2f3d11861d7955085af18d465f42b58e361c143c8893512e659d496389232d5902de383969280cf04dc05b80671e3206ec7994067816e04dc03381b303823e32033c0b7026e019c0d181af1f19019e05b81370f061e14093844b00ce3b3c07280e30cc63e12033c7830f0a049c15a80b700ce1a4c0be81bb03720b5c07280e3209e19f426985e50b123f6cae48f0d202e39bc7d642d78376112c77042b5816e118416b858f03763b8405b846105ae12642c787830dde06ec30a80e5209e416c05b80b508b60b1c65d8f0d2092042c15a458f826e019c0098f891dd23b3c2bf810b01ca04c47c2884508b60b1c4288587af423e0a24cc13703463b3c072858f1f090b5e34980b72b9204dc03380dd0f061e1422581270346539c16b8d0e88c31e0c05b80b5026e1e142308f6f1f123ba407180f102163b3c7c28e5d0896116c7c1812703260ad62c882b488c302dc37787830f0a06ec0d18615024e112c24c85871dbe164423045878b1203940718fd51fb20b1c2c88fd28933126423080e31fb511867698edb08c25d2224cc783016e02d43bb84990b6e3f6c0718ecd02163b7c07882b488970104349869114e10ad603380130afe58dc71f8e3b0e0e1f8c9d99934816f04dc033801308fa1bc436f844b01d20ad42c3845b058e1a947e98f6f1e3e3f642c88fdb036e06f47788c770562042cb1b80b718d91a962c38cbb026e119c7ca445b8eee1e0c22d85b68cdb3f241be8ffe8b0f161c22542b588960ad42c3c0eb026e3e1407484671fa90ad62c380dd09a619b42ae8807056919b62698587089603a409b80dd1ede1d642ae4587889604dc2c3866d0cfa19c47c6466d81d604dc33f8f848b0f112c07581370eee1e0c2c385b70b6a39743378f848b0f112c2c380e9026e1a04331cf6f0b1f32ec7ca45878c9a112c06f80eb026e004c23e86ef0dbe14547c28f2d1dba412c827866320a601ac06e8587298e3d522c3c58f0026044c47d8bf5090e2efa230c2c708b7131cb8c444b826e3a9c225845b1d7a1a3c34884b5002611f422d8ebd08c23b1cb858da71d423a8c2c4810b00ce5842230c45b1d7a1ddc3c1868f0d22188c23085b5099212ba230c68f0d225fa4765445b9d46004c3bb8783093211ac2c38ea10216116c31185930b76118433686a51d3e149464d46a581ba531a336c5930c46004c23587770f061e143b78a8519362fcc3138bf088c3164c750810b002611ac09b8ea708fa326c28f8ebf0cfa369cb09445b8b0e3a8c3528e9f0cda3afc0788eaf0e7e3ab4750810b026e3a9c034846108b629d4758976d19e919b676381371d4e1a9474f80530b0e019c06e86e70efa1b7c336985d01ae036400c887109e22284269855d1006646c32348a19d463a84085801308fa369cb1b48718cda610426a8eca8d4b161c75186a51d8a04dc75380e31d5e3a8403381bd1d6a338c19f83492e9a3aaa352c0e51d7e3b1c09b8ea70cda16242c88ec302fa22822c3c1371d4e112e0db8ec4826f039c2c381372e8232ec76542a3afe2252a09bc58701de0374009847d0de21e14349876f0082572471b8d8305463ea402980a10e7e40347e0844b0d4a))) (q (ReplayFast.packedGroup 6 0x643c8801f0d0e18ec1d8831f06b610fc519457b90da0fa400c948712c6243c3c8801f0d0e18ecc4487bd319e15ec4a3831f0d520d6c3c68a47147a288451f950b146d1aa603f808107c2000c354457b8086011c2bd8579225a116489b463ba64a102c1d7832133190fa600f801910da1e4403f804701020fa431d8963121e1b541f08ad514ce290c1d7840b0f7a0d3644c83af06425a741a6857f1fd51b561f4886d2ad61d3456a463baade007a1f4c86d0032020403f807d0106018416f895d262e361c55d42df803e1c343f28403304a08c436a401f90da006403f807d0102020c00f89f528f20b7c1f48adb08062a0438d86ff076259d40308a5c803f007c1f48982803f21b400c801f08060b7c4f583b113c608c44f3401f8082011400f89eb04de51e41848a8d055e12b438a896514f264b4545401f803221b43c883b1003e279ca3c82df14da10642568a2d12ca258c1918a671246338200fc01910da1e4403f807d0102020c030863b003e139638d86ff0bc5007e020804509ca09bca3c8309003e2a9a272c01910da1e44a8e8041008e27b44fb8a0509d21c4440585151b9a36f4272463b810201fc03e808300c20064436870b2cea1c6c393863a90db01040228ae110da2824137947905be0c246118403055e1bfc38a8aa9163e2c8a436c01900fe01f4040808310e221b40308a6f0f3a32f4547887528262c2243ac08100fe01f4041886d00c229bc57080190f3a542c561487188161024526956b151d21b63868ae1003221b4537879d2a3a2c24438840b08122934cb18a8e90e300643ce85e30e4e2b0a436c70d003210dc43687e512ca25744919317281a2cb411987b3325629347348b2290db100c20582311499211621b82330f6623ccc9589f51cd228e2391c0430082011c83e914322811b5699287e5081228ca354c41b337d0d2e1d7832106951a9650081eb148d18ee560947913e517f63178d868b1f18bc39385e2885f0a3c91743e988220b7a00dd1c10692479a00cc0191002006a131c6ff1911073e37f84428037006c5278b25039e07ae386840b0fca25944918e68839f0074506401f8e2a0aba00ec41d05bd006ea3b8019810201fc03e8083003a00642c7806115ca2cdc54880430082006c00f8231149e101c131896710360fa40f581ce87d3010c02081c683d7074c33c8b171b7a196200fc4030036020403f807d0106007400c858f00c20dcc5728b3715220adc021845903d6007c131896512ce221c40d83e91df6202c13399eb0e1a2c5c2f68dbd0cb2377c21788b910ca07540b0857d82ce44ba1f4c40308b2007c131895d27c6117c040807f00fa020c030880d32a2187c30d8aad262a2c32131d325095a3bec599401f949e0cac508401b80322cdc00e8a910b1e060c00f84370036202c59986ff095a25944ae892d12424d3c1f4845908ba098c1fa81eb863e07aa131c041008a098c36a82673132283459782af325e1b74a3f43e9803608c416f8a4f2a6a283200fc019166e2b946de807f010617b400e8a910b1e010c023801b0afa11640d8929d07d217f400f457d808601040228231247e42bc89c82df149e28341a3828d251a118c93843e98086451a00fca4f008a0d1c925401b880608c416f8a4f080a283200cc01d07d2060c00f8a8115620064c728a5d064a2014567880315b61a9438e85372b2212b200ccab115c201fc03e8041008e020c00c863b0c7e180c30585ed159e2b24bc685c30a362a6429792fc8033006c00c819e803f274c1f4801d00fe01f400d8019003e0204041857d033e2634cea932700c226ac4e285c113361c8c2b1849f11ed15f64e9801d06e626440c2898c87d30fa44e944438c5631a21f4c803003a268c03f80830d522a340c28a6d088620142f68dcd1b7a06145368043008e020404186c7164258c43438b290f2650948a592e923764b744a8857d07d22512354c9a31c221aa44b18c2e8e97157428d46a99346243c36086a90e951d36533818515151d2e2e294250f1e1e5caa18a590c4650f2360c79328491aa6040807f00fa020c03085c5287a2af436396308d4b01040228403081221b44fa45fd86560d6a00ec01d0bf91a7e382870d13fd0076acc807f010655ac00e8623281e104c0cc8183100620142f6869f0c4255744d1808100fe0f84ac188ab147e2c244fb84411b7a102c946469f8826503c03e804300820744a6398288883298c51f83af1611007639b844104f201fc03e808101065934653801d05c917f6acc8b3715ca01fc02180450102020c539956b07c2293c1d785fd15ee17a42e09235225e0d24209928c8bfb29cc59b8ae52ad6293c1d7808100fe0f840218041008e020c20985fd253a07440f385ec8bfb2b94a078199161a060c59b956b14e6293c1d786a506421e5c34f85fd12a219846e146a580fe006c0a6469f80fe020c20995170ef61e1c2da86638ce617b22c7ca7315ca2cdc0c28a908223025406f811127910aa61548afb0c5e2ad2170ca370c6a28fa154c6290c6a2ae2030c0610122188cc72835f05520b84be0436398924cda1abcdbd2ba50b8606b899b0c5e26e431b89ab325218bc4dc863713565a944ca870b132263440c183130dee1bac37782fd1316101c17087e508422594174892105de0c4463889cc85c30c8c38582e085fb1ed4001832b0901) (q (ReplayFast.packedGroup 6 0x12fca7a4019808a273437f899b0032201440087e312ca2484723804080c3108cc484047a9ca623a022c803003300644ec40419b9a2c5200ec3232bed006600c898700c2010400e84150461007600e80451316624c4df404585c201041a689828083018400e86ff06b60edc11d804105ae27aa020c01d05c21c6c20e87150dfe01040228047055663b417785150a5a60dc6174401880e522a1dbc01900c20edc11d8a12876f006400e8a17302a259449082e106b6277c38a86ff0e3601040228047076e0bbc3a0852d0a2a1074c7643b7883a63a21adc019130e018400e9415047628ccc498a8a80c301841db8401282a0d6c5294401876e018400c8a17051228521dbc06105c2006402383b7143a285c50a89df064a1e742128cc31c56287a1dbc061003a1bfc1ad8a5314ba109ca459891080628b400199bf28ee299c18f8c8f14dd0d6e6ca801c80c300644c382e1069a0184200835b003a0b841a6806108021c6c20583b71459100600e871b0032277c4f383b7885261f21adc01d299e257498b93d3145a624c533434d80820114139841124e50b864ca801d1346266c48d89be80871e6c02142d793c6522a100c79b0c5a178a040c72d0d6901fe204896a803b00744d140438c5a1fba00ec01d139a201c021407d8826567a021c98d0476006403e80430f22289c526807f155252d44ae934f003e2a3cc138a0907d22c8a03fcac316460b5c2008b0880fb25bc9978819296a01f411d8019143228d400f932514f2609c4f6407d92ea206c4b788190476010402280470e221f9c201948f2b3e250c37b85150a5a1534ab78dcf1412171474589f280872634023807d00fe1ca43f789951336542c3178043136101fe00c8047144e286450d950b0bfa010c50f407d803201f4cd687f10e4e286a03ec019130e52d44ae93e3084e264499584132b6a66d44d840439636373a00fc4272b2d007600c801d144a4f4c4b788192a4a2c8200ec0190f3a00744038a270762285c00c8a2706e601fc0208045008e02044a089df00c20f84509932508160ebc4b1834d2abd0076403801f00864f4c4b78819296a25d440d8041008e007451a8a4d09d21c4458d85151b9e36f451b852d1d150076ab7801c80874f4c4b78819296a1e741b9807f008e020419f9325100e0f840218aa91c562822021c971121e010c02383af0f7a16f46de861b2539007e00c8041008a007c03e88070402287c51f8b0927a60ec44b78a891032250499289f684031e7400c950b14361e74a8e842919860c84170407d803e1e7400c8a25160e292c214832119850186001947a803f51dc00e870d00c21e7400c801f0806103c50b84293371007e001879d0032010c02299bf26820c7c50b8a890852330a00ec00300860104022801d0762007c9a089eb12862a3200fc419081e27aa00ec041008a308c50484191285006600f94770402268c00c807d003a0d6c4fb950b13e50d6e00e807d00321e743cc89e714020d6c00c88f30d3e51aa1adc0190f321e741008a63160623cc4fb407d80fa080400f870d076e0d6c992895d27c6268c00c99b300fa10fc55c43b78402006451f93c5146d0d6e4048afa855324d4041d3a7185d01f600c80830c5201f4100801f100e2c1a041c07d0402268c1db870501062c1c6448ac08107201c00f407d80321934100807d0082011c041873b0e361bfc617896512ba24849f193170552157449a940d0fea4f643af842109e6146c00e8405088214dc55a835b157a17dcc4c84db0af31b9428a44f380fa020c39d864d0aba080400c82a9134630bc4b3881b0dfe011c31084f30e4614ec972857f0cad13ce10089a3153a322454a444180321bfc617896512421c3a202c2011346503cabd81832b02298a100c07d0082011c04184410e7610fc100861d0e95080600e89830032007ca3b9413088230bc21f89b900fa020c39d855f12ca221c37f871b008a011c100898b132a2644202853b04ce0a5c9238fa709e61b6a220c01f100e273221fc809003d0fa62438036876f007c4038b208403007ca3b898b040226fa1adc01913e629f40308a5885bf447c8a2865522910a263ce8db080c310942048a28806f4c94a309328803f0064436801f07d200dc0308a5d07622a04ab596831471018601b83e9003201fc03e80810106018416f896512ba248c98b940d108a2b5a01bc01910da020403f807d010600dc030879105be257498b87f30842258c487896512460fa46d28687003e0a0cc8987bb0f720eac2bc8947063e62d41ad86a4806f0fa400f870d003221b43c882b7006e0a244bd843f14a610241338e2912ca258c4ae8923110e243c98b8cd9076e15ec52a844114da1c6c3dc87bb2be605ac62c457b8d0e165c52c4441808e296416b85fd14c62c6c6e643b799b2243c133879106460804a4e83b719c237bca61443f85120fa400f956b03d628b2144c3e90d0e007c00c886d0f2218ec4c58289080621b400c83b107d21e44001956b337e0c7c21f8d13151910fe4368019076229f400c886d07d20ec416b8a890802385c53c44018082011c274861d2f150a2602180450af60eaca3a886d00321e441f48687290e258c2bd843f128e15944b2892319c2007c31d83b10e1a0a0c5198a4b088209e4398843306220b94200931b146a121c4708289146d10fe43683ab07d2) (ReplayFast.packedGroup 6 0x34bc3128d28963f42c4217c42f05160a44852442f885e426a58dc089011e0c7258bd23d051a42b2194c3290c5a18a45f84b15975e2e9429d8bb4961b2dcc2148b5695b730ac2148c4295af2b5c56d4b09961236fc6bf842319d12c265848cb70852350a584c427084a32b2583c42516e12c0e213842317452bee57b8bdf182618ac5fe4af7adf218bc3168bd095cb19c471349299c3624a24dec9bd0c522f4a570c08f01161792494c929065239e216ec2dd294a1be256dcc4b084630c256bc427084a30a256ac4070a652b3e91d9289068e44d2564c42719192b0e19782129583092cb574a5589da295234bc8cb121e1a5c3dd81ff07560da23ded13d068e490a3b4d2c1228a0d24924443d875e1e5c3de42ed86461da2054c73504f210f411995af318202a41764abd84b2097c1b64abb8e0214ec6724ab988364cd255ac15b03a92ac6390871b19e12ab6089815b07ce50040ea4aa9851a5d42553c4d1153b11cc2494187830e10942148ca0953304347174a95907a0da419782349523042cbb14a8f81d65f621f7c40707dd1b4e36986d1331529e6bed84f52c95062e089818a9497066452549cd80ae07c45124881881e273243fc62914f21fcc3fa890d2b4920f61958368819f00ec0b080ed1029003e121887f107a033c006800f11012a360bc97dc95170dec0a34a8981be512c2264a81884e56ea53fc25506d129f613d8a3e94f325d44b386292b4527a626398408bf727a42fd8805181917ee31185fa94e705acbcb4a7189be5b14a5a49e98c4627a42fd862717b129be09483ab06d5298e12699309463029406649e98c4e18a45ef49e185e6634a44dc039007e42d21a7c039007a00fc01d912720f2143c89242978806104c20d841d052e278444d89e8852f00e401e870d069e0a5c518434fa64a258c44c834f14c629fa44dc89b14c529b637f93cd29090a5e13382970fd1076e0ed8682869f00f401d834e852f222414b4a6782326332531c03d0076101ccd2434f91d62264c908767069d23b62b2992111da236401c803f0e1656b24d5c2bf135529761be95be858b03a4121945710b1006600c82c48d8700643614a59803238622a8c0190aa11ae600c86b894ab00646224a5380323352527c0191969293600c8dae94970064c5d438580320e12523c01932f50b6600c82d894870064c6c4a3f8032641a4dbc019136d28f600c957694730064c354a37803252ba51ac019315928ce00c9916945b0064c654a29803252a2513c01926a5289600c98aa943f0064c504a1d8032627a50dc0192881286600c987a942f0064c224a15803250c2509c0192a09284600c96d6941f0064b734a0d80324d42504c0192d61281600c94c494030064a5549ff803251ba4fbc019277927d600c942293e7006488a49ef803250ba273c01909cd27b600c93b692c300644b04035803200d2048c019012127ae851927b09ea49da4f3c28f051642624f1cce70959277e39b8733046d276600c84d32841274e3268dca8fa31e9c3e848d380a2234a4e6c32d1be527163c38d7092a700f44a943298c9a0ca24e0c2ff1abd10fe298843e937f135468049bd8fd633ba23ac6eb08e9236e3498d5c8e0f1c1c46d49b98c5a546a020c159008126c60869762894312e42504009852200224d5c0e12f09027e3d7809e93471c6c6654337866e56521e4c0030791266e0019548932f000cb554995800659fa1b4c00306d10dbe001836e86d7000c1b5478d80061e3202dc04d00b518fe31f8d969323000cb88498d862e1044c4e498b80065b2a4c3c00329d1260e015996c92f71b8cce7496b807e5ed24acc01909ae0974a214041821604ba008c4f530b220c405d8005002201024a0c6a72961246e001837091a703bc46948fb89ea15321f7c819265e0c8cb3c86cf07dd23de3fb94b48c1300640cc8609317512460cc895888871ec4c9e405d93ba26f4013807b133e270402e8997092214bc4d3848725c901764e0899f137a017438288f7139e0c9c4e488fb135a110c4d348fb89d2016402b802700f201ecc30956d0dba571247bc05d09d2009c03d87112b8922ee2c892f49173016402a856d30a50176323805d117122ae8ce85212341017602e88ab133d22e63238b19161e2b1c31388ab80b2014c6d448a1985e4e9ca42449987261e220f4c1e909310db6001836c9123168caa6488fa892051243ac8751b7a30442df8bfa90eb2f945f085c317d921c6001939290db21b485d84bd216d21b625d84c32171211600c938927d91d36147885887bb00641ee40aba94a036406b855d0aae02ac398983e8e9733bccd1862718111d0600c94968e4700e471246d581c230ea22bc16301ce115c9c143b982c60d1c1dc46b584ae0d44b8886c72f661cb452d46a984ae0d74b669656885700e406f881487a70f4caf74141828222ec21546a58112021c362469f873e564c1d1463b8c6e2fc22bdc4d3112102fe14880be8a9b039cbec4527897e4b8a279c03b007241da26dc6fd0f2a170c6b944418e3a2484c7e443f89ba1c7429343c1848a0df41e097d3028d10662608488880b057c0ae92aa876f304c5cc8425175d0cc6001833106dd0d6e0af8142869b0aac15881f304290b86227953085af47b486b852123d508ee00c805528bd08c61bd9760808b00b42758d4b2e061462020c03f09ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c82842cb85960dd43ba877f0fbe19343ee89290b7605cc1c984a52c364162252c3750eea1dfc3ef864d0fba0b2c49485bb072600543298173094913ce278862085970e4c1ba80150fba19347c99067059641b41ddc7550fa62032165d0551fbe0b2c7fe839b8fae5382165d0470976014407787df0496059c31084f105963c4c0d581c11ec61c8c76442cb82ce092c07782ca87270dd426b801520da3e5c329905886eb00543bf87750c9a16c472f8f9320aa19548304015802a1f7c3ee864d125200541cd864d07760e4c1ba906109e2419c0d281b7037606f47b18f131d92578408680eb012e02ec41888492ec611947fe43bba0ce1f7c37986e10c4206ec28a439382fa5f7200ac01508be0e4c80e43758fbe19343108870802b00540d281a10346100c3c0846508ce0dac44b401588061d2c279877f0eea36041cd87df0fba1e0437a87e10c9a0054233876d08aa11941b58375101a1edc1dd864f106a3d6c7af8f491dce169431083451ea64f9428f8b30906b1edc3f088a3106a3bf478583e70b4a213478148a38fc23fa47fb83e70b4a3fbc426c51f174d20d61a289b102c6213445483c3047e078c04843bb9fbe3ff47b18f13068a092c4d881632fe90dd63c08015080619343bf87751b0213cc233876d08ca0dac22a87dd0dea1ba437087e1100e1d6c41a80fb2f462c9411f825907420ab48d183751ffa3d8c789902f1f5e0eec54c43758fbe1f84314862f06e920d63c0840306d61f7c3ee86f50dc21f8415891a3137a20d21bac3751c4520d67648fdf1ffa3d8c789902f051e0d140b1840c802b1d2c1cd81d30c9a0054233883490e3419c327905c906b13cc3bf87751b021db46a4846508061e043ba83a1022a04f40f18369049a02423b6c7dd0eea1ba4370876d106a1d6c40684650bbe1f6a41ac77f0eea135c26585b08e97119c438864d0e96100c0dd81b70efe1dd42da85bb09e61f7c3ee87810dea1b843f082b108aa11941b58835234620344de87b7205e3ce47648fdf1ffa3c4c1bd88a290e321c43a5877f0eea16d42dd84f308aa11940f18a53047e3cd47878ffb205a22fe1a28a78912f100c3ef87dd0dea1b843f082b1234626f483348718e961dfc3ba85b50b7613cc1cd86f30dc21f8432681a10366145c22a8835162a3d7c1f3902c906b132432688070bd91d2e1cd874b08be40623a5c77f0eea16ec2c481b7037606f40d28ef91e4e3adc7a781590216025c0a18853288a5f6c547984d200d13ce3bf877502de05f42da43bb86f60de479c8fc702de2c921cdd05507271f7c3ee82c58c9a26f43a58bde802b13cc1628455002a3e341dd4015858a193400a8115035621c41cd98850b3a35241c9814d950a188200ac64d058a13cc0a681c110e204541cd852d310a352400a85a78dbe1bbc28a414d822a21c41cd816d31022a3400a814c89e70b1422a816d0c9a14b437086f30fbe3e3c31081c10a2a133c252c5ed09431f4c7cb439b8736619a1ddcd49073613ccc4243559f26193c7c542c588aa169c0e082c4860f1484bd4884309410b16229835508aa169c0d581151a9260441cb8307244242548eb91e3236247cc261804f02d6070c162828f23fd0c1e6a4839706e60454c08816d26fe62142c4852d08aa5cbc2d381ab10e2193c7c591df212247548d791ef18d203a412181c32426485c8fd851f27261d34147833f106220d445288bf112e0eec25295d3060d169e90f864f24490d5622a835489e74e4c001801486ab329c01c803f0c9a13cc65a83552122070490f4355822a00fc009803d151a169c2ce98cd000632dc0e08f8f06aa471a65bc003007e004c01c803d1d520d548444cb5a41a07048464cad80060d561aa878889e7329c01d911b223a00fc01d9117099e32dc2794ca78076193c6538455195a32d488e4cb78a1e125a65ac4f3007e00ec88b850f2d1e4482656c03f002600e40b68cad1d5242544388d4907265e42656c16d002635241c981c1244a3e3c4389790994f115408a8031007e00ec279911d2e76445a650c29f31bd326e027804b21a5323e028804f23a5322e6458c8f0486495a647d26d191709141259250990b0d141a4923298f3059c73d4c6d84925fda45bc2d3046b093c11a440db24a0f9c42688b7081929e60ac837b1ba608c251bc333146d274e2b289d28e570cec4e24499971e10a45ae400f857a003a00ac59d093100369b0857f001a005453c4011897e0042369c6d33361179e386826509c21cac2f386db12ca55ba2f3c7632d85157e266855e8b2f18bc393870b0812099c2f387e90eba165c4b2474180061a3c3d9968a82f705ec081874080ff099c03f4c69ace205340a783930b5d316625d97c4842307cc1084c5382ca05a40b59112989700ecb9f4c4981fe1334bef475789aa58122acc1050eae13542ac4c4585a660ea273c1f105aa015c26893731cb2139cbdc4c4382165c7a61dd6712625174e2c8810b0ba530c60be85e4952b5a141298a949857022c6f34adb805e00a41404ad795ae2b6a614cc290c5218b463c4c29991618946424b378f3a1e643cd8d6a95b72b6c6294b3381ee0242597d07f214e0d1c84d4b2d884e2d82594c05500ae0e7a592c05704a6024258bd34b192d07d60fa8216937b19344de49e793ce2c5a591cb230c5218b46914b239a5618cc6924b219a6e) (ReplayFast.packedGroup 6 0x29e2751c16702b6461274fc05b1ae6601c9764e9981de038487f4e9581da03848774e8d82ce056c8c14ce989e6440c94290c3255e48940b38ce89d17038407390729cfb44ec8988343224d38460b0913099eb4484a4491f48a73448490e803b1c2214e467a4e7b8dfa1c0c5a64e7997162cec5ba941516ad38fe71f92ee92db106c53342dd85ba25b2738cbdd2ba62f62737d2bb09ea42ca62cc51f18b1215628381d089e713cc42a4e5f8ce2155271fc52521f9330e50b836e8aef004cb578cc3097240fa239c4730aed380e7018ece89e703b4279491f8dba4c72430c861123d17ae03d80770bd538ee12593fe819b057471140a38146033271bc6030c4138ce56181c10b4d001e0ea8869114a21ac1e19133253e25dc00398069c5f21c4aab8cf1a3ca33c2275c4eb0165389e026919a95871b7c377851093eb1b7c377851886cf0d9c1b5457987f627d42bc83fc86cf2b0c1b34d138f0a1e0c6894e25942e0daa6d9c801100a16e26bfc1151b652f564de8d7f0a622f52711c37d001d16b602685ac9c37133cbdc4ccb811e332a70cc32f06d9385e028804d22b9332e04585e8953b133c54e49df83e2277a664ccc9199649b2708d1e523ea459c02694888a6b14d429f8bd49be7004c7808ef302ce25aa547c25d151d37be0b3938c85671b7c37882b29bd31b7c37882b0962b1b8caa746998dba1a62438c8711629379e26484b29bbf1bf4b5387b89a87350cc734dd39ba637a26eac4091879374e2cf964c912f225c8bb42a7854e60226e8c407167d37360b093fe9b9705846e54a99a24247148d68a9923d9372e0b391329b8737b49c380a69b6b10744ff84689b63486c86e8525242136be37f8da5ad6a12b214ec1610539365e0b397cc9ad70144027804b21c9336620e8cd89a4700ac6914d37807600fc01c907a99ab0854b158cd4870f0e1c3c486f11a6d22fe45f8d6a8a4f149c97984b925cd16b602885ac99df446490191ed238a457c8d6824b19dd2c5658a910902ba444a6c1c1d5061a219ca22874a867b0dcc19e83809aff26f45e14d058e76673429b8d049a87135c36398550116350a664cccb199135ce0ad8167230d35c639d868f0d7a3e5245fc0ed117d35ae45f80f101d2423a6afc03b007a00e483c4d5d805a63826a1c4c9297934de17493ca8a4f12ec293438187024a4c8c7837d24b50e061c0917f06f245ba1c0c37b0702494a695c37b07024952694c37b07024732692c37b14a1348e017819e8fdb1b943f64d13824e27b2687c69128f9006e0d681a700353406077804d02b6601ca344cb5809a32d2661c03f01de330a65bc04d196d2186076886099f70de48aa491f903a218200dc01b123d2256076889490e30584438430d82b60c340ea4cf58a7e14d46e84cf1a24247d48b391cb2366482c677c37b15312076078881c9997091c1258ccb247133a604a9383125e219c17997089993332c6644ce789764852671d84f006933660fa821719ab1a4c3c44ccb86e2322a664c2492461330e25f96ae997b00fc9ff483584920d1c41a4cb780a2013c8b64cb5809e012c8654cb190e6081a653c057049e024200dc01b068a0d1c8e1491f923e444c1a1911098d31624a80413581c204d2621c03b2e7915f6629857c96670254bd64b21848a5e5a58ac16302c205648ab4a8f80a62cca1afc35f019929760f1855c918f2c1c65848bf917e039c07790a0917f422c07591dc90ab215486a80df2115228e45188c7117d26f629d85371775231e07580e520dd22fe84780df21b9228e07380ef01c241d244bd26b06f649d2438c16702b6442a430d5dd2bb243aa1bac4cd06e9215607380e120e1213626b85ea86eb03fc1ba4849849620d60b197bd0785207607190dc8eff12ec97b476d87ce2c523a5d08122d22aa48a8448980ae1222060c28d018116b602590ce89e7038c074906e8913285c01a81f106dd0eee1ec880c81a32074068437586be6032069c16101a50d5608e8150826b0584be581348597219c6f841318b5a0552005c161014e0a74425800b118e122200ac7df0c9a0b2c00a813106aa19443298375209a3c1c0e081ab099205e431085e51d823d5c27885890b4a1534797883102262154b8f435582620054165864d20aa3c4c32a906109920d54ba54131802a0b2c326813109e6415432a83bb20c113ce32686510ca641341ddc4c9073504c600a81311ffa194c7f94131802a193409883bb0ca60dd43a581c5036213ca3a5c1290fbe1f743c0900f06d60d1425244f38ca63b0407387df0c9a0dd47ab874b09e65f623a5c16128990eee09880150c9a415432a90610b720d563e9906c826300540b082cb0b120d5482a80ef0caa418483385a51e72042c098901d068a5f92098c10b02c207140d88ec91ec6025c0a1886110a6511442388fb151e51b409843558b121f7c32686510ca60dd482685a51e5e310c67d8853068a511480781c503623b047ab862101ce5ffa00ac2cb002a19347c383bb06a912965918b2087773e4c1dd8f1b0b4a397a1ddc3bb1f2e12863e9986c87770eec0bf81791eea3bac25085e11cbd12863ee86e90dc22034250875b094a33ecadf8a5d0b120dcc9af8f6c894b0cfc1a383451ed23dec20e96908943114c22e8f7f117e3dea1ddc4c90fba12842f6817f1eea092c7b883bb1f2d0e4e0b985ea86eb)) (q (ReplayFast.packedGroup 6 0x18a460247cb979214bc5ed474b98ce398c62d46e988061f9c4b3881b1b26398c6cf46e18cae1ba4370463d9d1e395464e874b299e060c4ae93e32cee18f4740474b9a7e371c64e826706460bd4a6746e9916a18a432b46e18c5e388236ec01308fa5d747ca90571d96600479d46a18a46147c86d400788ba001a2f9c6ff276212b22cdc6ff27d5049e2b684e9339102f637f98370959001e05e81b1000e049c22f873b0ede1a3c36f80bd310217cc7ca81372eba1164009803f0eee1bbc3c187850b36168c2cf971d1ae6106c66493fe8be71f4c35e459b950a13ae48c8620824f02f40d881268847108c2148b5a824f13ac00387850e7602f43c181c3024e166a275c0070892100c2d1841b083a1b9c3bb87fd0a5a13aa2cdc4d30de215744b68e508a9b4cf4226450189760a8a0fac6e10de61452003c73b03ea20342248d43000d0f0660882ff1bb10cf623584b909450b8e32981d6852f233425141f58fa6001a0a9d373083e0dc2003c00703ea1cec05e800702a620343108449036232ba0a9c0070e76203422487ad02a6168c0b987fd0dba1baccd0891882a71cec003880d02a6188c2248dd3080616f47388de50a6e195c48988190959054e00380bd038a1cec05e880d0f5a11243fe8dd308be116427885bd0b1259ac267974b03623794738853702a5001e05e81bd1002001a0a9c8bf02a644848d9915f211e0a5c4a5415390e222fc0a981d4852f50fcbec415390ca219c428944502a615348a8894b221d054e8439081006f044cb8f4007817a071417184030b7a140400386e10de61f7c00a862117ca2ffc28a86ff0fd2159423e9966800f02f417181c5117e070c3e587d70bc21edc003859d0b4a054c3e1962106e60a5c01b430d902e28e201bcc8b006e0c346478ce719e90c366e581d51b2e21ac46992a0806f322c90e8d972551001e28080bd08261074224841b05c6071445f81b103861f2c3eb87a70f6e162443883c10b361e2466c8a5d19920c34678800703aa21ac74f86531376302c5a59807006d0c3643888bf067a2a646c1830c87831e9c05e85890b7615b431084f10f0e0e8c20186ff0fd225944b1892d11320f0454e8d5f2cd6332435584eb043e1ba471743c190e222fc3db81ff2dba322c14b86a10dd217cc1e046e98a7e12ec1db92ce8d4349fc1c0921d171a2dcc7548e388a0302f417181c5117e070c2c485a30a023c5c7cb883f1e7914063eb80bd0386168c2cc84130892106c17181c503621f2c3d387b70b124ddc66c86470c3a14045ea833c8be7372c0ea93ff10ce01440278005288a02ec84e433d917e0cf444b81090e95140645f8e1719e10b8e05e81bd100202f40d881c30806106c224841d05c513ae73d87e912ca248c490870f18362e2c7348b54843f276c10f89c685c71cec2ef96450a5a1f5c72f855d2c6a3b0428085070c3a01d4664821905c6268c73d8da485c71f2c3eb85e1056e0b8c350859d0b4a11ec2f986e902966474b1080350dea13aa374c1530dd2535a350c64710e20b149438a7919d21a824d5cb910c5e2e8a4b6cec12c8613ac2aa40bd88be02f439d880d0892399c4b68de5135606a40d694c708b263fc45f85bd1ba6489c7388ebf0a6e2194969927b21fa42f441c82bf089926ae05e873b089225b4c7f89aa948f28fc1d149ab817a379439d880d083616f42c48dd308b2489c73891bf1d9214dc95292d324f6059c0ea8865107221444d58a4721fa63c48cf496d817a07d639d8dfe817b1f4c83480bd10020174224845f0f961f4c3eb87a718da1f7c240896d017a489c764856d1d7e219442881f5035a18442d18b0683eb106c50985e10bbe36d405e87a70392064c0fa4c6d8bc23ada583c589229e252c8d4401181d600424f1c71b13c5011606280448afb05842be40c181d20302395c3330e552a2e0b18c6c8847108c5834a4782b62a2a4f0c70313c128ce37f8e468857012c215463b8c6a18ea1dcc249077128761209608903b03b440e4a198482617a2bdc67b0af5277e12689de908b2ca44224133807604ca4c5c8cb19c11c8e20f8a1c8d771e4c4c546ad81ce1c8a0f6c41d03d914e638c86ba8a6b1ec45234513800628ca16cc7b105b107e637b8a1883eb07e42d188bf0f6e16240fa8bd5067a385c29c41f98ada1f7c3078a25314e1bac46d81f90d5a27120fac8bf0ada1f7c3d385df0f6e16242748da10a36144c2d18d0f03ea0dcc6af85351c2f3aec75e4535a3ea44848f28e17291214d490e4eb79002128432382c5261533a6927828d218d2706428894a817b177c39d85551d82590c4e08ecd0b4615b499c81a909e217842c487d70942112405e8eb693831cec4e085df2c863b0440086470fae33a4162c2c533453b366d08554878347d48b383c123b13b2607680ef24f5343e68784929c4f01447134deb88921ff2677d5330fd12976c6a96010ade16ea4e0c4d314b91d2e4388cef03aa21944338851288a5c7c3a54231982227046f540bda18a46a4882914f25624b8405e82309d8303e46fd46ad8d5a12ba75fcded03aa059c898430d861a365c8ba4ebd861a45f275dcea9061a461a75bd0a322f243b4894980b287e252a41fc94b10a221946f640bd90a6215ca22883f017a0bcc226418b813a062a758c37b06f245c2754c24b1b2d29e68f191f3223e48248b291c90496) (q (ReplayFast.packedGroup 6 0x2c68de9307234e02c497c405b808a1b6c63380850652016c1ee91bd244a440c8d3809d1d2a2ab202dc05b039a2c1c07f844f18921d5c91293072206212420292af25d6595474a883f32bd04ee0778a50826b195482e40c98eea1e041d140b182265e82057c7592dd101160428045015e1b6c6338b0701620ca4c4281d109ee032428185090a1a0f34406813b08d20c748a69225260e419c95792eb059e0d142bf8135220504ee0b883d106a902c65838c6709e2145c0d380b10a960f74497875908c6203449487b7080a041491291a7255e039c1bd891f1b2e0a44122924d2616499c26a813b2db924be63384f110920a3c4949225260e05a448f454b8162113c229840510920a3c614891f2449145e58381d1019224a43ab930a879b5b642a58171079a0d5218ecc2b063a0d5227bd3db023a10c4a56413b82762834048825518d902be02280850db6319c58389f3016202bc0ca83292ff64894983816901ce2c1c88184f7012a0a3c4978849056e1d6428b4849a50a4a0432891e0815f1b6c0228b0713e6074408b8085015d13de6149225260e440c0738169012a0bdeb9381d48163430c8608651212502be5838329033e419c05880af12da1552022c08509ee021417b80cb03a2212436d8453022e032c27882830652011409e8157244a247c86140458e2a5484022819e923f4e14ac448498196074408b93e727ca09d40cf42f785ee15523e0c3450afe212236dc0850c810bde0428645100e24a417b44f78c822c1a1eeca9d25bd0f4e27b8c2287770604612431d820a612c18e994b049e0f4a130c7c90f821e220fecb370fdd02160428c9083032e7c2128bb4829f10245dc409b84220b9a04cc09b01321b6a08dc0032d15021658f80850c9261ca042c08508c6021458f811b0c92561440696eb2cf502160c98b1f0236053c0e88649314e2894ac2880d010a05dc1dd813c810b1e1cb1a967b09aa1d5ca138085027a0da40f897ab123e55b20a7cb1f188e046cb8080c9034e1924ac2880d0f0e2ae40a796350431053e623814f09aa2b4c985414f98ce284cac28787101a2ae48d18a2503260f74b3d814f03025bb44fc98eb06e607f43168e7908162d1a0fecc67260e4a14957914d25d615fcbdf414f829e024459281fd08d2098422283a50f822032623d3e504e219245124b1f82361552068c0e101a1174e2bf85d2953b4b643289206918f231c5ad4187961a061c67b48b397c222cc5fd4a5b807243124f9c0ff014527360ae91608a2f2c6cb23411b9426046a13cc2790866607a17bc875260d046e648811b05ee145a105c20b06d1145e274982a85ef046c2a584e90fbe065c32498a718ce289428b896d05ee07ec67684932f16069c3a7c36f191d046e08d8c9086cb1be40528cec82370d940e687df0e9e316c38983170e8a27cc08d951f143d046e0e5813d02362a721b2c80706ca3242117c22f05cd18362058dd086cb296c0c987df06ca192456987590ea61d3c0e89657163e58e498443658a5a296c0cb81930fbe5b643248c5b15a6629c51287590e8a1d3c0e8813d142e0da44e681f312da1834a528a5505ce1e3c222874106ca0f3c4b7881918fa52d46234c7d92ea206c4b788190fc64cfc63e4c479bb6378435d8ddc94b7296c64840c7818e041a52dcc9d062e1c4c0cb81930fbe192462d8ad318ce289422787452a3e09c4b36936f055a0ac430681ff04ae5bec3c683e119aa131c52d878f188e0d941e7c7ef281a1c9c3948cc4879b0f3c1e68090993b324418b874508d21084389819703261f7c3c6864915a6319c512951f04e24dbc156860d03fe082466a878f188e1fcc1b2c365260d311e4b9896f12462064a5a98af188d32463248b06991f323c5ba840b167d323e2038409167531ee96c92d30caa481a623cd09080e3642192cc9118f631bc5a68c47192e158c3cd8687064a53aa639c32b0796563c3d499a686cb0d9472085c30b7e395a17bc27705ed1016746840522c531b6ca5836898cf4b148fe86512591317e96291fd0caa4afa583cc5f160e194432992fc98bf487c912864f2431316e0468e728e9f1d143a74b1384e200d2583d3030caa4c1a569caf717fa18ac5ef4a9d8c92184228bc4e90e261f7c51280cb04e2145a3a7c74f01fe28c254cc5bf25e925b63a2896c89ef13dc72a4a79984e2ee45d1818517dd29765b08b59030a2d6a51cc65325bd276e87f927d254e498c71191a0938f0d1c1468c328a2f145c3a286f8937718a42b286d2815703e4055496d8e9e1be245acd231aba047467148718e1a21c244bc4d709a61d6a438c2670d9920fe12592b28ecf134cc20474b802612e482446e989ea315a370cad31626121c550463d8c0622e22cbc56528cd0a26602862717b5049e3f3895d27c64c5c4aa40079002001c20d841d08261f4c40381270512303c09380070b7a1ba420187e712ce206c3a58bc90b2e2f6a144c41d0836001c69f8e55193a38241f48e96824f001c6078403000e18f45da81271a3a31cc19193250e1a099ca0a828912ba1b346688d61262e060cb189677183a317ca064127800e2d4420187e712ce206c4ae931727c6258c4758533000e16f43868267282a049c29686e10806060c0d681b10d9a146c3b3943a8dc359dc5ed862f32ee503466f8d772c623072093c4030cae188c09386e08fd3) (ReplayFast.packedGroup 6 0x3b1a6d1c1371ede03a47534d41a8e2004c01f8f9518af04dc9ff451d8afe315a006c00d00261b843db851d0212350482d4d9fae5e365e71b81af0b4d13ae009847d0dde1b7c2754d8788c6361a6c8c0132e9e5d947aa4d8baefe3a9a6c3cd2715da1f5421697331b0e3626b9b8f949b0f5cc41c54d839d9e3b7432a8ede9aef1a4caf84aed826e3e140788f6e9537004c54d8acb090e2bb23bfc77f002535be009803f10425abca228f851e7e5fe47534d61802611f47bc8fe71d6a649c7a64d5d802600fc0ef96af10ce0d94a228eaf1faa23ec7a24d439ef205a48094d41a6c23c322ebc01320263bdcb948f4c8717347c3db8013007e4ff4b5789011f12327c2eb438787160e1a682cf6b048a3dca262cd051cca091c7ce415f898a057a0b5c16b1b163e22695c05100963b6a693c013097e13048254d1faeae5d9a006c7b70026416c8278f0d001a3b1264fc01308fa327a68bc25906d1343e2a58d0d9d2658d44df44ff8a1613fa684c9bf0a9505ae0b581691ee534167328fca99ff4f1c5df415f9f12057c78c4cfb809e013478e4cf5ae66091c72997731f610d9612382431f310a9e153836499bf2f7466f8b9099e316e40224ce9a6fa20f41cf87b33355339e1e2883c87271b9c36f839299c701ec03c891499c333847b9815d1e3133860ad81671e412f563da811b0b524df2372c6e517a9326e027804b1936439c32a90e899bf2e9c1d88bde99b30914124922c99a3130494f4cc599da38641404c9382ce324a1c9c5a3072532763ef9366815b02b437c4c9382ba05ac8b04c9199221e5c3ce8c2699232e843c88ba2990b2c345c54393912e0e4a63ec39f2db608da636cb87182e07ac5a84c67a3d20df48e84c5b898e311a1f0c08d011e0f82629cba5084e2d72628c50b0aa9311e28596fa939b1fec234477f89721304820413589861dfa02dc13500b627348f74bd597aa303a397c72f0c8d2cfe59f8b55167a0ec45a949fd855627f415846138c265b7261ccbcd17962e941d88b8e98571b6c53c8429084e2e322daca530b6926c63cb89b09853380c7b74bf38a5e0e0259bc6a71a812c866958eb123052c7e58f81671c212c7e8f8816322392bfe31790f695ef19548fb49b18f26362234fc7b50d3d21268fd89b110912b7615f94d095b3004c7868f5d2e52416a566cc1105fe2b3456889bc8a4738fc28f852321f11a863508db0957345948f191f323ae033486f4aad95722ab49804ad780a2012c87d4ad3851a081255cc4c3157115f62be8c5315a504d60b4813495a747bc0b1816722352ae625f92e8955b13049734a9d8bc2177c0484a5d809a012c8664a5199f6455a4f3d2d713ce2b5a4fcd28b231649bc4fc90f4948f321489183432255289672e85a693f3033492c400fa1b245648e7800f23b527ce9478e01227526f6261938a8bab130c2ea49b18ca2193c8fc496db39a19346828d0c869b1c541a6492f82fe1792180cadd15b20c02478cc2f10c74ebc5194849a58219548ff40bd85e602f213bc79b04ed1c0e38e8afe852b32ccabc42778f3a2122132c70305e6099414a422f84ee08ba424c7911add088e12182228437086cb19483f9b0e20be9d387e68fb71e44cd647cf8c6e178a380d9dd11e22782079c4ef09da03cc01a44418e0211022c6c6ff0e3612b42f1896512c624b448789490b1a1ee23e5d6bf0fcd1ef63de929081c74a5c8c9837d24bd033607180cc8f8f39bc96147819652291a281c03b2a8226c20c5c03904960a3c28140b1813a0394058818b0a5e218a3bacbad080e2dfa2d3c01308fa169a391c257073d157e3ac855e8e131c242e285bf1a4d1c2668b85c31a3d0de61a2837916411b964de87ca8db729745b7461384de5bf2281c0f10a0614eca04454b8ede1ddc3ed451781d2092c11641f383e63812284c09d0e1108b6147882f0e9902860509735045a00d2281c0f104964c4204dd6dd013513de3d4811a859b0cac1b541f783ee0b3414043f389724bda1e1c3112c4d0ef6147976486ab1f3c3e3878886531b94376875a864b00e484b429f99420a7c01598688163037c0c596c92bb5011602280b11252191483240b194b201160588a13008a0fca18ec27329dd02c602285090c924b2418e83250396192402283a3067e0ca43db83d9244a4c1c957816903b221944348851114a0ef41e18373048a35fc933930b26be02c218ec0450c920c941f986130c2228942ba831d0a2613dc1aa4325808a0c941f9cbe518262fcc6758bfe864b011428486db008a152c3248de507b2145c0c18de5314e065c50b8e2506d262140ff8c73076e0c941f985031b5636fca238dba8db701142a586490a120e8c964454b8c9201146f2854b07b2064c28987228a97011428480450c920c7618e92c88a2f0114286c8071bc9142657b8c128a0725cc4b78923103262bc7148db6864b324c1928c5089ef0f14106883c880b0f14ca9883c87bb1d4423443cd9ae65aba1d1c3a30816516a1d1ccff081230e21aac3d904610ca66e78da3081231ba18ecbaf080e2e02167c3230d9904d60af813482830d24adf413582d6455a02dc16702b64602022c05b008a62140e540859f1e04d4828405b808a02140e686db18ce016c229846307ba0ca420291bd244a469c95783e702260dec0a08a51056e0384b9a910280b701140e695fd00b5)))) (q (q (ReplayFast.packedGroup 6 0xdba1c5c18b0b4e1a4c1c580cb042d0e2e04580070316138cbb6838a89c7004c23e8e328717022c00687d31992001c3db84691002108411e82bb002611f4bae8aed007e3e546f78ffe85771a3c52284e31491062e00687d320d220240c588070aa9062e00687d3000e1f5c40487770f061bc43c286df0ede062c0d581c10c420ac4542838b26e65ccc15d86dc87171e143b787830eee2a14b85801308fa5d74576803f06d213147ca939319c25c749ff41bf802600fc1c5418b800e1e1400687d706d620243bb87830d261a443b786210316085c10a92cd1bd2030c5708a0f1a26168c542418b801a001c3eb8809002611f43e9878506d63324bae86df0dce1d6c57686f1055a06fc2ef84ff0606045c0c544ff8c42001c27f863d038d062e5768013007e1a3c34895ed095e062a0dfcd9909fe57b41818117037d161e145828f1d5513fe34986910c42283c0e3445b826e338422b4007800e003405fc7d320d1001e0e1845d038a368c3478691001a02fc33880072a061f4c3a584d30116318c6648f95022e17940b9971d08ad0f663bb87830efa1a4c3b78e6b19a90e2e08b93fe86071e141b683d8817f117457680bf0d1e1a44006808b0ce6001ca818c6319923e54181835980a24122181c117058f004c23e975d197906fe34786912a06004c01f818b9a564ffa08bc16102ce3bca05fc7d30019022e3eb800d802611f440480bf0a9605ac0c5800d022e0c0c0df808b137e0b1c56197170dc2069c4f688a301263e348278ec52e425f6a045c785011609641b498f2858f00340d5818a837f00340d4818a801b02fc2a58809001a06fc05f88091a1e00340c588091b3d06fe6869716801b02fc2a588090f0a00341b597132eda2e02006c18b017e20240d8854b1a1a004c23e8d27158600320c5c18b101202fc687418b831602fc2a586931a4e5c5c163888b099620ac0df81cd2b923e347fc8fad026e31e2163c8090026062cb8b847d15861b8405f816b0f6e2bb40df905b1f1a413c40081df008a21a42c488ff0ba906fe0df841b03165c5c6ae81c8837f062cb8b87b7037e2b620c5c0bf02d6152c009803f0f0a0d641c5818b137e32ec27f808b047e094c12c8da306d24e4c09e845b19f60424163877f27fa215c22b8f190b0e3e2222bccbd0025062e378878507160ffc05f854b02d6004c23e86ef0dbe1a4c0c5888b0996115c71a87d50a2a362c419865d06d2114c67982f71f0a3cfc69084f507ce33e217bc13705ed20ce4158d8b0026349c0b58283056607fc4198f851f0603ac27a846b26224d0cb2448338506362c0b58137289a3642415cd2b0e7e385222bc6f10f0a0e2c1ff8359017e05ac2a588090d26070422b865d06d20e8c6b04457901202fc1ac838b031607042a587552dfe05acbb4813914021cfc22b80691a0a1cfc14186f10f0a0ffc0ef88671002114c18494452bde2c246c88eb888af02fc2a5818b1116132c3aa96ff06b20e2c0e097690272280439f8e150506349c0b5801308ae3e1475380eb2e85115e05f854b0316222c26587552dfe0d641c581c12ed204e4500873f1c2a004c0b5803f026e15da0c5cd270de21e141c580bf02d6152c36f869315da115c71a87d50562362c32e836905ee3e147b98d211ece255c7b789e503150bdebba8c51012e0a4417b47d583820d62342c24504863f2a22bc0bf07162bb4693835902d6152c404801308fa1bc43c286df0d2638cc0e082b10cba0da42628d6f13f62a7c5208e7f1d0e0d0c7f3438b83860d6605f854b06b20e2c27f81c687170e2c05f854b0f0a0dacb89976d0de20ffc40487b70d0a114c22b8cf31c6a175c79f8c9f07ce33f22ebc1370bad1a1605f854b0eaa0bbc3c2836b2e265db40b588090f6e0a0c342812f1dd2327c7b988351ecd04be6938013007e04dcb96977518a20434097884b108e21dc3ea82492edd1f5656288208d0b1a3c699882b1a690e2e69380bf0a961e141b597132eda202457684c5085a1a14520838a885b3e247748f3f193e10b2342caed0baf5cb4534977488af1bc43c283ff0746175a1acc0bf1012343c1ac442d947604ca1efc6850ca23c247fa8fab08ae3b0a1acc0bf0a960714182845d06b10f667c296f312d90f2e09b972d2bfe5dd21acc0bf0f0a0db40b580130de21b7c57682af098a0f2c6c583591f0a327c0084359802611f41ac972d2eea31447a084f52f3e3f54425883315510f2e576801308fa1bbc36f85151a4e20241c58ad113f62c4454f83e914810d662628d270f6e004cb96977518a2002c2bf8ff52f3e598c54540bf87be02fcb9c87d5085a0f446a4815f08b633ec163877f1a8105de7558aa31d5902fe1ef973902ee2024009847d0d1e1a4c34883590352045cc79833f07965b7c1ec8ac32e2e069c37080350126413c7d68ec5202e3f1427a80be87b30f7c0d5835987be33d41ec9717039a0d646aed39302be004c7c6904f1eba3b1427a992687b31f546c483df2e7233d43ea880903863e5409b82b30de21e141ff8d2707b210b423183a32e62350c6ae4cf58faa41a40e083de98a33eac32a8fa887bf1f547ca84631a3e361c62881370faa004c01f8fe119ea0f7c21683d128a6116c67d8da49b5701ec03a85569b4b0b1c3bf93fe98a3314422c81ca98a3361c4048459038e201c628451d80263c4482f8f610a3a) (q (ReplayFast.packedGroup 6 0x1b7cb8983e1055a0c14af6844b0c3a0cdc32243058de21b7c1568aed1a4e347c009803f0eee1b9c3c1877d0ede0e1c181818b074633cc6c18add27fe3dba181cf792e8a14620ecc40d0bae3cfa0bbc00502ee07140de8da301a6397420d84591f2a33241ac877f037d034e0e281bd1b46347c0d8801308fa1b9c37786df0d26349c3ad8515083a106c22c821719920c0cb9b80d282ef001400382a51a4e13ac2f78603038a06f418288bf1a3e116426282c701a6362c0458c510796175c1a38e7e81a7001c6e78ad11add022eb968ee8800b19dc33981e701a600140d5817706da118c7ca836d026e05ac693864d01160b4451585df19f635ba0bbc00503861b0c0d580d30c9a001c34a817703b23a9c7bc8f3f1ae23dbc28b8f7283b305ac37886df05622bb469381df10ce511425281d9265a322c6b7804f1d5a3ecc3a68f4283b34e4c66486dc82ef1b7c37386950de20ac432680132e723f847ca90211c0e201422786dd194a4e4c172833f19ce279c0ec8867288a21cc1de817683170d9466e8f9a800b034c3c280050d86062c1b6846306d65da4647902086db001c49e418b8de21e1436f86930562117c36f86950de20ac43c28d770e9e4082002c45d0362347c0698d270c9a004c23e869315da106c20e821708b21a542628f950602062c0ef800518ee369c4339445017602e41468e86858f1e141b696f30859062e00990571e2a3b2c3748f6481a7193400380130d1e1a4c0e281c103165d64ae484632eda418c7ca8f15026e15fc069418b8c3e07140e081af0cc21b0c32687850d261a54405818b2bda1464163836b042e5db470f8b30858f14643c28d770e9d062e57681c11a3e06bc0e28d27002600fc37886df0506030c156975504720b1cb9a82b703165abc44a804f1f65174e2068f7c858f2bb468f8d27002600fc1638ed12d5d152e6bb836a8a33004c7bc90131dee3d3476b857f0da90c06009803f026e5aba163cc290317347c69380071ae2327c1808f6e81171bbc37880191a9202cc07b8e1301b1001e003808b00f601d40c5867f07ce001c0c5867f058e022c400805c858f062c045805700aa001c3c281b70fae1f4cbb881bd06d64b34bb68a2f0cda3cea0c5c08b00b2015400387b700261dfc0c582c70366416c8218f330ba63c32163c18b002611f404586ef0dbe14642a5418b811601e4163818b1a11152e627805900aa30d454d40bf924e2a6a045c0bf000e022c08184d30cfa0f9e403855c83d3405c7ed8ff91f8a3eb47868f5d051607a205fc0070116040c1f3818b017d0f9e0458681000d02fe3ab854a8117022c05f83e68117022c361800707ce119c00381bb036e1bc43c286df0d260ac43eb845f86d6085c22dcc8f03f90f9e045800703160b1c3618467002611f456186df000e1edc37884552056416c80b904f1ff23f6c3e08f0d0366068476282b11eba0a3c27a83e718990b1e04587850316001c0db836b0376169c2a597132eda5da40d280070cf21bbc3c186210c2e188c4038801047a50144b2895d12464c5ca06868f1a3634e49cd8d0a83fb1e141b597690b4e004c23e8fcf1dee3e8475a8fe7138e3f920c5c465000d022e22f8006801b116c7ca4007811600343e9800700ae177c02a8ce11f2a01643a58013007e012402a806727fd061e02a8f3b1ffe40845488f14800f00343e99069001a061c0bc88090fa6022c0c580070b7a004c01f847d0eee1e0c37887850d1e1dbc0d583ff03820b1c1b4899504aa4af450089d90e7e03dcbae85a7153a294c310988510562a140338ce105a2188c403880108a60c2411e903115622c240fe8975103619642f0d3ff0bbf3ffc1228fc8858f061c00693930316202416381050eb237ea163c18b01160b445158cfb2e9a00343e9947119c2019c1638f94894b004c8068eb511f63d320c3c08b031629d43c2836d000e177c0c386f1001a15ec49b86c3191e405a0c3c08b031629d400687d3000e177c08284d32eda1e141b686c31002114c25285e1194e2814af7818720611296003818b011600343e988090bbe15ec53a878506da5db4400861d094a191483545df8116062c53a80072eda1e1400687d3002611f43bb86f10dbe1a3c349975d0bbe2b0c0e58a2903a2080c14197811f5a2c7c7e2806712a5177e009847d0dde1b7c31e85150116062c53a80072eda1e141b68809001a1bc440087a1018a187449b84e313da05cc08486410bbe281473c4641847a2c8c3208f911e2204dc4bb463d801a1f4c009847d2eba022c0c58a75000e5db440487b70eee1e0c3c286930d221dbc3108a0f150a5c2c41588070f0a0db4009803f12da0c0c7f88fa9026e09246f744e3818a06bc689438b8dca40320c5c00d0fa641a40c58007001a1bc43c286df0d260e2c338850b0562022c27183690426201cb1a44e3801a1f4c045838b19923e5427193930c7a1b8622d8e5d2e3918f672e874a8bab0a3c48f44e3900e062c1c5850b000e368c045800d0fa6332434986f10dbe0ac410b976d0c3a3e5408b86710a5a16f42348801084208f415d84e309fe195c58b89131a5a532c68e44ff847a18a45bf44e3802600fc68c8d691a6103067658f151f623f24060828f2c3e5d6a1c5c18b000e004c23e87850716138c719836a89c70e2c0c585a709c6032c6bb44e3800e004c23e87851c66) (ReplayFast.packedGroup 6 0x1bc43be876f0506107c1578cd506e233246d18007002611f4310955309e205ac512874b1c2a4c446d380c08187001c3bb86e71bd62032045c019000a001c3498691054a022c3618177038e283c3c286930de21b7c158865d06de001c34786bd0e76004c01f80c303fa5db426283a3100611a427f823d08423e447ee9053085e0aec08b84bf2e3505de0458019000a1ddc3c186f10f0a1a4c3b781af150a05dc32e93e50c4105de045878506de00643618007054a0014061976d0f0a1dbc3c180190eee06bc5428005000e18846b284e307da5cba061c6f10dbe0ab45768007002600fc23e868f113e5ecc68f972f02ee132c6e78ad10aee382a045c007054a006400286ef0f06672427540198116119c04580c3197639743a5882b000a001c0c581bf096207040d5816b0eb2076495e828306121554635801909e2177c033931108ae3a9a0ecc08b000a030c0c581bf1976070c7ca81370f0a0da400384b102d639743a5882b002600fc9c982d1056506fe0c5808b018632ec72e874b105629d47ca8fff1f6204dc12481be80331bbc37880188187022c23380c3011600140c581d9038206ac163974d257a265418a830901b22802163c01308fa001404580c30d86062c0ec81ab03820db4003893b007e3e5409b829d2e1616e441585a305a23384159ca2b0bc10a761598f950f0a0da4810816b07460bdc6c541d986da0b9453a8007002611f449d81af03b25c2c4158231a0423e547ff8fb11e2a3d9409b81170492140a0ecca752eda07642eb8f9483b3001c3c28a7506d65db46b2418b88c6022a061c45d011503067538ea51d4204dc14e40b3820a134c50a408b811606dc0458005000e004c23e86e70dde1b7c0d580b3096216e4ba58e33112e1884ce1880c8167022c0e08da301861bc436f82b103561b0c0028007002600fc3498691031602cc72e877f03b205ac060873b0462085c10993730272023c11f8e15006a280441080933082511427880bb1d9508c6009803f1fc21314810858706b250220ecc0050116030c0e086c30356062c0598da31f2a3f847038e5d1b1a1dfc22b8e3102bd02ce003801308fa1b9c36f8e330eb6030436f86e70eb61bc415880072e723e547f090211c0e161c40687fb03b202cc0b48f5920961db481441d9800e1a3c0278a071406562c505418b800e1a3c35e87530de21b7c0e082b10d261974003868f0d7a06ac3c2818b02d60da426280b3009e11a44018421047a321c15d8bb314064cc458e418b800e1a3c36f86f103820ac4349865d03565ecc2658d8d02ee02cc0af8d431a920f1464741778d2619740c58893078a05dc7b782471ecd05de0bb82471f9e3f647ea8655074505de7d08c51074502ce6938da3002600fc4108d6f288a38d46c58dc91b21006600c94c10165030e0e1808b8116001400386e70dbe030c0bb86c303b2225cbf941d98de21b7c0dd82b102fa074c2de8623000e1e1434786bd025e0dbc7f090210746161c32c8465122e0b1cbb689210b4e30fc6198abb187905de0de80c2825f1e14349854b042d030e045800501861b7c37381770eb6225c0ec8c47025e071a061c08b03b2001400380c10186001c002808b03b203040bf82c704620b966cb81c6858f134c2f642318116001411886f10dbe0764156878506de022c00380052b361b0c00284e3191e0e2a061cd771bd2030c0d7959b1a2508c62699644818b001c06241d98d26076420e889c83b305dc002808b08b25c2c3a580070dce1b7c2628f9503b21d6c1c986e083b31124003801308fa1bbc36f880d03b237fc48c42159dca06fc6e18e2c83b3001c37385b92d7618820bbc005000e022c062c4d72aa62452045c623000a05dc361808b03761bc436f82b103a6001c3c2868f0d2611941b582172eda3594062902108aa0764296865b1226244440c9317280a200c11e940d1baa2eca0ecc0071aca004c23e86e70dde1b7c3ad8515101a1884b5d870920c5031634986f10dbe0ac43c2836b042e001c152845a811705dc002800701160304062812f8c06527a062c6df0dce04bc003800502ee022c060875b1cba1dfc3c2836b1992071c28580c52bda2b5c7ca8137037d0316002800702ee022c06081c70dbe1b9c097875b0f0a0dac3499241042a023c62340c1939a2032045c12f02ee001437386f10dbe1a3c349808b035e38dc6cb82b109e261746bb8fe12042113c17489390181022e0978d1f02ee00140e3844f01163974285877f1b1a15540ec8d771e8e0a0c061833f2eaa5ccc0628f791dd2174c79f41d98e761bc436f82ad2bda50ac6c280c51ede3cfc7be85091d9d031668f8013007e315a045c00502ee04bc0e3844f000e1b9c37887850dbe1d6c406808b06de0f146bb93e50186188468996bb2d71022e00280070dbe1b9c0978aed1a4e05dc36181c7089e347c009803f0de23d1c15681d909c60314b2f89ed2e660b94084973506063b441d1808b104e4ffc64f41d9abda323c181412f9a3e05dc0028007002611f43c282a51a4e2bb46cb81d906d65c4cbb684c5058e3594097974518a2022cbba828b021a31dc51d882683b3001c34786bd000a05dc3618803089e0a9468f87850d260c1419f836f078a197411882831c6a022c0ec8cf2860b05dc0e380070d1e1af400286c31006113cbd984cb1b1a097c39d82a50de2))) (q (ReplayFast.packedGroup 6 0x14c1d40a5800a029211ec0050f8508e60028350846300141a9422f800a16ba116c0052b41086e00287cc842f00143e24119800a046210ac0050df1080e002878883fb33fc5e841f38f261c0a0f4c6d9180d076648786ff0e3264ecac595d3311225a4121804f0b921cf41bb81d883bf4c3cc4c98b5095629f20ecc0f114e507164ae931712ca24b49e7894d0842086a0dfd3a7192d06f638d85f2837311ac25141b597560ec45ca40c1818230920d8c30d1509062e00294f72f9d061e66783b882ef103c4cd416b880e3f0a0afcc2717de17045fe40a998062e5c0548b6482a72e5c2148b64829b2e542148b62827335441d88d92826f2dac2138bb282672fec9da8bdc825f1c2c14a411785b65b9460f40d39716309c1d78ba2818b2edc2128ba081871e443cd8bfa81832f342988bde817f0f1416640bb8c461a82057c407059d028602980a0812704142af407f8ce212c2033c7911361006e39a822e802713041f9401188220c72006c29903e5002e9f8893509be1d7c9c085f68013068c00d40078e1a01fa002c00d00120014062800a800b019c002801308fa001c56189f50366068c0dc80930015001e0028a59001241a4002905b00ce001c00986f10dbe1a3c35e873b002206d40d081b3202e3d7476280970176413c27a80eb2fb620c441b88c511ca5d640578fdb056236f41478c5c8177001480b80070d1e1af439d8cbb1bf23f6c11f80e904590046002905b000e004c3478f0d0afe059405d8ec5054a5d648278fdb09ea00446ed8247268502ee002905b00263c342bf80670f0a06e480b84651ff20dac1a28b7a815f004c26080070782376c6eb84190a8a193c382846d2d85024e002800719764bfc6fc845104b207a2045c2971029019e00280670012001caa99069000e3262033c00b000a001c009847d00ce0a945614067800e0a940048007000a5c5c1e08d270d1e1a447c6905b209e04dc0b480672fd2132c9fb858925a25ecc7e286851599019e00280091f1a416c0b48137111e00240038c1105fe00140098e4908fe3e3482d816920864ee427a8ec5186a080ca0593ab1c8500360038ce300170014834400990160014003868f0d7a41a2002c007000a01ec00497f3000a313c004800719c601e437887850dbe1a4c00581b7037606f40d283ff08ce0ac4109836f1fc240842c383a32c72418a004c0050016001c03b807b0bda0014005807b001202bc002805502be001c67180590e96019c02b8049002600fcb99800c803301d403d855c801b4ffc7ca4009800a002c0038ce300f21b9c37887850dbe1a4c04580090eb600340e081ab07fe0c5c23182130539003636f86e7000e001467180090eb6022c005805502be006402c874b00ce015c0248013007e365c0e3823927fa212c2318186801300140038ce300b21d2c02b804900aa002404984630bbe0032049c05502be001c67180590e96019c02b8049002600fcb9993ff1ae1022e002800b000e338c0e1845d01a500660038ce300b201543bb87831b0217ac4938aeb2ef63e52005c00500b2015400387770f06187c3308d811afa02fa004cc4f000e338c02c805519a62bca002c0190eee022c00280070dce002c00481c10181002e3ac800a811700240db808b001200640028007002600fc3bb87830de21e1436f86930d221dbc6d181c303560ac454280c10962030c08b97390426085c9b9816b047e04e4310803509e2024c72e874b1c2a20848358825288a21a405d8f9503be194476141178de21b7c15880071f2a3f8481085872ef6304417f8c6e8187022c0608007054903063c2876f0f0600643bb800903562a1400285a70c41022e0e080098116119c004408b81161bc43c286df01820ac408b812f06de030c810411781161bc436f80c10562002400387850d2619741b782a508ca07f4061c6c3191d03060dd8008811706f4004c08b0266001400c800901861ddc37387850d261a440e38a0f018229d41b5976d1f2a045caa38f95000e004c23e880d07860c443ac8c6b1b0a24ec768830109fe41aa099c45d0011030e003801308fa1ddc3c1868f263232ec968972f0b4e132c60882ff1c960f042d88e4f1c7a127c706408b801207140d7808a8183118c004408b8d2657241b684632eda3e5478a8f65026e29a2005d5471019002637886df0116002c06082b11b4604bc7ca8fe12042161c5a6858700263ec478a8ecb2b8e091c004816118961214b0c40c18016006400287770f061bc43c2876f018204bc0d793e502990306045876f01821e140058019000a1ddc37387830dbe06bc54280c32eda1bc436f82ad0f0a0dac009847d2e8e3f848108fb104620a2c4f240c18f0a1dbc3c180190eee06bc542808b000a1b9c36f80c101871d6c2858620818300643bb8005000e1b9c22787fd1019002e00c80050186030422c84c5038a022c7ca8da303621bbc3c199c90dbe1b9c3ad80070c4213c4512874b0016373c37081772aa605cc2a8400b822e004c6f9896b042a5984005908481831a4c0608217067e022c0a9973307b211640e28da303621bbc00c87833392001400386212aa613c40b58a250e9638540c58f3f1dd23e2464f81328317001c009847d0a3a062c6e78da70ca21ab47ac418b988637ca0bbc3df0a39030622c81c503621bbc00c878333921b7c04580050eee) (q (ReplayFast.packedGroup 6 0x1ec2f28a9915cd0206258850d133e020458c862715ce32fc5934081896214344cf851900b22bac6f18af3159613fc040950b0f322bba28cc50d133e18d4258807700b2015c02a807b07e617b425087a70fae61846c085610f0e544c1d2879d0f3229aa258c50d133e016402985190a460fcc33984b08a4701640298af9278e2efc30f84b08a3314344cf86310a322b9c4058c890dfe2cd228ccceb134d14364d3899f00ee0164029807b0a1a193428c8b0f0c5e148c57485e51531148e03b83f30a13128428445198c9a01dc03d851907e6147645c85ec8a331464317862b15f1146603d80770c9a179402c805325ea16fc4d6450d933e14346e78b1915fa22e457593b512de2064a5a8aa10a2f187402e450d933e26d402c80530c3612c2284c05900a64bec88385212609140e03b807500f201ecbe044ff80b2015403b807b0bda16cc029862f25ea13de2758ae30b862b2a275cdbd0b7e2bd2273caf30b7e2b7a271c3150d39131638e8c548963148c6d444a5839a1adc0e844858836339a240c99b198911fe09d8966876f000c50b820286ef000c13a837702323892160c71d09ba14c429541118e161c9c31794b512ca257446c88dd262e4d1ca4c93df0fde0444160875d31510d3648d820283c758f471584cd019658d4b74834c838b045c34141a59bca20040f181a5076e2e6460984d9090906966f283d108fe10dc4008c1317ca12045a5955d061210744798bc308d23034a5a81a5100e1a243cc896312ba303c98b89350c4612940e28946894b15842b28bff0c22185c0dd8b14838b11fc6f2848116962004609955d178623cc60694b503c62ebc19181c5170112066f283d108fe10dc4008c1303c62ebc20494cf09020c7c19195ef170208cc0e28c0c8903078c5d78409299e257498b89630e1a099c6f287a908fe10dc4008c130d9a12045c0992b303a0db41199885181a0acc3448799281a2ffc2f889468903078c5d78409299e25944918e69181511fe23f81e3175e2d9c6098427090232345c044819bca304c5b38481090b201c607448183c62ebc2138c0b1bca106c26c8b991cda563a16cd89904664c3c39a88b104f612ac16c8a3f029656a20f1c47f182614340f18c0e88ff20046f241e38fd6078c5cc8e1d2656060c5ff99a30b35078e609879d09b230bc214895d16ce4c5ca0999a3126906960d281a107a202fc5c081e3175e24fcc138b4b2dba102c4f941e3834202fc0d181e31702101c191818308ce201c4008c0f18261bfc20086cd16ce099cc648b4b05561a64309446d823a5512182caa7060908c608a815130ce08c2235c35d2db9117e594898e88b705e4c428d49022a4e4c9bf859d0235115e1be815b2bbd08c62ce823088a31354592444b91564342217c6552559105e3298651254509ce20b827327ce114c19c4273882e032c13995f4885b2f740c28bce8833307c0c28be88823102459e440d86a21a0a149c70d299e222414943eb800628dc1f543ff93ba26244c2941513250fce02a949a87db13842cb43eb881e567a1f0d88506d90f7e3d382ae87b30384077852a87971e44cd443c18f22261cb72435382aa047c1a943bd88521e74cdc40adaa4602b21d7c3c503da02fa1d1c7912afe56aa09dc90d103623e42fc86590cae04ec9fc43a1878a33a21c9ccc108990e2e38e8930870f1e4c2c6437784ea2c4a1b7c1e917c5035e01480d686db106c05f4365918e2c0c5dc43638ee60e8219bd833066e60cc31d863317a10d66139841729be06bcb4a43539a925ae41b543519016045a15cd2db259615fc89f421f852a5294a16409981325a8a08bc805022d07be3188c8883bf2fac0c28bb4829b06145b94117822e186c60281ef022e1bfc38d86610c36187c4048c2f12ca258c4ae8921121e4c5c5f189b3178226bc60387912dca108410f81e9175a0dcc2138b6506c62fc43da814d03be300a10fc4210826238c10f8373304e02a45a4881f17a5087e5cb81532ad607f6c478b7e83df045c30d8c08829b52d44b1890f12ca24b438586890e321e4cac595d30a72622458082450b92172c29e85611a225e5a08bc61f057205341a88353278e20245ed94b512ba4c5c4b1890f12ca24849e3870b19d61c6c66f811703fa2e9c5ee87912dca108421381df16bd045e1b994b512ba4c5c4b2892d1af223b49e384df0aca087c08b8bd9296a257438581ef305e0fac5db414d8572187c404835306a233ac209870b278e35e4a5a818312ca258c4ae940f2b6a24844879317192205341aacb9f27a62db20a6d6672b6a4ea42108cb907fa0fec47186ed04fe0cec0a68b5f0a6a10a46ad43539bea2ef215cc61f17de2f34a5a896512463094c828c1a83df52d44b1890f11d62594490895d0e16562cae98969311214e4c17993b0f1607bc12285c90a7a0ae4a6c43519792378c5dd40bd8e3e02f219bc63b17a500160028c9c863b00145ea40ad800a02b218ac00506a90c3600297c8860b00146564303800a13da130c00504c1046e002811a854f00141534301800a22d217fc0052f9d0b7600282dc85fb001461d42f7800a3112172c00509cd0b6e0028a3085a3001453342cf800a2112163c0051cb102ae00280aa8577001435a42b3800a0bf2158c00514990abe0028480854b00143e8429d800a4d9214bc005309d0a5600298968517) (ReplayFast.packedGroup 6 0x309437e84070fca55744b28b7119ae2f7a05bcbef179a2e2c9cd88cb12c64c949cd892511de16140958707123a4f8c930809709be02dc075974f105a21740b581888a33144c60045178a261fa473b45138c520692220c441272d14362b68817001514263b5981a84e309c4c6e4391849a1c8a17fc32b0006621417f839106d5009e01391ef23da193c8f94431878e083c41e43e18f6a046a16ec0f905b9027e1f0809e87430f14c95839f0f6a62120c5c40f03150a4e2048267052509f640581c48317000c3f0807d1c3a10c41f583c904fa062c1d045038f5e64aa130c26109961f2435385ab296113fe26192f289ef1ca46ce41c58cc219dc33c8673038913ae13480ae876f0464cb2400b80160eda1bbc00b06ed071600581c485b3002c16c440d801610321f5c00b07d50d460058350822f002c08b41b1801606c2059c00b016505ee005817a89cf002c678404580160112180c00b060112c600598be893f002c712449d8016330a248c00b0af111d60058db488bf002c525444b80163712221c00b0c1110be00589d8882f002c4ac43ff8016340a1f9c00b0d710f9e0058a5487b7002c52742b180160ac21c2c00b07090e8e0058a4286bf002c51f4359801625ea185c00b136d0a1e0058a3c850b002c51b4279801628d213bc00b0a25098e0058a2683f3002c50f413f801607e2048c00b142d02060058a1280f7002c50840798016283a03bc00b141901d60058a0880cf002ca014063801627fa02ec00b13ed016600589ee80af002c4b04035801600d202ac00b0121014e0058880809301246948c66809329448ad4027882e10bc953402380464b6c32a92d48047194409f4019a5a628e4903400b8016202c4e780190dfe008c013879b275a24d2011c0230091009637e8ce4801701d4005807b07ce009400c87eb00461922012cde50032009c3168024804f008c4d6402580321fac0118de509ee01dc00583db101a1d4c98440238016014c02c8055004616cc03b807b0a3a0694005807500f6157400c8025004e244c48893c3262e503402b872d0885015e5828955157d009e0058019004a016402a80230b6616f455240258c5226d2011c00b00ea01ec02b855d00ae009402e80190fd6191c0c186230032009c03d81991326008c4568985092638aa011c0190842109c011402580ae009202ec05700321fac01296770c8d015e00580538cf619ac1f9404980c60066281880510060062012cdab0015006600c800a8047014c4c4400b8046002c40089d48017140c0058025101a02044e7871b0c46020c64b87ef08421e744c783d108bd0096011880713a9008e005808100461edc40687a50c4637944e78c2f12c6243c4d385c50d8250f455f40238016020440180250092014c40187b70046019c1ff402380ee0164011807b0826015c70e827707f5015e741805c80a7015c029967c80cf200c3db862300ae0c2c02e8de500f209e4131806684f31edc6158278804b002c012808084f31e443f9896f103209e41d894b514ad09e6a5a8a7a84c736f45734067958e52ec557402588a6200c3db805d004a019c03cc07700b2015403d86470c9217fc3da8d7a80cf10843db86231bca01e44d3402580b2009402982790862098c3c7828500cd098e21087b70c4601dc02c802300f6140cabc870d0e16098c13bc77b0f0e331c324426380ba0d644f8861d0c8d01e61d18a93030a29da024c5170c8d002e040826306be002c311940d12e624b44ad899e80170204131835f101211d433786670cc2188c024800b04ed012603c82630d3602041af880900f611d439d86c50dfe188ca068971121e25cc490892d0f3219bc333864d0092014c02a844b12926224c9d8c930f721c3c40e8491097a18e4559897f050d1246024805313022adc24e82879582148487042778dfe50344b8890f12e62484496896f0f321934024805300aa532c13b8aab152e25f44a498893276127464994cd0f7220749c54277a81a25bca65864d15c650344b794cb0dfe25c44878973124224b439087990092014c02a9889327659d464994cd0f721c3c177881d0a8609dc4de9961050e25e223ac80b139d112e585863915e90d7e402850284c7267c4e4808104c620244ea4277883a6442131c05900ae01e403d87b71016098c36386b084c7188c40587a50cde198413b863904c61e441af8a652a3a297a131c26316690d7e3cb89a72a1626d213bc7a50c46016402b835f0d6611d4376871704ee1e5c22584130922192a13bc7b714ee298413b84b086bf188c3c7835f093e29dc530872709631fbc4b8890f266e297a24fc78f0897127c225435f8ef21dec03b807500f201ec209864b33b20d7a24fc3b1030a2b9a225ca93150e1c9c3f78971121e4cdc5414263961e098c573435f833254dc1af81cc81030204402899f0102112c0d287a500b2014c4da89c90c7e26b4315849f25e214dc4e787ff1b1e21d497a444b810201dc03d844b0c4e18c457583f3100217b2225c07700b2014c225850925e9112e040844b034a016402a85bd0b6623c457987ff09d62b2a225c1a500a6016402a844b0b1212c429b8db311764bc2258c1a50ad616243d29363121623d42588b2b093e1e7c27385948963016402987ff1b1e4bd42df85c315c502064cf850d096202042ad86311632162403b805900a6))))) (q (q (q (ReplayFast.packedGroup 6 0x407a036c4d1203d00f602f806d202200f47db80e102e20e3480080a12006045411f8243203e3f340338077020203dc07e900b1eee3b54759865505862a2208ac1151dea00ec050900301c200f47db804f00da40441b9805f0d1a1a24113887b1106048412b815d1f9a059480584c32cb6208c75980e52bfa3b520b2c4cd020a08ea0aec0e10242095c1b9868d0d1200f47db822710f6219408a8ef500760284801804f00da404402f98652016133450d823b1eee03fc6f88eb282430dcc3468689007a3edc113887d10e6028480180e102e201b480886871f3e286414181210986402c80f807704be3f341ba828d1d6504861b9868d0d1200f47db822701c204544418ef5007602848018171009e017c41180dd0896407a08ac0e1007a3edc1b9868d0d121a1c08a93932cae0cfc7cf82412c1d0286070803d1f6e048477a811501420904b2b8f9e824301b480884c101c20e34800803d1f6e0dcc02f868d0d1215fc02e88c9117a220c42782270452090c15b82c31f9a3b5407b94e702b9038601e8fb700da40441b9868d0d123f8c122822710fa230c0708ef50242400c0b1c4c100b904867f1803d1f6e09141b9868d0d12089c43e887301c23bd408b8f9f059a407c26897110066124a08bc68d0d0e0d1c10340e19fc600f47db8245203e3a7405090032726033e268883d060a09643d4968681430dcc3468689007a3edc113887b009e01b4808805f007e130440a9015036e07047bb80e71d6500f601e901e80bb1a2c343857f091900f61c78fe3073a0e541b98e9d0d1a1a1c02e8165073a0e5474e87710142058c01e8fcd00ba094c1c78fe301c2402c07880ce81c3135450d8f7701da033e08b8aa72005028601e8fcd00ba094c1c78fe300da40441b9805f0d161a242c485ab2012014425e84a311aa23344549369067e4e4c77a803b019e61947bb900b09aa286a01ec0e10296052403b900b024216ac2b79009007a03940758ed501423aca090c0e100ba0e3c7f1839d072a0dcc74e868d0d0e0f84090820281c301741c78fe3073a0e541b98e9d0d1a1a1c07081658406046c090c91b27263e7c77a8347030e081a070c39d072a3a743b8812101c200f40b1d00909962502070c39d1d3a038480580ef05fa3dda070c25309aa286c7bb80e701c23acc76a82d32e6900f60369011097a014402e838f1fc6017c74e868d0d0e045c80182e5107a3e7c9c9803d1dea20841a38cb0822f01b480884bd00a20dcc02f868b0d121a1c01f978700e6229c46b88bd094612342e0857f077e34f477a405d871e3f8c1ca8e9d00d201c40b18249049604847cf8fcd03e20b9416a900300ba045c0b29372822f1dc4036901100be3a7434586890b1216a411781492036402403b84a3201623349dc851f0c9e237c2bf90150a8e379477a81b70e76045a02ec38f1fc609247cf816302423a741258fcd05ca400c0f882d50ee20e5c1ce839504c240249b982a105320b1c0b282cf00ba16247a5855905ee402c1838ed482cb0b1c1ac98c280db01b40b482a51f6e0e3c7f182cd04920592152c1691d3a0914120834d1fc63e7c80f87b50b3a16941c482a509ae0aea1a6c245049f3f8cbf3901e82d30d3412783730d1a1a240b48fb7044e21ec43e804f00da3bd401d868b2f4a3d2c0868811012e0ddc75942e381de0b8a1bbd7a51eee3bd401d817300be631c01881cb2f6e400c1bb900b01de12fc40a437789a658a21a6c24f06e61a3434481691f6e089c44288d700da1a2c2c485a30b4a406c80497d7094e402c2928ed52bfa61740e3424f86e61a3434481691f6e089c44288d71d3a1a2c12785890b46169480d9009203e5f5c25384d72016149433e80ab1da9093e1b9868d0d1205a47db822710fa013c0368ef500761a2c3928f4b021a08c640880971d66085e0dd901482d30e541ce81691eee08c474e82170ee20bf210bc2170cea405210bce9d0b72085c80f423182d23ddc1ca859d02e63a7480f82170cfe61b20b4c06d071e0b347f18ef502e60dcc0b38ded10d222941dc816582ca3e7a0b3c0ef01da402c7e6824f085d0596666901e82c73a7412282491f6e3e7c1ca839d06990576b0b8f4a82b7090c0accfcd082e407a036ce9d08b5017e346868900da017c7bb816102ce056c77a8fe31e4605641b9838f27263edcb06806482b3017c7bb815b1e46058477a81671fc605a480881571d3a08c202fc05f08ca3f8c0b1815d1dea352479140658d1a1a1c032405f80be40440b2837680cb0cfc1ae806480bf017c791815906ef3bd40db90148317025c06bc1b31d6501be0d08f4a80cb081c7cf405f86e6019402f806d0d1a1a2c34480d71daa01bc084811d022a3d2c77a809d02c620447f1887d071e089c7db406f86e601bc03681571d3a1a3434586892626588c9bf85890b3a402408d84a311aa220c113837681af01bc03681571d3a1a2c34480f501ae4c4cb11937f0b121674804811b09462354441818b06ef3edc1c78fe32726058c77a418b8d1a1a241128227056e0dcc06a8029289d0626ab5818a82d71bf44c3412b8dea0dda05bc0b7101604aa096c12d0b8e160a095cbdf17de17bc1628cbe816f02dc5aa81eb171502de09580b704e62ee2095c12b02d634fc62082670dfa0f8c34391a30fca257468a84e1071505ae09581eb16a904ae05b86871716) (ReplayFast.packedGroup 6 0x17480f900910fa05ec6a788731fc6045c7cf407f80d2402c03f8671202901fe034900b09a601fc1cd8fe280ff40540458eb300fe13c480f80e700ce3bd400b8f230216017c4bb891f067e0d1c14196911f3d01fe07380692016005c79180671dea042c01f807f097240244f48ed509060b2a045c0692016134c623407f802e3c8c026805f1c7615ec7e6406980d21f4c80f4069805e1a2c34384bf0916405427a8eb300d206bc7a54069805e1a2c34384bf0916019c77a901509ea3acc0dd8f7701de01a47f180171e4601dc2dc864d2dc25e4c1d68d0080ef005c79180ef0d161a242c482a328ba4024329859f203501a60bf9015203e135c3ec866280cf407c0bc802f007e1a2c34384d700ce122c278808b201601dc7e6807f1fc603b47bb81030cfa01a4c2440ed8496005c79180ed2f7503860d58f4a80ff022c80587d900fe4052045c6870d1600bc033808b09150376805808b89ea01c675981c1202901a61f985ec80cf05e4346868700e201ac25f84b92016402403b8fcd00823ddc02e810310fa353c4398f9f040a0a3406b404189ae017c0208ed501f200f443d886503ba19343ab404182f201dc7e684d7002e3c8c02083ff164a3f8c0668fb680831a3434480ff1d6601047db82bd07260892020c0ff1d66005c791805f0d4e5fb46f380330b125fbc59b8373056e15340a3403d802e3c8c346868902f20ffc5928fe31a9a3eda017c02f1eee230442880171e4600f480880411dea05e403480ed01de059c0338fcd20163edc7a580b308ae3f8a034c02f1eee230c4338017156a3c8a020c02f1eee00f480888c310ce37b40178f77117a213c4648879002e3c8c03480ed01ce03bc7e68eb3201602cc0208fe3067e405408b850b053e3e7a039c24b049d00f60178f77117a213c00b8f23007a3bd4085857f311501b62c8833c80cf039c0d38eb280a306ac80a403d918200fc00b8f23009a1a34345901503563d2c089880f012e0704759402f918200fc01e8051202215fc0178ef480a32324441805d118a20c445e88c1007e005c791804d00be1a3434580512016019c06e810101ea03ec0398fcd1daa3acc0ad824b048e5e9c04a8fb71fc63e7c141880f08d6042c77a406780a2402c0be88c91106017446088cd007e005c791868900ce4024c09833d203616243348649100216e2033c8bd002e3c8c026805f0992294c11f807301ca03c476a8fcd151e407a028c17d1192220c46088cd002e3c8c344810309a619f46188589067a407c804817b164a014202ec0171e461a2426084bf09724044805901f201205f4081845102f601466a7804b9f6e3f8c50e8f9e807b22f442780171e4600f4b168ef4807b230401f802f802e3c8c026868d0d1606cc0d08eb31e96025c089880e802f00f4036803d005e11b47a5810d002e400c02f86892b82162402588cf067a40242d290110afe58fc0b1404b807a00bc2368f4b021a005c801803f0d1a1a2c4618163202216948048051046100be7bb8017200600f402f86891a9200bc02590112f1e553444885a50b12406c80484b90372069446681cb10ca19c4171900a809700bc01e8d491dea005c801805f098215fc02e88c3117a23f442785d1014e16249ed8f4a805f00f46a48ef5002e400c344802f20221304328857f00ba406c46088bd119a213c053988b1e9604249ed81310b1206e4804402f807a00bc805864d1d3a05cc269944f047a17b2017c03d005d005e01e80672016022c00b8f77005f195432990111122406a00bc04b1e9600f46a48ef5002e3f3474e816f2b825514018802f0052047c80f80e1022a3f8c24f88772e22212c07b408b807a352400b8fcd011605bcae09545023e03f443b901f022b00a401780311dea3a740708fe3093e092c08b97111f3d03f601e808b2a8a047c014802f006257040b7804b1e96352477a8e9d1096407c0708fe3093e5c4407bd79f1f3d03862b8831509c60cc411c87b130c5022e00b8fcd00be3ddc045886b1a8d022e033900b007a1a2c468808b2a9a22442c485a520365f5c804408b91a200f46a48ef51eee00ec033900b002e3f3402f868b0d12404426180e12012022c2518fe30b125ae2070c04b007a352480a97e10a1e071a025c03d1a923bd401d80171f9a019c80580f100be11b4a71978f27b63ddc7f190110b12195412584c30096240c480887911a64ff408b9009009e3e7c80f8fb703e25fba045c24b01da014425e808b27fa2b042c4884b0b7e0554084988a81171a2c34484bd0115019e26690150a0e125a00bc01700ce3ddc0b7809380ee407a036cd491de9019e00b81d3202a141c1a880928097017c0a283512029005e0368067002e16247bb900b2022195426180ef20223ddc02f901506a2223a00bc06d1eee402c03390110caa03bc01e805f0d1a1a2c6bf8ef50076038476a804b01ee042408e8f4b013a005a07bc0e11daa012c01e8d7f1dea00ec0368f772016019c8088655098603bc2318fe300be515402f8e9d104a407c12482451f3e0b947db40e1807a35fc77a806d1eee402c0339011098603bc2318fe302aa00ec01e802f116e3edc02782451b990286a80900880cf402c01e8e9d02e6133c80f825d151e019c76a80fd1d6602840a8821b0bd1028634585890b46169480d90091666210cbeb406d820205bc036805504ba)) (q (ReplayFast.packedGroup 6 0xc6c18b81790382202c02c84cf063210bc5298311100e1174231845310061c440d585b90a2a07d424884e90c8e116c16280e119be0dbc36d85e7167d024e0bc8059100e202c2dc84a91bca135c18c842f0636294c188831708ce18843ef845b08c6114c3a387510d3e4d5406b809308be337c6158afe812718840d587df1bca05e430082150126559466f8c39185614bc96b40938386070409e809315b5039e20c8bb28047008c9028d55241103863da888c815f099c05740df92c6243c4b386250f2a170c21e813a81bb0dfc60040d7979a2e8c5f98bde819f15cc23d40b399b24a62055c0cf0599029e3ef850c8143110c6ab409d897a13fa04bc4390a05013e0278378812718840cd81992739022e0e38e3703a101fe05b8c1a80df0c44037407788222e32039c365171a109c5ac40718672609463e406f8952298a036c407175101ae5c58407177101a65c5806796ea109c5ab406586e6108c1b2403b964200ea02fcb0d19ed01765238ace80a31dac1b1404d8f0e1dec2da89c4809710e435f40418f22109c41799ac807b05e4c43403ba4ba2c848c8837d252900dec428d4907c24e4a017d2652202469494180cd2559005e025803d202201a400b8f23006e3bd40858051005e400c326835b10a6216c01d8eb3202a611c03684bd201100ee00b8f23006e3bd4085803b00a20134346868b1022025c04a80408097005c79180371dea042c01e901100d20d6c429868b0d1a005c79180371dea042c01d804d102200bc8018051099a31247598095202a3b542839840807b017401b8ef500a201947bb803d1d66039c0259009002e3c8c02f864d0cca075c80d88650b26270202ec03700a2019402e8ed5007a00bc80188550ecd019602e8ed5005e400c02884cd1d3a19f4055405d8d161a3400b8f23006e3bd4085803b009a00f475980951022214c41d880f00964024028805f00ba252cbb0844d0b12126c1b982b7085608747db96851f3e01cc1248fcd01663f8a02ec0171e4600dc77a810b0076013401e8eb3012a037c04e404b805e400c0258050807b0144017988d200500de017900300a2133401b97b11d6500de01b817900a200f40498fcc807b00f480f404bb0864052020ced530ba3d2a01ec05d006e05e4017900300a213343468687009621040208055007a096443e8f9f10e62b4a025c04b00d601740179003006e014426680171e46220c01e81031eee01944328ab4808300dc025806b00ba01440818f770082402407c8ed502f25f44292901b0cca1282032c051005e400c266805d006e220c01e80f91daa025443c803b002e3c8c0268e9d0d1a1a2c41c880f089a042415b82bd319a3edc03280cf1529012e02e8037005e400c02884cd0d161a2403388cd107221ec0258fcd01d2407c01e810301f23ddc76a80412fa2402429284a3203616243328a8c809700dc0bc802f2006014426680171e461a240598105085e329c12a804a80cf017401b803b002e3c8c026805f102a039c07481591eed017601b817900a208fc2178fcd0496091c7f186a91f3d00de028802f2006005c791901100d24054c219009097a019c0db88d71eee216c01b80e080a3014401dc03b007201c477a4051a01601bc7bb80ef005e400c00b8f2300be1a2c02e901b0ca6014477a810b03ae2194466885118b2022cb8f405180a201da02ec05d2022199c03b90150356180c77a864300ba404480580171e4616242cf807f201101de7a580d7012e3acc050884710be01bc7bb80171e46402c077802f2006017480884cf0dae1d8c80a850f03825f8477a9009014e12ec03f858100ee164c473901b27c64d3c32f85f7125e06347f18d2532a9035e00b8f2302260134346868b10220286433806f1eee005c791900b01de2ad2037c02f2006017480884cf2016005c791804d00be1a34345817d00de3d2c08982171d6600e407580971022203c41680a11daa03d402a823f104212ecbec984d2011028600b8f2302260372037c02f2006017480884cf002e3c8c0378589186219a480d8593014101be00b8f2303423bd4085803b009a1a34345894b10a620440d18eb3012a01ba03fc68b0d121402037d8231da9017603f8f7700ba3bd400b8f2301ae044c03740d780fe3ddc02e8ef500d2035c0d0818b1e95035e00b8f23009a1a34345835b10a6204401c80d681bb03940179003002e3c8c026805f0d1a1a2c408809d10a614840a1808b98d2402202ec02f2006005c791805d01150276346868b1acd022e00b8f23021600ec026868d0d16252c4298811202a06ec7598095012e3b54c118f4a80ff402c26180ef0caa01fc034806d202901fe02f886f03ad01b60179003002e3c8c02f88d7120a019c0a290090c3e5f82034c02f2006005c02e8f2280cf1a2c3448591094501762c48591014100be3458687005e017480884c102c6122c77a80dd00ba4044017901502c63bd400b8f230d1206ac7a58113036e01a4804835100cd01a6bd0965100d9019e017805d2022058c77a868b0d0e130424584f1202a06dc7bb80171e4606ac7a58113007e013402f868d13d2131c62d8ed50aae3acc745809d020a20444078fcd10762084416885905e2113202ec02f0d161a1c034900b00fe3ddc081805d091613c4572901480bb01a480584d300fe3ddc0be810300aa08fc0338ef50972) (q (ReplayFast.packedGroup 6 0x732015c41b100a192c01c8cb5078a0db40f3833f06e619340d3803d096e114c279880b0cce1af402d8c8b005501e627780db261a13a427684950dd61b8c30d87df011212dc16d880b08a600ce35e8c8b09e632dc019867b113605146b9922680671af464584f3196e193402d803280ab106c41e83c90fbe201403c8469080a11d4405830900a901e630d860f06da18540d387df02360c0c19f8373086e0e64a698cb7007a12dc22984f30cd6202c33386bd14b6016c645814480ab1ce41638b1a807b106c1e4805508a619ac083403986560acc30d808f078e03d408182cd310a0e943bc87b30966079c0fc800f0c2a125c03c4033805600e41928361215100aeb57979723e9003e19583c901ee58f40158ce7078a02fc0f396a50fbe0bfc1b9861909d21934202937318e610dc1d287790f6654bc0d394d332d6146c451987f14ba1af401e8a5b00b6114c0078c8b13f204d4b57402b86e60084b5286190fbe13c43068c8f07920bfc1958ce703ce02fc1e280f70056023c043823f0722093407d80f1086e0e9440480d90ef21ecc6658cb510c254bc259805b034e296c0a2813510da488c04e85d524f100ae0108c8f07920cac07b83c5017e079c67396a50fbe0bfc30683730c32084c202937318e600cc0158437074a1de43d9952f096a036c0d38cb732d6146c45186bd007a124c02d84b71636322c0a289a9133227444d089cb3032270a0a2d3ff2f2e205486b82d705d6455a07bc54f0a9203dc335827881cf039c5ce40cf8e8e1d4414b409981324d1a03cc0cf00f104ee6048bad0a662e5a09ccb87120e2de205bc0b71a7504ce37b86eb09de13b4b95835f01e615d4101412f93be121208bd3172a9620a2063d6a11cd102ee5c4814d16f502be5d3842d1721018eb54863900c6050a004c009181202bc5e6800717de29e437f87e312ce206c04081990826186c1d181a51b7a188c74240af87b629e2056c42108bd002600386ff0fc6257498b80ad015e337cce393b50c5e06d400481a4815f2eb44578b96815b257498b96e50842671c3118963121e117c0a98b972ac207f2003c6ff0fc6001c6088965124228cc5ee4007900a1bfc613871b017602b45db80c71742001c21080af1712106c1e28ce7022e13f40ff8b5305de0a4a057cbed100a02ec613871b0dfe02b40638ba1000e10845db842716de048c5fd85630186101c05798150646005caac41238c7215b41898279102e62ca003c805184e1c6c37f873b017602b45db800716a6031c5d081c517da045c5c4840705da0c8c4f18bfb0c4604ea08bcbed132e543c0ff8c1911c22f2a063c805184e1c6c37f80bb015a2bc45db40bb980e201437f8c27278a2f72057cbb7302a257498b833f100a309c39d80bb180e186c20e80af03065aa409940bb900a309c20e8bb7302a257498b948117f64d3c4b289210dfe10045b78ad517420c8c203871b16a6045c21b82d9183e1a243cc8d10815b0084c94840317f6030c3e78bdc814f10740f1409b8566006a048c3c506561ecc21b990280c71e1c19a81230615006e30d801b1016051200dd92900125a942ed880510162e7c1dd83d318463a6c09c8e4d025d002631c96a50c9a05442ed98d10c3664a4189827902b2079c34185d90bba201470d86eb0dee1b8cc53873b0fbe002420d81a908b211740d684491a6e1bfc45f801b294202b4b3786a5095e149c664815d1c4e0f3200dc40305d2268c6158c910aa629e2004c73b1c361bac37b86e3314e065c04898f3094a57f40318861014e028c0438e6108d2111400d809b0d4a12bcaeb8cc90a4e16b41e680092452480405d8b30814f0ab4063820900a9018e03198de81231cec70d86eb0dee1b8cc5381970326029c3d886bd0122069c13880f702aa0c3c229815a82bb1cec35e922682ab1cec35e815518722cfc4f590bf051e1f1a07bc05501ee040a048c73b0d7a02440e88489093a0dacafe8ca1089e0b9c0adcc2b02aa4b5a0acc1510e7618e4b52815903ca19f49bd85b282b318e40a8861b314e19ec31c856d11d216ccc1a840c82ab30e42988cde82a31cec30d8144828f11045ef41458c725a94b54846d2f1e076ca2941438f6a0aba09dc18f03060fc2098c41f0862078438a80cb04c609c425840af98462e245a986ff015d0486c4280bf06a5039674c921b01ca437a08fc16107ee5d8208bc267204e0fd208ac7910c5226ec2b289d3063e37041d5836b11ce6452089c7630eca1b4a086c1df173d042e3168bfa82130acc17f4105957219544ed4103865e082a080d0f121920d1c87140ff88fe1f8a07ec7430e92085207dc08f010e2af402a83ff1a2d03e65aa8b3d08522ce207bc3d707aa015207ac251049a0da2078c25b14fd03b60bc804481d715943148dc1129e5092074c96312e24c7a070c8e711d64c5c4b1931e81af0cd48da40cd9c0248dc1a4928e81274acc94391ab24d20334883404d87fa5594108400d8e221452005c093101605e402c831906360c4418b880708ce117423184530e8e200c3a885b9095237940bc842f14a6002c37986f708b61a7c00685a10b32191c1f3860b14460b6c252400d803230ac39583f8801712a42678179085e1444005801508b6085416d869f094a2654006804d06d1002e0bc85a10b32191ca4a87df3056065c00598f28127035c401809281af) (ReplayFast.packedGroup 6 0x4be5c88c6527a625bc40c952517ad023e5c8879d0fd6046c0d2808f00121364097842518c9048620d8105024104be097813181da2f5a097c80717b604bc5d3842709b22e42097c80717b606246ca8b9082372e445e7812f12ba4c5c4058bdb026220145ef879d126a188c40480090bde159408d83368263202c5ed812f12ba4c5c5c88ba7115e20145ef412f985e354a095c6ff12ca25744909317281a1fd4a2384f717b210845e882d916bd01f60958e1d00fa060c097895d27c656042898809012504be09598272a4a55bc5a6412b825e30bc0988635025504c63f5951d0f3a32444038b9e825f25749f199b3025715945c8879d2a3a188c08d94b5185e55bc5dd8bdb1b72046208dc41307c6258c4ae931727a62d7c6328433281e545c5bc83390322065439595b9145a2f6208ccb43167a1e74a85410da78e2ef46f1956f17d636e45a24109979e2e4c3ce956712de2064a92893317cd041e4b288d917262e445c78e4517350416159880907d6201c0d28105176a30145f58517282e532c3cc896f183a13dc0488b6c820b202415986ff01da2f9c28c8c0119122f5a07bc7eb058a03da081c2b30fd602943c88103020a0b1415441058dfe1c6c3c88c2f12ca258c4ae8921121e4c5c3f7862303ce09f46cd4103814a1e441598c0517d6542c5ed40ff8f2216f4b5f84ac81fb2db45da999b170d03ee399804681ef06fc61740f58fbe0f2408440d18332188204ac0ef03aa219ca22809501a214bcc0540ed9cda1212007c485078a106c4ca861f02624dcc1b6832b0fbe026c09083a1074a1de4007402f805e265a070c0e10b05039ec7a8a6f319d037e1f7896f080e35d4a0c9332809704bc02540db812239a45c440ab84d2109c394941e80ab121c47084f903fe6602029c1a51b7a2f74cbb8c06808f200c003c805034a200405280070c461fe40238b9f17b603045f58dbd019a664c0298642808f20040038623014a20140d280ab2d76011ca0883db0dca03b406f4047814a036c02a88b3015e061426d8be6800f20143fe964d0f5a011c00340ab900220140d280f1172202bc05587fd01ce190a078c8f1034903b60d285370dfe30bca1e896512ce36f42e685cf1242206c4d089a5168a131432d82f905f64ffa073c0a5172202bc5e78bd300a6118409c40df97a22f3c99f895f185d036e5c98b91039e2e52066cb87014a52ec21e8bc912a209cc40c932516a1001e43a80c101ce22cc05794f3000d03060868c22813b04d404e9300817720044028413274a012c03e932b0c86024e3c68284808f069405587af0126011c3d180bb0b8616fc6b140bb8f5e2cf402387af0f1e1dec21a841307f606645cb870d0c4a03fa049c77b012502c606f9324815710d420987a30ef60feca8b87ab100606640588c07180a300c0558b648163200c0c1877b0126011c2fc890d12ce5012049c4352a61011e3d787ab0f461eb43bd84352a62200c0498b3d190631fc64086ff015630b4a6a956b080630dc02387e481570884ac540938f46200c04980a5800e308a049c7ab0f5a2fdc40187af0f5a024c0528ca9074e35b2052c80301261eb45fc87ad0e022d8a049c77b08265352047c6290551006e00d84370245018e031801a806300c460496a5179a202c0a38c24806319cc33d808f17be2fbc2b285bd0cfe202c6128c2f12c6257447593e30b061604c77812908fa060c0e5851b0fda11c422e84492bfa0ba4018408f97de15942de8bcd14e252d40c1896512c623644758583025219fc0e4880b016a0304c9a40318e7616f433f81c52d522fbc5b88c090dfe15943f1896512c6221c47585830252072405a81cb083a100c1328b54805300c4014814b0f01022614481a4810f0ccc1fd4079882a0e8a02bcbbd179e31c45f5405597522ed45d381cf175501165b18b7111422db201fcb3d16e62e4c5c783e9173500f642481a480734ad485591b721e602c48c44033a56a2bdc95b402f883e02fc107820d00661cc4396823710061bb4324841f100e0cac1ae9885074a1de401c8745062e621437586992e6a069c30b8929034a218455c8ea3020a16e401740398366119cb4a4033883e083409083c5075e33a422a841f062e0f1405f8803100e00e4b4a8b150dea00f419480ab001a00fc019884d008900fe13a820d035618843248056807b107c18b80392d2a1bd458a83c5041a04841d78ce9017e200c40387130ea60b742238045035600f41cc8a630256046c23b86aa807b0cac1d287790c92185c223892910ea00ba01cc41f062e02fc401820f100e1c4c0d2803f0f6600e401e875a8073594c01c403f8e26200c14d8649062e107c05f820d100e000c01e985b002a03f408d8119014a11e401a403d888e00e60e08044806705d4076402b81762dd2009c0cd1cf9003e1f08303007a09f408d839900060c343a0843708360f241b68805078a0dcc40584530d7a003c00983370125004e229880b0d7a322c20d899503ce0cfc32695850c1e184498682770706069c03c803309e617a4009920f06c2334494d400f878a114c08d83990e820c0c40586bd19160f8401e827d00060c3465a836d0836079c402833f06e6192c33586670072003c430803f0c2a01540d39501113600aa01fc05b261a0e0c5568145007e26a497492e30b22466201ec4370836079cafe94d306a2)))) (q (q (ReplayFast.packedGroup 6 0x1424b0a40398e22067c14b802b8c8e005200cc02d000a1874403880b1bca1d1c3ac84630e22114c2dc87b50052004c0cf8297002a5ebc064401388ba201c00c4005900e202c6f2875908ba118c401802d0e220c4418d845308ce139c6a580d5000a3684583800b0396004c3da8029033e0066049959e80270c6418b802d08ba1c443ac8d4b08c60c4418d80d5100e202c6f28467000a2c1c005836703a2072c229801910065e3c61583392b9208d4009803b00bd0016401880b0c8e00b438887591a96200c403846708ba202c273874708c60c5c18884530fbe59dc04084e932d2001415381a703ee0a04240801303f600ac0288142805b114c22e802d0eb2201c4058de5015e1fac18b83110636119c64a8039145202840058647160d00e6016845d06220c6c2298c9500720ce43f08759100e202c6f280af062e0c64233862101a2117c03a9993033a4cac1fd804d31be08d43b9877b038e228c1db82d11a92016c64d85b70eaa0074bf08aad113600fc1c080490a5e4ffc24c80b28073114c22e802d100e202c05787eb08ce04ac324845e806f158c070402d8eb2201c4058de5015e1fac22e831706220c6c2298467005a028cb1380371c6e022c273800b18f6317c6158c8f0566191a01bc7510e8e118c188802d2c4e1d64403880b1bca02bc3f5845d062e0c642338037185600e4514800b160d00e600a87eb0c4206ac30382cd042a01a46478211003a18bc3de4037805a1d64403880b1bca005406787510e8e118c22e83170622114c2338019004618840d585b90c0a181c10a8481050207dc676805d0056014446d402d815e1fac405880708ba114c233802d1bca1d6400a831706220c6c3a3875105160b6c0e681c70c42002c4248023191e03ec07a8c2a805b1d64403880b1bca117418b831b08ce00b4310872f145203cc0e6800b0ea20212016c759100e202c6f280af0fd6117418b83110636114c23385ef0fbe118c3a387550ea20a2c16d808b039a18042ff8215006e2b6c07d8039185610141cf813d03ee023401684930f8e314a07dc7eb191e101436d8c3911ee01da057c80708a603ec31188030236117c53c845d01f6188c08d845308be04b4403880b1bca0c5c2b6881731be119c18d831101aa02bc3ef880306320acc8d18131006e05240e880590c0e118c18b845308ce5b641ee874710920854a4a81f700a20ac2098c7b51cea1a7c2dd84ab0f0102be2b687df10060c5c4038467038e02bc53c800b006e21243da88e918c104b6405880315f5046e07d8623023504ae31084e68237202c22e83170622201c18d84671bca18845148759160e036400540fb901603ea042c08505b503ee4038de5100600745e68c2717de36f4a5d40f388ba0c5c23395ed0786073204bc0971741038e92292b901c6464c0a0913e81730b340bb8444816f02dc69740b1aaaa2ed2057c14f16a90006439944506860a4400080b880e71cec406406580ca01ca056d13f2372482415c8dc280a72ee40298b54812f2e545cb8b3d01622dca047cba314da2e52029c40910e1012e68389731501011e29884dd12ca257446c88dd12424c5cc1c84fb058210fc63893df281a0afc226884306790076029804b003a06945e7804717be22845e8808f00fa2f4a047c04b26560074029804717be30bc4ae931700962e44b6893d90842188c22f82c4808f00740d28053179e012c21a80bb1722011c07d8b5f17b20ecc4008bdc80a7014c4038bda80a72f3c5ed804b07c60074029880317be0b1404b895d262e023c0c48c6527a62e42047c01d00a62f6c5ee8dbd0c46200c1628bdf0f22023c0258b79087a4cac5c84097809652d41ed8bba811f012c0568ca280a72f745ed805310062f7a029c01d1b7a012c3c8951d17a637dc3f7872928262d7a025c04b015e014c4008bde80a7012c5c88ba715aa023c5bc404b803a2f3c02580c7100620045ed8bdd06ae025c5ec87610f2a02445e88b7933aa014a063c437056e0dcc00e81a5174e26744cc8bdf018e2f74403813107a21ea45ed8dfd16f2035c37f88a1185e0c8c2038bd112ca25740958029125a24849a78623058a03cc16c856d0c2e2f640c186890f320fd4688826d04d6159c2b4881110fa253411181bc818f00740d28dbd0f22031c5ec8d5917ad031e04888f316f22d0c0638bd6812f00746de95bc80972e9c5af804b17be109ca0a8c8d16862de44cb8e6d17ad012e5e7804b17a2200c5ed8c2f12c620047eb8bdc80972f3c4018bdb185e25749a78439174e2d7c0258b790646101c1d48183195e2004029c01d034a200c5ed8c2f12c623ac5e98565025a259c40d895d27c6243c4ce899917ba014c4b485fb297e506c29f854127fe0ed43df404b88721f741e28097063a012a00ec80b17b61bfc00e811b100a2f7c6fe812f16f204d45d3967908020c8c4b2896316be248400d843705b22f4c5ec86890f3224ac5e74135803a046c4028bdf26562f4c03e8bce803b046c404880b100a2f7c6fe80c317b61bfc00e932b0312609c19b8b7919562d0a00ec80917ba202c4028bdf1bfa030c13e8bd117b61bfc5d3813516f2101c00e85e3070e2d7c311833717b2629cc4a4135901620145ef880901862f745e88bdb090a2f3c0ff85c11bbe2f5a097c8090205011e21d8737008d023e0478bdb0fd604bc1f1880719bd) (q (ReplayFast.packedGroup 6 0xf43868b5280a301c4c13803f172e0074c1393c71bc601445c74071807e01043f583210f3a007416287270fde25c44b78819296a09cc5e0955b1256043202fc7eb003a580cce8403f8082104c995941303320f6c1d1862300be00fc5c7849916821c34ae1403fa96a257498b803f27a62d8459c83e916d1017e0d2828300de5044210841303320e8c31183db26562e3cae187051789010602f8b5700e201045bf932b16e64f4c4b78819010209cc47b8b76810355bc59d404180e2017c0208403034a1fac2898081190a609cada8b3b03060b22040cb570e524fcc5bd407180be1fac03481a516ae01c401e8b890fb625bc40c9525170501c6617895d262e3a2400e405f8082069402f8b75191e1024aae8b7700df044400e405f8082100cc1293ef16e6060ca09879d16fe144c9904041834a01045c4805f17061c14a43896512ba248498b806f16ea14cc5b98437007a1c6ca428b7d05b22e14193801c80df06940208b8900be0054a098b7e80bf2d5c01e8b830dfe522c5ba9487077a25945b98921304e2cec17984c516f1010602f800100e22d5c037870b0e1a2ddc59d93e700822dd2038c06f0e161c345bb955d167501be3c8804d0349017e3c881a50dfe01362c7801c807717f400e402d84de1f7c026803b00be00e4037802d2bfa260c099899100e101f6393801c80f3391c00e40758e76029a003c73b025d0006000800680af1cec02b402f805e001a022c73b008901c6a88800680df087c00340118022001a02fd42b000d01764c6800680b707b400340598d5e001a028cdb9000d013e14e8006809b0a5400340499286001a01ec807000d00ee398800680731c4c00340359006001a019c80b000d00b63ad8006800b066439d800518121bfc0c18bef0fc625749f198ef003900ae401800480532d94b528b5c800b0014003402781e20072011c5c5022900863ae8112803f202c052401b833201e200ac1270039001e0038bea801f2064aad8944801b16fcadf810f27ae25dc47a80ef2d19002e0748117128e2574aad4007801e00540038c25001625749a7800d0f1e1e6c3cc879117f2307461183d1020a2e1c00f8b6d086e4c3cb1882330e6a035c01484cb145a09ec1c2400d92ba4c5c0038c25001a37f43f7400d800e309400680198c5e007200ac007184a002c1f18b9f03021e74007895d262e37f43f8400faa4a305a005c007001a30945da800b173e1e74a0b8c05001e25bc40c94b507b62f22007c007184a00340058b9f0f3a505c6028bb528260d52005cbb5304e06246364007803a001c4008c22800f003c5cf800d0c9a1edc6de818503be002c21a80070dda5464066400f801e005404f8b86802b00340078bf91002308c00e83730026101c05d8bb480271e5431585bf0ac61f9ca95896512c6237447588f50682160c9eb86d70da20f6408f400f8872003c602801d001a193440099bd195e64241598c2316da060c5c38dbd002632cc20398750751004e00694bb0c3a2f22007c00d0c9a17bc00e828932ee24344b38801184636f43f3956f07da100c5a88129017e609c058400d834a00344028413184a00846028809184636b403e8bf8801b20245da8c2301822014612800d170e101c3f380fd12c63f5c5fc801b180a665c063400d9846040c1b68bf9025236b4c7a8c0511d6003c4b194b51791002e6598088800b30bc00e880510c60692000c311100e114c233802d0e22200c3ac874710163794002861d000206ac009800d2aca30ac323801500460a2c005400d80260034002802d0c3a201c4058de50eb2118c401831708a6119c00c85b90c8a24a40118027012e21d41bd91a480330c4418d80d9002600340028001035600b430e8807101637943ac845d10060c5c188845308ce002c00c83fb0c8e573a00ccc2b191e00ca009c00d000a00040d5802d0c3a202c3a3875908ba118c4018711062e0c442298467080a021c064828b0016323c323803c801b00042298d49310a4e4c0b68485074201bc02c4001805a001430e8807101637943ac845d08c6200c18b831106320c6c22984670026006419c8c951336086411a8001038e0fec287833b0c8e0b1400680e5289e02b4424802705be0d14642400d858a038c07c8c8508161ef2000c0190fc21d1c016871108a6117419c813f042a09fc00283170632118c4cd8219069e0c4400982350636325430e8807101637943aa87591006119c0d781911146003401a848f08de01646b581570c8e0b14000817301c600ac58680b6805747245978101012a1da2000c0231092009c16f809d19b2013c410922b0002427a00cc02d000a1874403880b1bca1d1c3ac845d08c6200c388831706220c642338019007200ac18040398622004c01680050c3a119c2298319100e0c5c401846308ba1d643a3880b1856006469182350c8e0b1470280e2803318746f281c70a0a0d9c00c4013805a001430e8807101637943a3875908ba118c40183170622114c23380bf0026071c04385050033191c3888015054e0b1464787bd1cf1004e22e80bf005a001430e8807101637943aa87470eb2118c401831706220c642298467035e589c45180190afa00ec01c8339027e0654038801330d2003401a86471252357c239846f0046212401382df0f1a02741a2804f045a1c241ce92648077047409280c9073e) (ReplayFast.packedGroup 6 0x2a00bc689001a00046048027007a309c3c98bef001a00045c5800b1b7a15941a08963264a1f9c5aa982700d500565be8b6301222fda008cbab080e2df2005c02b0002002c5aa80151d222e2a005c0190002069420e800b002201741ed94110dfe30bc5e6845312ca007415588d92329004600a800117162e8c20e800b177200445e6955d01962dc403288130091004600081a50e1652d4030896516e223641848e5b007214ec60d805517dd002e00e801500022e8c00c841d002e07fc0d2801b00461f8c4b288d90022002c01e4011834a00642f780010012004405a93470041008e385802180f62f3200dc00116e200545c58bb900ca204c365803d01a5005e0ff828300022e2c0d282b7282655745dc806b179a005c38594b512ca258c46c892111320d2c71c8c27075a00f400e871d0132131200cc001002a009c01e8c271922034c0008c09034a0b14a6d8bee802b00040068027002a2ee401e8c91000255ac01e8c27081e0cb45f78dbd00322d54c51952100220b840d380b880331c34b6040158002003401383e3007a29e2006c027006900060d2800100171bfc6178965124201e2000c019002a00b419f81a50036008c010800b00022d145f0870d282a10241008b610e4202445f44001834a00b400a80190036008c19f8021001600f443a80c30002100c20480bf168e04a43168036800300840d2802d002a006400d80230fce257498b80010d921c340218b468003069400c87e712ba02ac01680150036008c19f8021001600f4000862d02162d8c0488bf71ab22fd2000c1a50fce259c40d8019005a005400d8023067e0084005803d10ea030c1e280012af21964210957280170f8c5c98b9500ee2cf43cd862d0b7e26e42b1870d19de00340054021834a00b400a80190036008c0178b93172a2e6c3cd862d0ac61c14010957907ca002a011c3e305662e6ca92802312ba4c5c3f5801d020e3a24027806480471c141f18077003a01d42c7402197361c14026401b834a00641d88425007a30643828c752b85006600a802d034a006400d8b8d17520acc5d5879b114218b401e80e91c1e2eda00dc015005a000c0d287eb065a06242078b93003600f45d08dbd004228845ce89ab281a1aec5cd4021831255ac5ac8003065a006c01e8ba10fd632443948b951bee010a00dc5ef0fd6002445083df1729006601680192ad6006c5b0804127a5006e0108015005a1fac324801a8043069400a802d2ad60cb43ce800307be288400e862f079e25bc40c9525034a1e74074890f284a306200cc1a500321e7400e87270fde25bc40c9525176100560168021004600ec00a8bad172e55ac3f387f716c90056011801480770f8c01180210fd6005409d40238042069401183e3007600fc0f48b97084a136401e403f87c606943f585132a7a532c6a28b8f12de01dcaae806510fd00ee5c98be3084a010443f40238042069401f803b171a1e74011403b807e00b401081a52ad600ec5ac879d282e2d8201dc02d007600fc28981a50e5200f42cd81832aca108443f93f3008325bc40c952517cd00fe016803b00422eb45cb956b16ca4f4c041803c80770084016803b175a2e5cab58b6501ba4f4a01dc02d034a1fac648803b007e628ca9081830842242201fd56b0fd63244a0b8b9316c22d14214870d19b500ee3f58c910047505c5d44021805a06940c48021175a0054201803b176e008c5d4403b807a378c00e4021804200ec01681a5007e1f9c4ae80ab16ca2d8437d8b6e807f1fac01e81050dfe522c0224021805a008401e87a9024208ac07b4021880600ec0108c0716ca1e4406e94fe804300b40d2851300422dbc5f68729084e4fca010c7912a52008c01093210bea2d84025870517cd00ee01683c5034a00ec01e803f0806102405f805b16922d4c0118b44807f010401f87e6808300ec01e802d012206946018c1f0f2203ac5f4403f92ba4c5c3f58070807700b421b832b00760484c0b403b8fd601ca016c7eb008200fc028802d00761dd45d6813b0fce2b244b28b65124623cc5a48e69180100ee01f8041034a01643f3895d262e01bc023803d00762b245b7879100bd00ee01d8bb6808f06940168059008e01bc3f3895d262e2594491801d0c5e1c9c41f87ef00ea00f45a980db183101d63f5803d192101be3f3896512420202023c041034a01643f3802d0fd601bc56a8ac900fa29b40428075008d021604788f316c5011e38d86ff12ba4c5c4b28921003a18bc744804708422e3c16c8b5c80fb0694020806f159201643f3895d262e00b401f803d003a18bc41f8e8916de23cc062406f8506069401f807d00de2e9203ec03f034a016400e862f107e2edc03a803c80b300b401f8041034a100c306840b080e01bc5d2807501961c547158001009227f41b8960100b101c6162940c805b00b401f804100e250344b788190fce54942038bb080e300640d2402d834a006401f8041034a2ecc06f81370842101c56a8b9d00a2300c3f3896512ba248498b8071169e0c2403e878f005a0206519801c80fb01f43f74071808207ac60a4051807e010400e81271bc6101c01e8bb7332e2ea201fc041034a1fac01f8051003a0b140408127081601c408c8b4481031c9c5a4870d0816163cb3a879d0f32301c054803d0a6e02f2038ce1d03064c842cd93eb0f22))) (q (ReplayFast.packedGroup 5 0x7c00280031716001c00886ff1a220082008c0010f2a00365fe96a508822f32003c00500022fbc60486ff003a07bc5fe8031185e1bfc64486230e3a259449080010e7a14b40f3840c800b002c00280090e36000400f87910dfe000c00e800716fe003425683cb09ca25942108637125a24845be81f32d4a2e145bb82d90a62019c5ab80bd304e2cea006c003000a001c5bf80010016007c004801d0f224cac04193a9276a108403481230021001e000800b003e0014004871b0dfe001c15a9675080e102c006932b1761001e000800b00060014004801d0c6e001c203840b001a4cac30d80110f1a018a006cbad304e2d22003c01d0c6e0004005801f0006001400480070e361e4437f84ad079625944b18421125a24840f9800d08020c8c4c58bf5002a00a400982d9180500562988dae80271bfc00096a516ba0b645e3400d8002002c00f8005001212b44b2892d0dfe007449081f311ba0f2c21086370c461c6c0068bad17562ecc2b696a50f6a0b645d28b5b01fe14c463884dd0b620afc294400d895a259449686ff003a24840f98373304e4cac5a489e10151001e00e871b0f221bfc0008be3001a12b41e584e512ca108431b892d12422f840f996a517d2015c16c8b61165a0bcc003400d96f64cac03640058e360004005801f0f221bfc0018005003a542c31a8b7b2cea101c20580079752609c5a240058002002c003801e80070004005801f000600140068009000f0074ccb8108800b106c0c48791067e000405f8129001a001c0028c2f12ca258c4ae892d11d64c5cc7a93a91756108421383a132fa0052006c033000100160c48ba919ce07fc1958001000e2f845f386ff0f221a1c0b58ddf078224d434b98af0b16258c48e882907ca12b2001c0010016007c00185ef013600cc004815f17fa1e5420d8ce703fe377c60d40038006106c67381ff2686306a001c33f17de30242b280010016007c0198c2f12ca24844eb896303b2308448788eb000629e4196840f01ce2ff4002828680172024000c00d0002306c00580ed001a0004009807f1811004e00680011716002c009818326562ee4035832300361f9c36782f48027002c000800d002e3084013803d002615b43d980190f1a06c200cc00d00022fbc013803d184e36f4009801d034a188ca5d96771799004e0068001003201ac00e8bfd1716002c1b981a517de004c0e786a280434cac5dc401b801a00045c5832307c6005c610800b00a613ac4798b70802f003400d8001002e01ac6138793034a1f2c2e28bee80370034000801700d600f425689651242069401e800d0002007429b80251835005e00b8019a656) (q (ReplayFast.packedGroup 1 0x2c00f800517de2e2c0038ba31922034c00483210aca003c4a887ba800f001400386871835001e00e8001000a2fbc00380110ac60032008c0010016) (ReplayFast.packedGroup 0 0x56000401980030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37447 : (runProg 6 (evenMask 217) (s37447,get4 s37447 0) p37447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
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
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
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
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h52 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37447 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u96 Z3297 96) 128),Z6533,(R u1 Z4 1)⟩,⟨Z882,Z4170,(R Z7451 u52 52),Z882⟩,⟨Z1499,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1499,Z1499⟩,⟨Z2323,(R Z5694 u114 114),Z2323,Z2323⟩⟩,⟨⟨(R u68 Z166 68),Z3503,Z6758,(R u68 Z166 68)⟩,⟨Z1070,(R Z4382 u106 106),(R Z7678 u46 46),Z1070⟩,⟨Z1720,Z5161,Z1720,Z1720⟩,⟨(R u128 Z2500 128),Z5834,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z377 68),Z3729,Z7028,(R u68 Z377 68)⟩,⟨Z1205,(R Z4628 u114 114),(R Z7835 u52 52),Z1205⟩,⟨Z1952,(R Z5334 u114 114),Z1952,Z1952⟩,⟨(R u53 Z2756 53),Z6142,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z595,Z3942,Z7243,Z595⟩,⟨Z1358,(R (R Z4945 u15 15) u79 79),Z1358,Z1358⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5494 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2941 121),Z6318,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3351,(R Z6562 u52 52),(R u65 Z24 65)⟩,⟨Z935,Z4226,Z7480,Z935⟩,⟨Z1553,(R (R Z5050 u15 15) u79 79),Z1553,Z1553⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5728 u103 103),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z202 65),Z3581,Z6823,(R u65 Z202 65)⟩,⟨Z1115,Z4488,(R Z7716 u52 52),Z1115⟩,⟨Z1787,Z5194,Z1787,Z1787⟩,⟨(R Z2637 u52 52),Z5958,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,(R Z7080 u52 52),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4678 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1984,(R Z5381 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6190,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7280,(R u78 Z679 78)⟩,⟨Z1389,(R (R Z4963 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2221,(R Z5543 u106 106),Z2221,Z2221⟩,⟨(R u57 Z3014 57),Z6362,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3388,Z6634,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),Z4287,(R Z7527 u46 46),(R u4 Z973 4)⟩,⟨Z1594,Z5087,Z1594,Z1594⟩,⟨(R Z2448 u103 103),(R Z5760 u106 106),(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R Z254 u14 14),Z3632,(R Z6874 u46 46),(R Z254 u14 14)⟩,⟨Z1143,(R Z4538 u103 103),Z7756,Z1143⟩,⟨(R u4 Z1833 4),(R Z5260 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u114 114),Z6008,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R Z514 u15 15),Z3830,(R Z7148 u46 46),(R Z514 u15 15)⟩,⟨Z1291,(R (R Z4909 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2050,Z5416,Z2050,Z2050⟩,⟨(R Z2883 u64 64),Z6238,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7400,(R u78 Z696 78)⟩,⟨(R Z1419 u32 32),(R (R Z4994 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2245,(R Z5572 u114 114),Z2245,Z2245⟩,⟨(R u128 Z3083 128),Z6426,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3445,Z6680,(R u4 Z146 4)⟩,⟨Z1018,Z4336,(R Z7608 u46 46),Z1018⟩,⟨(R u96 Z1649 96),(R Z5140 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2483 128),(R Z5796 u114 114),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3691,(R Z6944 u52 52),(R u4 Z339 4)⟩,⟨Z1174,(R Z4578 u106 106),(R (R Z7792 u46 46) u52 52),Z1174⟩,⟨(R u53 Z1885 53),(R Z5292 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R Z6086 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3875,Z7197,(R u4 Z557 4)⟩,⟨Z1330,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨Z2083,(R Z5469 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6282,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4125,(R Z7430 u46 46),(R u78 Z797 78)⟩,⟨Z1444,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1444,Z1444⟩,⟨Z2278,(R Z5669 u106 106),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6486 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3309 96) 128),Z6541,(R u1 Z10 1)⟩,⟨Z891,Z4178,Z7458,Z891⟩,⟨(R u62 Z1509 62),(R (R Z5035 u15 15) u79 79),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2334,Z5704,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z170 68),Z3534,Z6779,(R u68 Z170 68)⟩,⟨Z1082,Z4390,Z7688,Z1082⟩,⟨Z1734,(R Z5166 u114 114),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5843,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z387,Z3735,Z7038,Z387⟩,⟨(R u96 Z1210 96),Z4638,(R Z7846 u52 52),(R u96 Z1210 96)⟩,⟨Z1963,(R Z5357 u114 114),Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6150,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4056 u15 15) u79 79),Z7248,(R (R Z620 u14 14) u15 15)⟩,⟨Z1370,(R (R Z4949 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2189,Z5502,Z2189,Z2189⟩,⟨(R u121 Z2945 121),Z6330,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6582,(R u65 Z28 65)⟩,⟨Z943,Z4250,(R Z7486 u52 52),Z943⟩,⟨Z1571,Z5058,Z1571,Z1571⟩,⟨Z2404,(R Z5733 u103 103),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z212 65),Z3586,(R Z6837 u52 52),(R u65 Z212 65)⟩,⟨Z1122,Z4502,(R Z7721 u52 52),Z1122⟩,⟨Z1799,Z5213,Z1799,Z1799⟩,⟨Z2658,Z5972,Z2658,Z2658⟩⟩,⟨⟨Z440,Z3786,(R Z7114 u46 46),Z440⟩,⟨(R u57 Z1251 57),Z4694,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2000,Z5389,Z2000,Z2000⟩,⟨(R u53 Z2821 53),Z6202,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4085 u15 15) u79 79),(R (R Z7288 u46 46) u52 52),(R u78 Z684 78)⟩,⟨Z1393,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1393,Z1393⟩,⟨Z2228,Z5551,Z2228,Z2228⟩,⟨(R u121 Z3029 121),Z6378,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨Z88,Z3415,(R Z6646 u52 52),Z88⟩,⟨(R u4 Z984 4),Z4295,Z7554,(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5096 u114 114),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z5768 u106 106) u114 114),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u78 Z269 78),Z3639,Z6898,(R u78 Z269 78)⟩,⟨Z1154,(R Z4554 u106 106),(R Z7763 u46 46),Z1154⟩,⟨(R u68 Z1853 68),(R Z5265 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6020,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z529,Z3840,Z7164,Z529⟩,⟨Z1305,(R (R Z4913 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2067,Z5445,Z2067,Z2067⟩,⟨(R u128 Z2896 128),Z6252,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4104 u15 15) u79 79),Z7408,(R u78 Z700 78)⟩,⟨Z1423,(R (R Z4998 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2256,Z5585,Z2256,Z2256⟩,⟨(R u128 Z3089 128),(R Z6442 u52 52),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R (R Z6694 u46 46) u52 52),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4348 u114 114),(R Z7630 u52 52),(R u53 Z1038 53)⟩,⟨(R u96 Z1653 96),(R Z5145 u103 103),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2487,(R Z5803 u114 114),Z2487,Z2487⟩⟩,⟨⟨(R u4 Z346 4),Z3708,Z6966,(R u4 Z346 4)⟩,⟨Z1179,Z4592,(R Z7810 u52 52),Z1179⟩,⟨(R u117 Z1905 117),Z5297,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),Z6110,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3879,Z7209,(R u4 Z564 4)⟩,⟨Z1336,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1336,Z1336⟩,⟨(R u57 Z2093 57),Z5474,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6296,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),Z4133,Z7435,(R u1 Z814 1)⟩,⟨Z1459,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1459,Z1459⟩,⟨(R Z2292 u106 106),(R Z5674 u114 114),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6500,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6549,(R u1 Z14 1)⟩,⟨Z911,Z4188,Z7468,Z911⟩,⟨(R u96 Z1528 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2344,(R (R Z5713 u103 103) u106 106),Z2344,Z2344⟩⟩,⟨⟨(R u68 Z174 68),Z3546,Z6788,(R u68 Z174 68)⟩,⟨Z1093,Z4418,Z7694,Z1093⟩,⟨(R Z1760 u106 106),Z5174,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5851,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3758,Z7068,(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R Z4651 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1971,(R Z5366 u103 103),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6158,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4066 u15 15) u79 79),(R Z7261 u46 46),(R u78 Z631 78)⟩,⟨Z1377,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1377,Z1377⟩,⟨Z2198,(R Z5526 u114 114),Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z6338,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z6594 u52 52),(R u65 Z32 65)⟩,⟨Z958,Z4257,(R Z7510 u52 52),Z958⟩,⟨(R u96 Z1580 96),Z5072,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2412,(R (R Z5738 u103 103) u114 114),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z219 65),Z3594,Z6845,(R u65 Z219 65)⟩,⟨Z1126,(R (R Z4514 u103 103) u106 106),(R (R Z7728 u46 46) u52 52),Z1126⟩,⟨Z1815,Z5221,Z1815,Z1815⟩,⟨Z2663,Z5986,Z2663,Z2663⟩⟩,⟨⟨(R Z462 u14 14),Z3801,(R Z7124 u46 46),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),Z4708,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,(R Z5397 u114 114),Z2033,Z2033⟩,⟨(R u117 Z2836 117),Z6214,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4090 u15 15) u79 79),Z7304,(R u78 Z688 78)⟩,⟨Z1403,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1403,Z1403⟩,⟨Z2236,Z5556,Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R Z6394 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3422,(R Z6660 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4312,(R Z7576 u52 52),(R u68 Z1004 68)⟩,⟨(R u96 Z1640 96),Z5108,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2461,(R (R Z5775 u106 106) u114 114),Z2461,Z2461⟩⟩,⟨⟨(R Z303 u15 15),Z3645,Z6914,(R Z303 u15 15)⟩,⟨Z1160,(R Z4563 u106 106),Z7782,Z1160⟩,⟨(R u68 Z1860 68),(R Z5273 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6050,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z543,Z3859,Z7182,Z543⟩,⟨Z1316,(R (R Z4917 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2073,Z5450,Z2073,Z2073⟩,⟨(R u128 Z2900 128),Z6262,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4109 u15 15) u79 79),Z7414,(R u78 Z704 78)⟩,⟨(R u96 Z1427 96),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2264,(R Z5656 u103 103),Z2264,Z2264⟩,⟨Z3094,Z6462,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3488,Z6719,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4365,Z7647,(R u117 Z1056 117)⟩,⟨(R u65 Z1692 65),(R (R Z5151 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z5815,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z353 4),Z3716,Z6989,(R u4 Z353 4)⟩,⟨Z1183,Z4606,Z7820,Z1183⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6122,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3883,(R Z7223 u46 46),(R u68 Z580 68)⟩,⟨Z1340,(R (R Z4936 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u121 Z2125 121),Z5480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z6304,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4144,(R Z7440 u46 46),(R u65 Z840 65)⟩,⟨(R Z1470 u61 61),(R (R Z5021 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2308,Z5683,Z2308,Z2308⟩,⟨(R (R Z3233 u61 61) u64 64),Z6510,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R Z6556 u46 46),(R u65 Z20 65)⟩,⟨(R Z916 u114 114),Z4206,(R Z7475 u46 46),(R Z916 u114 114)⟩,⟨(R u96 Z1537 96),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2376,(R (R Z5719 u103 103) u114 114),Z2376,Z2376⟩⟩,⟨⟨(R u1 Z181 1),Z3566,Z6800,(R u1 Z181 1)⟩,⟨Z1103,(R Z4474 u106 106),(R Z7703 u52 52),Z1103⟩,⟨Z1765,(R Z5182 u114 114),Z1765,Z1765⟩,⟨(R Z2585 u58 58),(R Z5861 u114 114),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z3762,Z7076,(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),Z4672,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1975,(R Z5375 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2807 53),Z6174,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z7270 u52 52),(R u78 Z635 78)⟩,⟨Z1385,(R (R Z4959 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2216,(R Z5534 u103 103),Z2216,Z2216⟩,⟨(R u57 Z3010 57),Z6350,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3382,(R Z6614 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R Z4274 u106 106),(R Z7520 u52 52),Z967⟩,⟨(R u96 Z1586 96),Z5081,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2428,(R Z5749 u103 103),Z2428,Z2428⟩⟩,⟨⟨(R Z249 u14 14),Z3606,Z6864,(R Z249 u14 14)⟩,⟨Z1130,(R Z4526 u103 103),Z7738,Z1130⟩,⟨(R u4 Z1822 4),Z5231,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,Z5994,Z2709,Z2709⟩⟩,⟨⟨(R u78 Z472 78),Z3826,Z7132,(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R (R Z4904 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,(R Z5403 u114 114),Z2042,Z2042⟩,⟨(R Z2857 u103 103),Z6224,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4094 u15 15) u79 79),Z7367,(R u78 Z692 78)⟩,⟨(R Z1415 u32 32),(R (R Z4978 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2240,Z5567,Z2240,Z2240⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z6410,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3428,(R Z6668 u52 52),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4326 u103 103),Z7591,(R u68 Z1012 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5132 u114 114),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3675,Z6936,(R (R Z332 u79 79) u103 103)⟩,⟨Z1165,(R Z4573 u106 106),(R Z7787 u46 46),Z1165⟩,⟨Z1865,Z5284,Z1865,Z1865⟩,⟨(R u53 Z2732 53),Z6070,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3866,Z7192,(R u4 Z548 4)⟩,⟨Z1326,(R (R Z4922 u15 15) u79 79),Z1326,Z1326⟩,⟨(R Z2079 u103 103),(R (R Z5458 u103 103) u114 114),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2905 128),Z6274,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4118 u15 15) u79 79),(R Z7421 u52 52),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1433 96),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2273,(R Z5665 u106 106),Z2273,Z2273⟩,⟨Z3098,Z6474,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3495,Z6734,(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4374,Z7673,(R u117 Z1064 117)⟩,⟨(R u65 Z1703 65),Z5157,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2496 128),Z5822,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3722,(R Z7018 u46 46),(R u68 Z367 68)⟩,⟨Z1195,Z4620,(R Z7827 u46 46),Z1195⟩,⟨(R Z1946 u46 46),Z5328,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2752 117),Z6132,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3902,(R Z7234 u46 46),(R u68 Z587 68)⟩,⟨Z1346,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1346,Z1346⟩,⟨Z2138,(R Z5488 u114 114),Z2138,Z2138⟩,⟨(R u121 Z2937 121),Z6310,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4162,Z7447,(R u65 Z851 65)⟩,⟨Z1495,(R (R Z5025 u15 15) u79 79),Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),Z5689,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 Z3243 128),(R Z6518 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u96 Z3299 96) 128),Z6537,(R u1 Z7 1)⟩,⟨Z885,Z4171,Z7455,Z885⟩,⟨Z1500,(R (R Z5031 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2325,(R Z5697 u114 114),Z2325,Z2325⟩⟩,⟨⟨(R u68 Z167 68),Z3505,Z6761,(R u68 Z167 68)⟩,⟨Z1076,(R Z4384 u106 106),Z7679,Z1076⟩,⟨Z1723,Z5162,Z1723,Z1723⟩,⟨Z2502,(R Z5838 u114 114),Z2502,Z2502⟩⟩,⟨⟨(R u68 Z378 68),Z3730,(R Z7031 u46 46),(R u68 Z378 68)⟩,⟨(R Z1206 u32 32),Z4630,(R Z7837 u46 46),(R Z1206 u32 32)⟩,⟨Z1954,Z5339,Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6144,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z599,(R (R Z4050 u15 15) u79 79),(R Z7244 u46 46),Z599⟩,⟨Z1361,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1361,Z1361⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5495 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2942 121),Z6322,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z6570,(R u65 Z25 65)⟩,⟨Z938,Z4228,(R Z7481 u52 52),Z938⟩,⟨Z1564,(R (R Z5051 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2401,(R Z5729 u103 103),Z2401,Z2401⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R Z6825 u46 46),(R u65 Z206 65)⟩,⟨Z1116,(R Z4489 u114 114),Z7718,Z1116⟩,⟨Z1789,Z5201,Z1789,Z1789⟩,⟨Z2639,Z5962,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7086,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z4682 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1986,Z5382,Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6193,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7283 u46 46),(R u78 Z680 78)⟩,⟨Z1390,(R (R Z4965 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2222,(R Z5544 u106 106),Z2222,Z2222⟩,⟨(R u121 Z3026 121),Z6366,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3390,(R Z6638 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z4290 u114 114),Z7528,(R u4 Z976 4)⟩,⟨Z1597,Z5088,Z1597,Z1597⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5761 u106 106),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u78 Z262 78),Z3633,(R Z6878 u46 46),(R u78 Z262 78)⟩,⟨Z1146,(R Z4542 u103 103),(R Z7757 u52 52),Z1146⟩,⟨(R u4 Z1836 4),(R Z5261 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u114 114),Z6010,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z515 u15 15),Z3833,(R Z7159 u46 46),(R Z515 u15 15)⟩,⟨Z1299,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1299,Z1299⟩,⟨Z2052,Z5424,Z2052,Z2052⟩,⟨(R u128 Z2890 128),Z6242,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4101 u15 15) u79 79),Z7401,(R u78 Z697 78)⟩,⟨(R Z1420 u32 32),(R (R Z4995 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2248,(R Z5573 u114 114),Z2248,Z2248⟩,⟨(R u128 Z3084 128),(R Z6433 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3446,(R Z6682 u52 52),(R u4 Z147 4)⟩,⟨Z1023,Z4338,Z7620,Z1023⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5141 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2484,Z5797,Z2484,Z2484⟩⟩,⟨⟨(R u4 Z340 4),Z3692,Z6956,(R u4 Z340 4)⟩,⟨Z1176,(R Z4580 u106 106),(R Z7801 u52 52),Z1176⟩,⟨(R u53 Z1887 53),Z5293,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2740 117),(R Z6094 u52 52),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3876,(R Z7198 u46 46),(R u4 Z560 4)⟩,⟨Z1331,(R (R Z4928 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u57 Z2086 57),(R Z5470 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),Z6284,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4126,Z7431,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1447,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨(R Z2289 u106 106),(R Z5671 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z6493,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u96 Z3310 96) 128),Z6545,(R u1 Z11 1)⟩,⟨Z892,Z4179,(R Z7459 u52 52),Z892⟩,⟨(R u62 Z1518 62),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2336,(R (R Z5708 u103 103) u106 106),Z2336,Z2336⟩⟩,⟨⟨(R u68 Z171 68),Z3540,Z6781,(R u68 Z171 68)⟩,⟨Z1087,(R Z4398 u114 114),Z7691,Z1087⟩,⟨Z1735,Z5171,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3737,Z7042,(R u1 Z389 1)⟩,⟨Z1212,Z4640,(R (R Z7849 u46 46) u52 52),Z1212⟩,⟨Z1965,Z5358,Z1965,Z1965⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6152,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4058 u15 15) u79 79),Z7251,(R (R Z621 u14 14) u15 15)⟩,⟨Z1372,(R (R Z4951 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2190,Z5505,Z2190,Z2190⟩,⟨(R u121 Z2976 121),Z6332,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z6586 u46 46),(R u65 Z29 65)⟩,⟨Z952,Z4252,Z7498,Z952⟩,⟨(R (R Z1574 u15 15) u32 32),Z5059,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2406,(R Z5734 u103 103),Z2406,Z2406⟩⟩,⟨⟨(R u65 Z213 65),Z3589,Z6839,(R u65 Z213 65)⟩,⟨Z1123,Z4504,(R Z7723 u46 46),Z1123⟩,⟨Z1805,Z5214,Z1805,Z1805⟩,⟨Z2660,Z5974,Z2660,Z2660⟩⟩,⟨⟨Z450,Z3787,Z7119,Z450⟩,⟨(R u121 Z1265 121),Z4696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2001,Z5390,Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6206,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4086 u15 15) u79 79),(R Z7290 u52 52),(R u78 Z685 78)⟩,⟨Z1394,(R (R Z4970 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2230,Z5552,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6382,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,Z6654,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z4298,(R Z7557 u46 46),(R u4 Z987 4)⟩,⟨(R u96 Z1637 96),Z5101,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5769 u106 106),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u78 Z274 78),Z3641,Z6904,(R u78 Z274 78)⟩,⟨Z1155,(R Z4556 u106 106),Z7773,Z1155⟩,⟨(R u68 Z1854 68),(R Z5267 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),(R Z6022 u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z535,Z3841,(R Z7165 u52 52),Z535⟩,⟨(R Z1310 u58 58),(R (R Z4914 u15 15) u79 79),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2068,Z5447,Z2068,Z2068⟩,⟨Z2897,Z6253,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4105 u15 15) u79 79),(R Z7409 u52 52),(R u78 Z701 78)⟩,⟨Z1424,(R (R Z4999 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2258,(R (R Z5653 u103 103) u106 106),Z2258,Z2258⟩,⟨(R u128 Z3090 128),Z6450,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,(R Z6702 u52 52),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z4352,Z7637,(R u53 Z1041 53)⟩,⟨(R u1 Z1663 1),(R Z5147 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2488 128),(R Z5806 u114 114),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3710,Z6976,(R u4 Z347 4)⟩,⟨Z1180,Z4596,(R Z7812 u46 46),Z1180⟩,⟨(R u117 Z1907 117),(R Z5298 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z6112,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3880,Z7212,(R u4 Z566 4)⟩,⟨Z1337,(R (R Z4932 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z5476,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4134,Z7437,(R u1 Z817 1)⟩,⟨Z1461,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1461,Z1461⟩,⟨Z2293,Z5676,Z2293,Z2293⟩,⟨Z3211,Z6501,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z6550,(R u1 Z15 1)⟩,⟨(R Z913 u114 114),Z4190,Z7469,(R Z913 u114 114)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5041 u15 15) u79 79),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2345,(R (R Z5714 u103 103) u106 106),Z2345,Z2345⟩⟩,⟨⟨Z175,Z3547,(R Z6789 u46 46),Z175⟩,⟨Z1098,Z4420,Z7699,Z1098⟩,⟨(R (R Z1762 u106 106) u114 114),Z5177,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5853 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3759,Z7071,(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R Z4652 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1972,(R Z5369 u103 103),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z6160,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4068 u15 15) u79 79),Z7262,(R u78 Z632 78)⟩,⟨Z1379,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1379,Z1379⟩,⟨Z2207,Z5528,Z2207,Z2207⟩,⟨(R u57 Z3001 57),Z6340,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z6602,(R u65 Z33 65)⟩,⟨Z961,Z4258,Z7513,Z961⟩,⟨(R u96 Z1581 96),Z5076,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2413,(R (R Z5739 u103 103) u114 114),Z2413,Z2413⟩⟩,⟨⟨Z225,Z3596,(R Z6846 u52 52),Z225⟩,⟨Z1127,(R Z4520 u103 103),(R Z7730 u52 52),Z1127⟩,⟨(R Z1816 u103 103),(R Z5224 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2665,Z5989,Z2665,Z2665⟩⟩,⟨⟨Z464,Z3803,(R Z7126 u52 52),Z464⟩,⟨(R u121 Z1274 121),Z4718,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,Z5398,Z2035,Z2035⟩,⟨(R u117 Z2843 117),(R Z6218 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4091 u15 15) u79 79),(R Z7305 u52 52),(R u78 Z689 78)⟩,⟨Z1404,(R (R Z4974 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2237,Z5559,Z2237,Z2237⟩,⟨(R u121 Z3040 121),Z6402,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3424,Z6662,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4314,Z7582,(R u68 Z1006 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5114,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2463,(R (R Z5778 u106 106) u114 114),Z2463,Z2463⟩⟩,⟨⟨(R Z306 u15 15),Z3647,Z6933,(R Z306 u15 15)⟩,⟨Z1161,(R Z4564 u106 106),(R Z7783 u46 46),Z1161⟩,⟨(R u68 Z1862 68),(R Z5274 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z6054,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3860,Z7185,(R Z544 u79 79)⟩,⟨Z1317,(R (R Z4918 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2076,(R (R Z5454 u103 103) u106 106),Z2076,Z2076⟩,⟨(R u128 Z2902 128),Z6268,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z758,(R (R Z4110 u15 15) u79 79),Z7416,Z758⟩,⟨Z1429,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1429,Z1429⟩,⟨Z2266,(R (R Z5657 u103 103) u114 114),Z2266,Z2266⟩,⟨(R u128 Z3095 128),Z6466,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3489,Z6721,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4366,Z7649,(R u117 Z1058 117)⟩,⟨(R u65 Z1694 65),(R Z5153 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2492 128),(R Z5817 u114 114),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3718,Z6992,(R u68 Z361 68)⟩,⟨Z1186,Z4608,(R Z7821 u52 52),Z1186⟩,⟨Z1931,Z5306,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z6126,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3884,Z7224,(R u68 Z581 68)⟩,⟨Z1341,(R (R Z4937 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),Z6306,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4146 u103 103),Z7441,(R u65 Z843 65)⟩,⟨(R Z1471 u61 61),(R (R Z5022 u15 15) u79 79),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2310,Z5686,Z2310,Z2310⟩,⟨(R (R Z3234 u61 61) u64 64),Z6512,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z6557,(R u65 Z21 65)⟩,⟨Z917,(R Z4210 u103 103),Z7476,Z917⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u78 Z2378 78),(R Z5724 u103 103),(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u1 Z182 1),Z3570,Z6803,(R u1 Z182 1)⟩,⟨Z1108,Z4480,Z7707,Z1108⟩,⟨Z1770,Z5186,Z1770,Z1770⟩,⟨Z2613,Z5870,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3763,Z7077,(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R Z4674 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1976,(R Z5377 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2808 53),Z6176,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z644,(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7274 u46 46),Z644⟩,⟨Z1386,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1386,Z1386⟩,⟨Z2217,(R Z5535 u103 103),Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z6354,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3384,Z6618,(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,(R Z4275 u106 106),Z7522,Z968⟩,⟨(R u96 Z1588 96),(R Z5082 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2430,(R Z5753 u106 106),Z2430,Z2430⟩⟩,⟨⟨(R Z250 u14 14),Z3611,Z6869,(R Z250 u14 14)⟩,⟨Z1134,(R (R Z4530 u103 103) u114 114),(R Z7746 u52 52),Z1134⟩,⟨(R u4 Z1825 4),Z5234,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,Z5998,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z478 78),Z3827,(R Z7133 u46 46),(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),(R (R Z4905 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z5407 u114 114),Z2044,Z2044⟩,⟨Z2859,(R Z6226 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4095 u15 15) u79 79),(R Z7390 u52 52),(R u78 Z693 78)⟩,⟨(R Z1416 u32 32),(R (R (R Z4991 u15 15) u79 79) u103 103),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2241,Z5568,Z2241,Z2241⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),Z6414,(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3430,(R Z6674 u46 46),(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),(R Z4327 u103 103),Z7599,(R u68 Z1013 68)⟩,⟨(R u96 Z1646 96),Z5134,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5790 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3677,Z6939,(R (R Z333 u79 79) u103 103)⟩,⟨Z1167,(R Z4574 u106 106),Z7788,Z1167⟩,⟨Z1871,Z5285,Z1871,Z1871⟩,⟨(R (R u53 Z2736 53) u61 61),Z6074,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z551 4),Z3868,Z7193,(R u4 Z551 4)⟩,⟨Z1327,(R (R Z4923 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2080 u103 103),(R Z5459 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2908,Z6276,Z2908,Z2908⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4119 u15 15) u79 79),Z7424,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1435,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1435,Z1435⟩,⟨Z2274,(R (R Z5666 u106 106) u114 114),Z2274,Z2274⟩,⟨Z3102,(R Z6478 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3498,Z6740,(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),Z4376,(R Z7674 u46 46),(R u117 Z1065 117)⟩,⟨Z1706,Z5158,Z1706,Z1706⟩,⟨(R u128 Z2497 128),(R Z5823 u114 114),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3725,(R Z7020 u52 52),(R u68 Z371 68)⟩,⟨Z1198,Z4622,(R Z7830 u52 52),Z1198⟩,⟨(R Z1948 u46 46),(R Z5329 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6134,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),Z3915,Z7235,(R u68 Z589 68)⟩,⟨Z1347,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2140,Z5489,Z2140,Z2140⟩,⟨(R u121 Z2938 121),Z6312,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4163,Z7448,(R u65 Z854 65)⟩,⟨Z1496,(R (R Z5026 u15 15) u79 79),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),Z5690,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u128 Z3247 128),(R Z6520 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u96 Z3300 96) 128),Z6538,(R u1 Z8 1)⟩,⟨Z887,Z4174,Z7456,Z887⟩,⟨Z1505,(R (R Z5032 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2328,Z5701,Z2328,Z2328⟩⟩,⟨⟨(R u68 Z168 68),Z3506,Z6772,(R u68 Z168 68)⟩,⟨Z1077,Z4387,(R Z7682 u46 46),Z1077⟩,⟨Z1726,Z5164,Z1726,Z1726⟩,⟨Z2507,(R Z5839 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z379 68),Z3732,(R (R Z7032 u46 46) u52 52),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),Z4632,(R Z7840 u52 52),(R Z1207 u32 32)⟩,⟨Z1959,(R Z5352 u103 103),Z1959,Z1959⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6146,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z618,(R (R Z4052 u15 15) u79 79),Z7245,Z618⟩,⟨Z1367,(R (R Z4947 u15 15) u79 79),Z1367,Z1367⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5498 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2943 121),Z6326,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z6578,(R u65 Z26 65)⟩,⟨Z940,Z4238,(R Z7483 u46 46),Z940⟩,⟨Z1566,(R (R Z5053 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2402,(R Z5731 u103 103),Z2402,Z2402⟩⟩,⟨⟨(R u65 Z207 65),Z3583,Z6826,(R u65 Z207 65)⟩,⟨Z1119,(R Z4491 u114 114),(R Z7719 u46 46),Z1119⟩,⟨Z1790,Z5207,Z1790,Z1790⟩,⟨Z2646,Z5966,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z431 65),Z3782,Z7087,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4690 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1995,Z5383,Z1995,Z1995⟩,⟨(R u53 Z2819 53),Z6194,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7284,(R u78 Z682 78)⟩,⟨Z1391,(R (R Z4967 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2224,(R Z5548 u106 106),Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z6370,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3412,Z6642,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4291 u114 114),Z7536,(R u4 Z978 4)⟩,⟨(R Z1605 u79 79),Z5093,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2450 u79 79),(R (R Z5762 u106 106) u114 114),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u78 Z263 78),Z3635,(R (R Z6879 u46 46) u52 52),(R u78 Z263 78)⟩,⟨Z1150,(R Z4551 u103 103),(R Z7759 u46 46),Z1150⟩,⟨(R u68 Z1848 68),(R Z5263 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R Z6014 u46 46),Z2717,Z2717⟩⟩,⟨⟨Z517,Z3835,Z7160,Z517⟩,⟨Z1300,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1300,Z1300⟩,⟨Z2053,(R Z5425 u114 114),Z2053,Z2053⟩,⟨(R u128 Z2893 128),Z6246,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4102 u15 15) u79 79),Z7405,(R u78 Z698 78)⟩,⟨(R u96 Z1421 96),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2254,(R Z5576 u114 114),Z2254,Z2254⟩,⟨Z3086,(R Z6434 u46 46),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3469,(R Z6690 u46 46),(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),Z4340,Z7624,(R u53 Z1027 53)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5142 u103 103) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2485,Z5798,Z2485,Z2485⟩⟩,⟨⟨(R u4 Z341 4),Z3696,Z6964,(R u4 Z341 4)⟩,⟨Z1177,(R Z4586 u106 106),(R Z7804 u46 46),Z1177⟩,⟨(R u53 Z1888 53),Z5294,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),Z6106,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3877,Z7199,(R u4 Z561 4)⟩,⟨Z1334,(R (R Z4929 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u57 Z2089 57),(R Z5472 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R Z6286 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4127,(R Z7432 u52 52),(R u78 Z799 78)⟩,⟨Z1448,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1448,Z1448⟩,⟨(R Z2290 u106 106),Z5672,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z6494,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R Z3311 u126 126) 128),Z6546,(R u1 Z12 1)⟩,⟨Z895,Z4186,(R Z7464 u46 46),Z895⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5037 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2339,(R (R Z5710 u103 103) u106 106),Z2339,Z2339⟩⟩,⟨⟨(R u68 Z172 68),Z3543,Z6785,(R u68 Z172 68)⟩,⟨Z1088,Z4406,Z7692,Z1088⟩,⟨Z1736,(R Z5172 u114 114),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5847,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3739,Z7050,(R u1 Z392 1)⟩,⟨(R u96 Z1213 96),Z4646,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1966,Z5359,Z1966,Z1966⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6154 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4062 u15 15) u79 79),Z7254,(R (R Z622 u14 14) u15 15)⟩,⟨Z1373,(R (R Z4952 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2194,Z5507,Z2194,Z2194⟩,⟨(R (R (R Z2998 u106 106) u114 114) u126 126),(R Z6334 u46 46),(R (R (R Z2998 u106 106) u114 114) u126 126),(R (R (R Z2998 u106 106) u114 114) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R Z6588 u46 46),(R u65 Z30 65)⟩,⟨Z954,Z4254,(R Z7499 u52 52),Z954⟩,⟨(R (R Z1576 u15 15) u32 32),Z5064,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2407,(R Z5735 u103 103),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z214 65),Z3591,Z6842,(R u65 Z214 65)⟩,⟨Z1124,Z4510,Z7724,Z1124⟩,⟨(R Z1813 u103 103),Z5215,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,Z5978,Z2661,Z2661⟩⟩,⟨⟨Z456,Z3789,Z7120,Z456⟩,⟨(R u121 Z1268 121),Z4698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z5393,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6210,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4088 u15 15) u79 79),Z7301,(R u78 Z686 78)⟩,⟨Z1396,(R (R Z4971 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2233,(R Z5553 u114 114),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z6386 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,Z6656,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),Z4302,(R Z7561 u46 46),(R u68 Z999 68)⟩,⟨(R u96 Z1638 96),Z5103,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,(R Z5770 u106 106),Z2454,Z2454⟩⟩,⟨⟨Z277,Z3642,Z6907,Z277⟩,⟨Z1156,(R Z4561 u106 106),Z7779,Z1156⟩,⟨(R u68 Z1857 68),(R Z5270 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6030,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3854,(R Z7167 u46 46),(R Z540 u79 79)⟩,⟨(R Z1311 u58 58),(R (R (R Z4915 u15 15) u79 79) u114 114),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2070,(R Z5448 u114 114),Z2070,Z2070⟩,⟨Z2898,Z6254,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4106 u15 15) u79 79),Z7412,(R u78 Z702 78)⟩,⟨(R u96 Z1425 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2259,(R Z5654 u103 103),Z2259,Z2259⟩,⟨Z3092,Z6453,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3473,(R Z6704 u52 52),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),Z4354,(R Z7641 u52 52),(R u53 Z1043 53)⟩,⟨(R u1 Z1668 1),(R Z5148 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2489,Z5808,Z2489,Z2489⟩⟩,⟨⟨(R u4 Z351 4),Z3712,(R Z6978 u46 46),(R u4 Z351 4)⟩,⟨Z1181,(R Z4600 u114 114),(R Z7815 u52 52),Z1181⟩,⟨(R u117 Z1914 117),(R Z5299 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),Z6114,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3881,Z7220,(R u68 Z574 68)⟩,⟨Z1338,(R (R Z4933 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u121 Z2121 121),Z5477,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z6300,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4142,Z7438,(R u1 Z819 1)⟩,⟨Z1464,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1464,Z1464⟩,⟨(R Z2294 u106 106),Z5680,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3231,Z6502,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R Z6553 u46 46),(R u1 Z16 1)⟩,⟨(R Z914 u114 114),Z4194,(R Z7472 u52 52),(R Z914 u114 114)⟩,⟨(R u78 Z1532 78),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2346,(R Z5717 u103 103),Z2346,Z2346⟩⟩,⟨⟨(R u1 Z176 1),Z3548,Z6790,(R u1 Z176 1)⟩,⟨Z1100,(R Z4470 u103 103),(R Z7701 u46 46),Z1100⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5178 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5856 u114 114),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z3760,Z7072,(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z4662,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1973,(R Z5372 u103 103),Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R Z6162 u52 52),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4074 u15 15) u79 79),(R Z7268 u46 46),(R u78 Z633 78)⟩,⟨Z1381,(R (R Z4957 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2210,(R (R Z5532 u103 103) u106 106),Z2210,Z2210⟩,⟨(R u57 Z3002 57),(R Z6342 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z6606,(R u65 Z34 65)⟩,⟨Z964,Z4266,Z7517,Z964⟩,⟨(R u96 Z1583 96),(R Z5077 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2415,(R (R Z5742 u103 103) u114 114),Z2415,Z2415⟩⟩,⟨⟨Z228,Z3601,(R Z6861 u52 52),Z228⟩,⟨Z1128,(R Z4522 u103 103),Z7735,Z1128⟩,⟨(R Z1817 u103 103),Z5227,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2697,Z5990,Z2697,Z2697⟩⟩,⟨⟨(R Z466 u14 14),Z3806,Z7128,(R Z466 u14 14)⟩,⟨(R u121 Z1276 121),Z4720,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z5399,Z2036,Z2036⟩,⟨(R u117 Z2845 117),(R Z6220 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4092 u15 15) u79 79),Z7333,(R u78 Z690 78)⟩,⟨Z1409,(R (R Z4975 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2238,(R Z5560 u114 114),Z2238,Z2238⟩,⟨(R u121 Z3041 121),Z6406,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3425,Z6664,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4322,(R Z7584 u46 46),(R u68 Z1008 68)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5127 u103 103),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2472,(R Z5785 u106 106),Z2472,Z2472⟩⟩,⟨⟨(R Z328 u79 79),Z3649,Z6934,(R Z328 u79 79)⟩,⟨Z1162,(R (R Z4566 u106 106) u114 114),Z7784,Z1162⟩,⟨(R u68 Z1863 68),Z5281,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z6061,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3861,Z7189,(R Z545 u79 79)⟩,⟨Z1322,(R (R Z4920 u15 15) u79 79),Z1322,Z1322⟩,⟨(R Z2077 u103 103),(R Z5456 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2903 128),Z6270,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4112 u15 15) u79 79),Z7418,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1431 96),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2267,(R Z5662 u103 103),Z2267,Z2267⟩,⟨(R u128 Z3096 128),Z6470,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3491,Z6725,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z4367,Z7654,(R u117 Z1059 117)⟩,⟨(R u65 Z1698 65),(R Z5154 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z5818,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z365 68),Z3719,Z6995,(R u68 Z365 68)⟩,⟨Z1189,Z4612,Z7824,Z1189⟩,⟨Z1937,Z5309,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6129,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3885,Z7227,(R u68 Z583 68)⟩,⟨Z1342,(R (R Z4938 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u121 Z2128 121),(R Z5482 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z6308,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4150 u106 106),(R Z7442 u52 52),(R u65 Z845 65)⟩,⟨(R Z1472 u61 61),(R (R (R Z5023 u15 15) u79 79) u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2313,(R Z5687 u114 114),Z2313,Z2313⟩,⟨(R (R Z3235 u61 61) u64 64),Z6514,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6560,(R u65 Z22 65)⟩,⟨Z922,(R Z4214 u106 106),(R Z7477 u52 52),Z922⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5047 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u78 Z2383 78),(R Z5725 u103 103),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z186 1),Z3575,Z6811,(R u1 Z186 1)⟩,⟨Z1113,Z4482,(R Z7708 u46 46),Z1113⟩,⟨Z1771,Z5189,Z1771,Z1771⟩,⟨(R Z2634 u52 52),Z5914,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,(R Z7078 u46 46),(R u65 Z424 65)⟩,⟨Z1231,(R Z4675 u114 114),Z1231,Z1231⟩,⟨Z1978,(R Z5378 u106 106),Z1978,Z1978⟩,⟨(R u53 Z2809 53),Z6182,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z645,(R (R (R Z4079 u15 15) u79 79) u103 103),Z7275,Z645⟩,⟨Z1387,(R (R Z4961 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2219,(R (R Z5536 u103 103) u114 114),Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z6358,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3385,(R Z6622 u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,Z4278,Z7525,Z969⟩,⟨Z1590,Z5083,Z1590,Z1590⟩,⟨Z2433,(R Z5754 u106 106),Z2433,Z2433⟩⟩,⟨⟨Z251,Z3613,(R Z6870 u46 46),Z251⟩,⟨Z1135,(R Z4534 u103 103),Z7754,Z1135⟩,⟨(R u4 Z1827 4),Z5251,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u114 114),Z6002,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R Z490 u106 106),Z3828,Z7134,(R Z490 u106 106)⟩,⟨Z1282,(R (R Z4906 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2046,Z5411,Z2046,Z2046⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6228 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4096 u15 15) u79 79),(R Z7392 u46 46),(R u78 Z694 78)⟩,⟨(R Z1417 u32 32),(R (R (R Z4992 u15 15) u79 79) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2242,Z5569,Z2242,Z2242⟩,⟨(R (R Z3075 u58 58) u64 64),Z6418,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3441,(R Z6676 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4330 u106 106),(R Z7601 u46 46),(R u68 Z1015 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5135,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5792,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z334,Z3684,Z6940,Z334⟩,⟨Z1169,(R Z4575 u106 106),(R Z7789 u52 52),Z1169⟩,⟨(R u53 Z1874 53),(R Z5286 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6078,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3873,Z7195,(R u4 Z554 4)⟩,⟨Z1328,(R (R Z4925 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2081 u103 103),(R Z5465 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2920 57),(R Z6278 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4120 u15 15) u79 79),Z7428,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1438 96),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2275,(R Z5667 u106 106),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6482,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3500,(R Z6744 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4378 u103 103),Z7675,(R u117 Z1067 117)⟩,⟨Z1712,(R Z5159 u114 114),Z1712,Z1712⟩,⟨Z2498,(R Z5824 u114 114),Z2498,Z2498⟩⟩,⟨⟨(R u68 Z372 68),Z3726,(R Z7023 u46 46),(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),Z4624,(R Z7833 u46 46),(R Z1203 u32 32)⟩,⟨(R Z1949 u46 46),(R Z5330 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),Z6136,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3926,(R Z7236 u52 52),(R u68 Z590 68)⟩,⟨Z1349,(R (R Z4943 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2145,Z5490,Z2145,Z2145⟩,⟨(R u121 Z2939 121),Z6314,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z859,Z4164,(R Z7449 u46 46),Z859⟩,⟨Z1497,(R (R Z5028 u15 15) u79 79),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),Z5692,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3263,Z6524,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u96 Z3308 96) 128),Z6540,(R u1 Z9 1)⟩,⟨Z888,Z4175,(R Z7457 u46 46),Z888⟩,⟨(R u62 Z1507 62),(R (R Z5033 u15 15) u79 79),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2330,Z5702,Z2330,Z2330⟩⟩,⟨⟨(R u68 Z169 68),Z3531,Z6773,(R u68 Z169 68)⟩,⟨Z1078,Z4388,(R Z7685 u52 52),Z1078⟩,⟨Z1729,Z5165,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5842 u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z384,Z3733,(R Z7034 u52 52),Z384⟩,⟨(R Z1208 u32 32),Z4634,(R Z7843 u46 46),(R Z1208 u32 32)⟩,⟨Z1961,Z5356,Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6148,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z619,(R (R Z4054 u15 15) u79 79),(R Z7246 u52 52),Z619⟩,⟨Z1369,(R (R Z4948 u15 15) u79 79),Z1369,Z1369⟩,⟨(R (R Z2162 u46 46) u58 58),Z5500,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2944 121),Z6328,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z6581,(R u65 Z27 65)⟩,⟨Z941,Z4242,(R (R Z7484 u46 46) u52 52),Z941⟩,⟨Z1568,(R (R Z5055 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2403,(R (R Z5732 u103 103) u114 114),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z208 65),Z3585,Z6836,(R u65 Z208 65)⟩,⟨Z1121,Z4498,Z7720,Z1121⟩,⟨Z1791,(R Z5211 u103 103),Z1791,Z1791⟩,⟨Z2649,Z5970,Z2649,Z2649⟩⟩,⟨⟨Z436,Z3784,(R Z7091 u46 46),Z436⟩,⟨(R u57 Z1250 57),(R Z4692 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1998,Z5387,Z1998,Z1998⟩,⟨(R u53 Z2820 53),Z6196,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7287 u46 46),(R u78 Z683 78)⟩,⟨Z1392,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1392,Z1392⟩,⟨Z2225,(R Z5550 u106 106),Z2225,Z2225⟩,⟨(R u121 Z3028 121),Z6377,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3413,Z6644,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4294,Z7540,(R u4 Z982 4)⟩,⟨(R u96 Z1635 96),Z5095,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5764 u106 106),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u78 Z268 78),Z3637,(R Z6881 u52 52),(R u78 Z268 78)⟩,⟨Z1152,(R Z4552 u103 103),Z7760,Z1152⟩,⟨(R u68 Z1851 68),(R Z5264 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2718 u114 114),Z6018,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z518 u15 15),Z3837,(R Z7163 u46 46),(R Z518 u15 15)⟩,⟨Z1302,(R (R Z4912 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2055,Z5430,Z2055,Z2055⟩,⟨(R u128 Z2894 128),Z6250,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4103 u15 15) u79 79),(R Z7407 u46 46),(R u78 Z699 78)⟩,⟨Z1422,(R (R Z4997 u15 15) u79 79),Z1422,Z1422⟩,⟨Z2255,Z5583,Z2255,Z2255⟩,⟨Z3087,Z6440,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R Z6692 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4346 u114 114),(R Z7627 u46 46),(R u53 Z1032 53)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5144 u103 103),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2486 128),Z5801,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3707,Z6965,(R u4 Z345 4)⟩,⟨Z1178,(R Z4588 u106 106),(R Z7806 u52 52),Z1178⟩,⟨(R u117 Z1903 117),Z5295,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6108,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3878,(R Z7200 u52 52),(R u4 Z563 4)⟩,⟨Z1335,(R (R Z4930 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u57 Z2091 57),Z5473,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2928 57),Z6294,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4130,Z7434,(R u96 (R u78 Z800 78) 96)⟩,⟨Z1450,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1450,Z1450⟩,⟨(R Z2291 u106 106),Z5673,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z6498,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z6548,(R u1 Z13 1)⟩,⟨Z901,Z4187,(R Z7466 u52 52),Z901⟩,⟨(R u96 Z1527 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2342,(R (R (R Z5711 u103 103) u106 106) u114 114),Z2342,Z2342⟩⟩,⟨⟨(R u68 Z173 68),Z3545,Z6787,(R u68 Z173 68)⟩,⟨Z1090,Z4410,(R Z7693 u46 46),Z1090⟩,⟨Z1739,Z5173,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5849,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3756,Z7062,(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),Z4648,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1968,Z5362,Z1968,Z1968⟩,⟨(R u53 Z2763 53),(R Z6156 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4064 u15 15) u79 79),Z7259,(R (R Z623 u14 14) u15 15)⟩,⟨Z1375,(R (R Z4954 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2196,Z5523,Z2196,Z2196⟩,⟨Z2999,(R Z6336 u46 46),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z6592,(R u65 Z31 65)⟩,⟨Z956,Z4256,Z7509,Z956⟩,⟨(R (R Z1578 u15 15) u32 32),Z5066,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2409,(R Z5737 u103 103),Z2409,Z2409⟩⟩,⟨⟨(R u65 Z218 65),Z3593,Z6843,(R u65 Z218 65)⟩,⟨Z1125,Z4512,(R Z7727 u46 46),Z1125⟩,⟨(R Z1814 u103 103),Z5217,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,Z5982,Z2662,Z2662⟩⟩,⟨⟨(R Z461 u14 14),Z3792,Z7123,(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),Z4706,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,Z5396,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z6212,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4089 u15 15) u79 79),Z7302,(R u78 Z687 78)⟩,⟨Z1398,(R (R Z4972 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2235,Z5555,Z2235,Z2235⟩,⟨(R u121 Z3038 121),Z6392,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3420,(R Z6658 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4310,(R Z7564 u52 52),(R u68 Z1002 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5106,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2459,(R Z5773 u106 106),Z2459,Z2459⟩⟩,⟨⟨(R Z302 u15 15),Z3644,Z6910,(R Z302 u15 15)⟩,⟨Z1158,(R Z4562 u106 106),(R Z7780 u52 52),Z1158⟩,⟨(R u68 Z1859 68),(R (R Z5271 u106 106) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6042,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3858,(R (R Z7168 u46 46) u52 52),(R Z541 u79 79)⟩,⟨(R Z1313 u58 58),(R (R Z4916 u15 15) u79 79),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2071,Z5449,Z2071,Z2071⟩,⟨(R u128 Z2899 128),Z6256,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4108 u15 15) u79 79),Z7413,(R u78 Z703 78)⟩,⟨(R u96 Z1426 96),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2261,(R Z5655 u103 103),Z2261,Z2261⟩,⟨Z3093,Z6454,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3475,Z6716,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),Z4358,Z7646,(R u117 Z1053 117)⟩,⟨(R u65 Z1689 65),(R Z5150 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2490 128),Z5810,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3713,Z6979,(R u4 Z352 4)⟩,⟨Z1182,Z4604,(R Z7819 u46 46),Z1182⟩,⟨(R u117 Z1917 117),(R Z5302 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),Z6118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3882,Z7221,(R u68 Z577 68)⟩,⟨Z1339,(R (R Z4934 u15 15) u79 79),Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z5478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6302,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4143,Z7439,(R u1 Z825 1)⟩,⟨(R Z1469 u61 61),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,(R Z5681 u114 114),Z2295,Z2295⟩,⟨(R (R Z3232 u61 61) u64 64),Z6508,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6554 u46 46),(R u1 Z18 1)⟩,⟨(R Z915 u114 114),Z4198,Z7474,(R Z915 u114 114)⟩,⟨(R u78 Z1534 78),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,(R Z5718 u103 103),Z2347,Z2347⟩⟩,⟨⟨(R u1 Z180 1),Z3550,(R Z6791 u52 52),(R u1 Z180 1)⟩,⟨Z1101,(R Z4472 u103 103),Z7702,Z1101⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5179 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z5859 u114 114),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z3761,Z7074,(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),Z4670,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1974,(R Z5373 u106 106),Z1974,Z1974⟩,⟨Z2806,(R Z6164 u52 52),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4076 u15 15) u79 79),Z7269,(R u78 Z634 78)⟩,⟨Z1384,(R (R Z4958 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2212,(R Z5533 u103 103),Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R Z6344 u52 52),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z6610,Z35⟩,⟨Z966,(R Z4270 u103 103),(R Z7518 u46 46),Z966⟩,⟨(R u96 Z1584 96),Z5079,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2418,(R Z5747 u103 103),Z2418,Z2418⟩⟩,⟨⟨Z244,Z3603,Z6863,Z244⟩,⟨Z1129,(R Z4524 u103 103),Z7736,Z1129⟩,⟨Z1818,Z5228,Z1818,Z1818⟩,⟨Z2698,Z5992,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z467 78),Z3823,Z7129,(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),Z4726,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,Z5402,Z2038,Z2038⟩,⟨(R u117 Z2847 117),Z6222,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4093 u15 15) u79 79),Z7353,(R u78 Z691 78)⟩,⟨Z1410,(R (R Z4976 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2239,(R Z5566 u114 114),Z2239,Z2239⟩,⟨Z3052,Z6409,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3427,(R Z6666 u52 52),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4324,(R Z7586 u52 52),(R u68 Z1010 68)⟩,⟨(R u96 Z1643 96),Z5131,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5787 u106 106),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3651,Z6935,(R (R Z329 u79 79) u103 103)⟩,⟨Z1163,(R Z4570 u106 106),(R Z7785 u52 52),Z1163⟩,⟨(R u68 Z1864 68),Z5282,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6062,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z546,Z3862,Z7191,Z546⟩,⟨Z1325,(R (R Z4921 u15 15) u79 79),Z1325,Z1325⟩,⟨(R Z2078 u103 103),(R Z5457 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2904,Z6272,Z2904,Z2904⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4117 u15 15) u79 79),Z7420,(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1432 96),(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2268,(R Z5664 u106 106),Z2268,Z2268⟩,⟨(R u128 Z3097 128),Z6473,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3493,Z6733,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4368,(R Z7663 u46 46),(R u117 Z1062 117)⟩,⟨(R u65 Z1700 65),(R Z5156 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2494 128),Z5819,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3721,Z7006,(R u68 Z366 68)⟩,⟨Z1192,Z4618,(R Z7825 u52 52),Z1192⟩,⟨(R Z1945 u46 46),Z5326,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6130,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,Z7232,(R u68 Z586 68)⟩,⟨Z1343,(R (R Z4940 u15 15) u79 79),Z1343,Z1343⟩,⟨(R Z2131 u106 106),Z5484,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2936 121),Z6309,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4158,Z7444,(R u65 Z849 65)⟩,⟨(R Z1473 u61 61),(R (R Z5024 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5688,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),Z6516,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z6561 u52 52),(R u65 Z23 65)⟩,⟨Z924,Z4222,(R Z7479 u46 46),Z924⟩,⟨(R u78 Z1543 78),(R (R Z5048 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2389 78),(R (R Z5726 u103 103) u114 114),(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R u1 Z193 1),Z3579,Z6815,(R u1 Z193 1)⟩,⟨Z1114,Z4487,(R Z7710 u52 52),Z1114⟩,⟨Z1782,Z5191,Z1782,Z1782⟩,⟨(R Z2635 u52 52),Z5954,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,Z7079,(R u65 Z427 65)⟩,⟨Z1235,(R Z4676 u114 114),Z1235,Z1235⟩,⟨Z1982,(R Z5379 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2810 53),Z6186,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4080 u15 15) u79 79) u103 103),(R Z7279 u46 46),(R Z651 u79 79)⟩,⟨Z1388,(R (R Z4962 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2220,(R Z5538 u103 103),Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z6361,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3386,Z6630,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4282,Z7526,Z970⟩,⟨Z1592,Z5084,Z1592,Z1592⟩,⟨Z2439,(R (R Z5755 u106 106) u114 114),Z2439,Z2439⟩⟩,⟨⟨(R Z253 u14 14),Z3620,(R Z6872 u52 52),(R Z253 u14 14)⟩,⟨Z1137,(R Z4536 u103 103),(R Z7755 u46 46),Z1137⟩,⟨(R u4 Z1831 4),Z5257,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2714 u114 114),Z6006,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z493,Z3829,Z7142,Z493⟩,⟨Z1288,(R (R Z4907 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2047,Z5414,Z2047,Z2047⟩,⟨(R (R Z2881 u52 52) u64 64),Z6234,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4098 u15 15) u79 79) u114 114),(R (R Z7393 u46 46) u52 52),(R u78 Z695 78)⟩,⟨Z1418,(R (R Z4993 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2243,Z5571,Z2243,Z2243⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),Z6422,(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3443,Z6678,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4332 u106 106),Z7602,(R u68 Z1016 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5138 u103 103) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2481,Z5795,Z2481,Z2481⟩⟩,⟨⟨(R u4 Z335 4),Z3689,Z6943,(R u4 Z335 4)⟩,⟨Z1172,(R Z4576 u106 106),(R Z7791 u46 46),Z1172⟩,⟨(R u53 Z1879 53),Z5288,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z6082,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3874,Z7196,(R u4 Z555 4)⟩,⟨Z1329,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1329,Z1329⟩,⟨Z2082,(R Z5466 u106 106),Z2082,Z2082⟩,⟨(R u57 Z2921 57),(R Z6280 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4122,Z7429,(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1439 96),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,(R Z5668 u106 106),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6484,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3501,Z6745,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4381 u106 106),(R Z7676 u52 52),(R u117 Z1069 117)⟩,⟨Z1718,Z5160,Z1718,Z1718⟩,⟨(R u128 Z2499 128),(R Z5827 u114 114),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z373 68),Z3727,Z7024,(R u68 Z373 68)⟩,⟨(R Z1204 u32 32),(R Z4626 u114 114),Z7834,(R Z1204 u32 32)⟩,⟨(R Z1950 u46 46),Z5333,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6138,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z592 68),Z3938,Z7242,(R u68 Z592 68)⟩,⟨Z1355,(R (R Z4944 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2151,Z5493,Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6316,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z864,(R Z4166 u114 114),Z7450,Z864⟩,⟨Z1498,(R (R Z5029 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2322,(R Z5693 u114 114),Z2322,Z2322⟩,⟨(R u128 Z3295 128),(R Z6526 u52 52),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37447 ok37447)
