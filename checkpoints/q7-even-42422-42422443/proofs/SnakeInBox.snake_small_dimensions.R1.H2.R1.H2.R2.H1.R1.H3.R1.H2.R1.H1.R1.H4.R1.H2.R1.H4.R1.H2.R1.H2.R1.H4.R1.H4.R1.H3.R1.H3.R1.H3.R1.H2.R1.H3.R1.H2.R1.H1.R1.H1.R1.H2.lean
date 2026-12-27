import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s12698 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8117396131735627300876) (lf 286725) (lf 286725)) (lf 104466155389082) (lf 8389533805) (lf 11677319196)) (node (node (lf 2214731791) (lf 8117396137233185439766) (lf 2214731791) (lf 2214731791)) (lf 8486430125394151096454) (lf 14020088513050138345532) (lf 11677958190)) (node (node (lf 51129237020685) (lf 7010591507102250238000) (lf 51129237020685) (lf 51129237020685)) (lf 101553310987325458780586000) (lf 3424599) (lf 126458870415456)) (node (lf 8707709976289488486564) (lf 17114603727) (lf 12214902838) (lf 1008918473160163404))) (node (node (node (lf 303109) (lf 8117315068041846112270) (lf 303109) (lf 303109)) (lf 8389107741) (lf 7449927759) (lf 94563637493788)) (node (node (lf 83572884127876) (lf 8117396139432208695322) (lf 83572884127876) (lf 83572884127876)) (lf 15638012103) (lf 3178761) (lf 12214550582)) (node (node (lf 94569275629700) (lf 7969876248729490063420) (lf 94569275629700) (lf 94569275629700)) (lf 51132995510293) (lf 3457381) (lf 1144008871808237612)) (node (lf 131404458762415) (lf 15101272225) (lf 15436128358) (lf 113258019897422))) (node (node (node (lf 1106053) (lf 6789122476433113088020) (lf 1106053) (lf 1106053)) (lf 140200551866551) (lf 7584161841) (lf 112156226453532)) (node (node (lf 10268893333) (lf 7010555469509138186272) (lf 10268893333) (lf 10268893333)) (lf 51132458639373) (lf 3457325) (lf 123158993305676)) (node (lf 3825606697) (lf 1008925627905540248) (lf 3391859) (lf 112156226453556)) (node (lf 3691421747) (lf 130857454854310) (lf 95666437783598) (lf 126450683117658))) (node (node (node (lf 11476787339) (lf 7969840197942238478356) (lf 11476787339) (lf 11476787339)) (lf 401441) (lf 8523800679) (lf 11543461932)) (node (node (lf 18143888236557) (lf 8560280130087163756576) (lf 18143888236557) (lf 18143888236557)) (lf 8707854109071898083468) (lf 3547567) (lf 16107044948)) (node (lf 3959775243) (lf 68725718605853) (lf 3408255) (lf 927841584434233398)) (node (lf 104465954168982) (lf 1007727) (lf 112159112331340) (lf 5903651734897633214476)))) (node (node (node (node (lf 1597573) (lf 8117459182130410602508) (lf 1597573) (lf 1597573)) (lf 4094124061) (lf 7315693613) (lf 13690830876)) (node (node (lf 3288473613) (lf 6493974574551758274586) (lf 3288473613) (lf 3288473613)) (lf 4899528773) (lf 17114710206) (lf 688180)) (node (node (lf 6509830173) (lf 7674728336952530599984) (lf 6509830173) (lf 6509830173)) (lf 132506252353741) (lf 3342681) (lf 15435874404)) (node (lf 8707709976289488437388) (lf 1843297) (lf 13691314252) (lf 112156897656908))) (node (node (node (lf 1351813) (lf 8117450176030667472910) (lf 1351813) (lf 1351813)) (lf 12685099180) (lf 7449731119) (lf 139646432870428)) (node (node (lf 84023517546404981246148614) (lf 8117450182627737239578) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 14564335817) (lf 3326217) (lf 139650191573046)) (node (node (lf 88859811120685952419553286) (lf 8117540273311982485564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 48934106488855) (lf 3424615) (lf 918829987535618094)) (node (lf 8781505959783715651750) (lf 827491) (lf 1089660) (lf 117653784674388))) (node (node (node (lf 1384581) (lf 7969714097152671875092) (lf 1384581) (lf 1384581)) (lf 1144019321196298414) (lf 132507191877809) (lf 6040485916)) (node (node (lf 10805780629) (lf 6936804522011184791584) (lf 10805780629) (lf 10805780629)) (lf 114912724082829) (lf 3424565) (lf 13825114190)) (node (lf 11879653543) (lf 104576584816600607743361050) (lf 3449251) (lf 113255738097716)) (node (lf 33538930286613) (lf 13282160193960348811304) (lf 8321925125) (lf 1144040757645852762))) (node (node (node (lf 1155085) (lf 7969849205141493235732) (lf 1155085) (lf 1155085)) (lf 13356277955) (lf 7986798647) (lf 139649520484396)) (node (node (lf 33537051025429) (lf 6936804524210208047140) (lf 33537051025429) (lf 33537051025429)) (lf 12322920480632667160590) (lf 3440973) (lf 123159664394326)) (node (lf 11745452171) (lf 68725987057741) (lf 1105948) (lf 100063880314934)) (node (lf 3825655861) (lf 811051) (lf 8926298196) (lf 8117261023746805940236)))) (node (node (node (node (lf 1204363) (lf 5903633721598635327502) (lf 1204363) (lf 1204363)) (lf 68723570860085) (lf 16175177933) (lf 737308)) (node (node (lf 1812111379) (lf 8117288053041151606810) (lf 1812111379) (lf 1812111379)) (lf 5973286981) (lf 8389533793) (lf 15435874356)) (node (node (lf 15033704600) (lf 8117540266714912718896) (lf 15033704600) (lf 15033704600)) (lf 1080987069898670280) (lf 3473755) (lf 131956831289446)) (node (lf 34637904994319) (lf 6510288977) (lf 1106004) (lf 1144026463994675276))) (node (node (node (lf 319495) (lf 5903651739295679725588) (lf 319495) (lf 319495)) (lf 1564735) (lf 16175194287) (lf 927843783054671900)) (node (node (lf 1677910037) (lf 8560280126788628873242) (lf 1677910037) (lf 1677910037)) (lf 6107537483) (lf 3227927) (lf 123157785346106)) (node (node (lf 8486322021408760414342) (lf 8117504245614475083838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 118761685827734) (lf 3359083) (lf 963865983809404974)) (node (lf 3288719405) (lf 13134568226422340206628) (lf 783720902088310828) (lf 8322236500))) (node (node (node (lf 1646761) (lf 6789149498030877360148) (lf 1646761) (lf 1646761)) (lf 516153) (lf 132506789224625) (lf 123151745499164)) (node (node (lf 14563942553) (lf 8560136014899087638560) (lf 14563942553) (lf 14563942553)) (lf 121510062301325) (lf 3473719) (lf 131955220676686)) (node (lf 12416524453) (lf 53332555817037) (lf 3391869) (lf 1144031961552699444)) (node (lf 11363464596172608782356) (lf 16175145161) (lf 100064484622390) (lf 8117206980551277395980))) (node (node (node (lf 112159649513604) (lf 8117504222524730900500) (lf 112159649513604) (lf 112159649513604)) (lf 918844288368394372) (lf 1777849) (lf 113261375242286)) (node (node (lf 51131384569883) (lf 8117360117232259432486) (lf 51131384569883) (lf 51131384569883)) (lf 14027448463) (lf 3440975) (lf 139652339056726)) (node (lf 90673421238059478307651620) (lf 51132995575837) (lf 131948911755269) (lf 1035927976699265078)) (node (lf 94905178124558541550665770) (lf 1941707) (lf 131948912345093) (lf 7010483400919983849484)))) (node (node (node (node (lf 1597587) (lf 6493947546356924235790) (lf 1597587) (lf 1597587)) (lf 4094074909) (lf 7584211047) (lf 16107044892)) (node (node (lf 10403111059) (lf 7010510430214329516058) (lf 10403111059) (lf 10403111059)) (lf 7047159881) (lf 1729451534465237088) (lf 102266795671606)) (node (node (lf 1351717) (lf 8117423177522647384120) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 3514795) (lf 17046683772)) (node (lf 105015240155307) (lf 15101305049) (lf 1106010) (lf 113258019848270))) (node (node (node (lf 1368199) (lf 7674539170375017906196) (lf 1368199) (lf 1368199)) (lf 4228309039) (lf 16040714415) (lf 102261292744732)) (node (node (lf 2214797333) (lf 6789149504627947126816) (lf 2214797333) (lf 2214797333)) (lf 927853687049044106) (lf 3244321) (lf 113263388508236)) (node (node (lf 7046766631) (lf 8560280149878373056580) (lf 7046766631) (lf 7046766631)) (lf 15101272279) (lf 3506539) (lf 102260621656116)) (node (lf 97318457409704) (lf 108203214782563847118798886) (lf 94566926483500) (lf 139646433460308))) (node (node (node (lf 10403029131) (lf 7969822183543728963604) (lf 10403029131) (lf 10403029131)) (lf 499761) (lf 1085498367650955440) (lf 139646433460252)) (node (node (lf 10403070090) (lf 7969930276531855818784) (lf 10403070090) (lf 10403070090)) (lf 8707854109071898132676) (lf 3473723) (lf 737364)) (node (lf 1400875) (lf 68725718605909) (lf 3506557) (lf 139646433263668)) (node (lf 31339772698647) (lf 1007725) (lf 102263507877946) (lf 6936642381429482881036))) (node (node (node (lf 95667109314694) (lf 7969714098252183502870) (lf 95667109314694) (lf 95667109314694)) (lf 56630687948871) (lf 1040507) (lf 123156980039726)) (node (node (lf 33537319477261) (lf 8560118003799113007142) (lf 33537319477261) (lf 33537319477261)) (lf 1712209) (lf 3342673) (lf 16107044954)) (node (lf 97318390243469) (lf 1835229) (lf 11677319173) (lf 102262903619642)) (node (lf 105015911211163) (lf 1663147) (lf 139647037456484) (lf 8117315066942334484492))))) (node (node (node (node (node (lf 1138821) (lf 8117414146134136815628) (lf 1138821) (lf 1138821)) (lf 1548349) (lf 7584194605) (lf 426012)) (node (node (lf 3288473615) (lf 8117423158830949711894) (lf 3288473615) (lf 3288473615)) (lf 8486466154191170060422) (lf 2089087) (lf 12214255668)) (node (node (lf 51131384569877) (lf 8117396151526836600880) (lf 51131384569877) (lf 51131384569877)) (lf 132505178595533) (lf 3211609) (lf 131956428636256)) (node (lf 8707655931444491223180) (lf 17114521807) (lf 12214919222) (lf 112158508220492))) (node (node (node (lf 565253) (lf 8117360104038119899150) (lf 565253) (lf 565253)) (lf 68723570810925) (lf 7449927727) (lf 102258474123292)) (node (node (lf 10000416900) (lf 7305757414586021543962) (lf 10000416900) (lf 10000416900)) (lf 14027399365) (lf 3227913) (lf 123157516910646)) (node (node (lf 1368103) (lf 8117450201319434911804) (lf 1368103) (lf 1368103)) (lf 12544200349672429731908) (lf 3506533) (lf 819749696221659180)) (node (lf 131403519221903) (lf 15101206689) (lf 15436144742) (lf 1144027563506221134))) (node (node (node (lf 1253511) (lf 6936696429023057936404) (lf 1253511) (lf 1253511)) (lf 140200551866543) (lf 7583965233) (lf 112158508154908)) (node (node (lf 10805780631) (lf 7674638256163890004000) (lf 10805780631) (lf 10805780631)) (lf 100344827939109294114947140) (lf 3522861) (lf 13691027532)) (node (lf 7046832169) (lf 12765696388745191374922) (lf 3424627) (lf 112156897542196)) (node (lf 3959857203) (lf 130857387475110) (lf 95666437914670) (lf 8322318426))) (node (node (node (lf 13624270987) (lf 8117414150532183326740) (lf 13624270987) (lf 13624270987)) (lf 4765294659) (lf 8523800663) (lf 123156845821996)) (node (node (lf 33537319477275) (lf 6789149506826970382372) (lf 33537319477275) (lf 33537319477275)) (lf 1695823) (lf 3227975) (lf 1015892)) (node (lf 11745468587) (lf 53332555767885) (lf 3506559) (lf 927841584836886582)) (node (lf 101167352037526) (lf 909387) (lf 1144026464464650316) (lf 6493947545257412608012)))) (node (node (node (node (lf 1138823) (lf 8117504218126684389388) (lf 1138823) (lf 1138823)) (lf 8389107771) (lf 8389501005) (lf 13825064988)) (node (node (lf 5435957261) (lf 6789122479731647971354) (lf 5435957261) (lf 5435957261)) (lf 5436416071) (lf 1040509) (lf 14362001460)) (node (node (lf 10625756950164750401552) (lf 8117450194722365145136) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 132506252353737) (lf 3359067) (lf 16107044964)) (node (lf 1433647) (lf 6510321753) (lf 13825064965) (lf 112158508269644))) (node (node (node (lf 1613957) (lf 5903633724897170210836) (lf 1613957) (lf 1613957)) (lf 1548474) (lf 16175194343) (lf 963870381587218460)) (node (node (lf 963853893275631750) (lf 8117459189826991996954) (lf 963853893275631750) (lf 963853893275631750)) (lf 15638077641) (lf 3244303) (lf 113262180548666)) (node (node (lf 127005875298467) (lf 8560280145480326545468) (lf 127005875298467) (lf 127005875298467)) (lf 12618104419557713788998) (lf 3457383) (lf 927837186387722286)) (node (lf 8781442908838841073806) (lf 843875) (lf 1106044) (lf 117656066375764))) (node (node (node (lf 1646725) (lf 8117288049742616723476) (lf 1646725) (lf 1646725)) (lf 139650796044462) (lf 132507057856721) (lf 123151745450012)) (node (node (lf 12416393365) (lf 7010591498306157215776) (lf 12416393365) (lf 12416393365)) (lf 112713566560397) (lf 3473717) (lf 117661569302606)) (node (lf 12416524455) (lf 12765696388194831515674) (lf 3187075) (lf 113258019799092)) (node (lf 31339638464533) (lf 16175145191) (lf 8321925127) (lf 139646433460314))) (node (node (node (lf 42334217805837) (lf 8117423157731438084116) (lf 42334217805837) (lf 42334217805837)) (lf 13624713411) (lf 7986667575) (lf 11677368366)) (node (node (lf 51129237069845) (lf 7674674287159932289060) (lf 51129237069845) (lf 51129237069845)) (lf 114912858300559) (lf 3457357) (lf 126458199326806)) (node (lf 12550758563) (lf 53332555702301) (lf 9060122652) (lf 963870384137617462)) (node (lf 12416639145) (lf 614443) (lf 139646433132549) (lf 6493974566855176880140)))) (node (node (node (node (lf 1335435) (lf 6936651389728249266190) (lf 1335435) (lf 1335435)) (lf 68723570860077) (lf 16175177901) (lf 15033171996)) (node (node (lf 1812127763) (lf 8117306067439661121562) (lf 1812127763) (lf 1812127763)) (lf 7047028805) (lf 1024113) (lf 16107044916)) (node (node (lf 15033704600) (lf 8560280138883256778800) (lf 15033704600) (lf 15033704600)) (lf 1080987069898653896) (lf 3490139) (lf 15436054630)) (node (lf 34637770711055) (lf 53332287299617) (lf 14362402902) (lf 1144026463994871884))) (node (node (node (lf 581639) (lf 6493947549655459119124) (lf 581639) (lf 581639)) (lf 4228341815) (lf 17114718439) (lf 102260219002908)) (node (node (lf 2214797335) (lf 6789140497428692369440) (lf 2214797335) (lf 2214797335)) (lf 6107553867) (lf 3277079) (lf 131953878499386)) (node (node (lf 8486322024707362447494) (lf 8117540274411494113342) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1777753) (lf 3391851) (lf 1035923578652672046)) (node (lf 132503030849709) (lf 13134568224772871192612) (lf 918828890909671468) (lf 139646433181780))) (node (node (node (lf 900812294652477572) (lf 8117360107336654782484) (lf 900812294652477572) (lf 900812294652477572)) (lf 516145) (lf 1085498367919587536) (lf 8322236444)) (node (node (lf 1269787) (lf 8117423164328507850784) (lf 1269787) (lf 1269787)) (lf 130306155323533) (lf 3522871) (lf 13825441870)) (node (lf 15637749925) (lf 68725987057755) (lf 3416479) (lf 8322236468)) (node (lf 1499191) (lf 16175145129) (lf 1144014369836744758) (lf 5682263784414951669772))) (node (node (node (lf 112161729912964) (lf 8117540251321749930004) (lf 112161729912964) (lf 112161729912964)) (lf 109964384813188) (lf 15638143161) (lf 11677630510)) (node (node (lf 18143888187405) (lf 7010591501604692099110) (lf 18143888187405) (lf 18143888187405)) (lf 13893198023) (lf 3457359) (lf 15033172058)) (node (lf 90673421238059478307651596) (lf 68725718556701) (lf 139646432673797) (lf 1035927978175676470)) (node (lf 94905178124558541550665754) (lf 1941675) (lf 8926494820) (lf 8117288045344570212364)))) (node (node (node (node (lf 1597603) (lf 7010456380421731205134) (lf 1597603) (lf 1597603)) (lf 8389107765) (lf 7584211023) (lf 1015836)) (node (node (lf 1220629) (lf 8117315074638915878938) (lf 1220629) (lf 1220629)) (lf 13490512069) (lf 3416479) (lf 113261912113206)) (node (node (lf 55528894341157) (lf 7969876246530466807864) (lf 55528894341157) (lf 55528894341157)) (lf 51133264076869) (lf 3375461) (lf 783720899202629676)) (node (lf 97318524510351) (lf 15101305041) (lf 1089636) (lf 963883575995449422))) (node (node (node (lf 1630343) (lf 8117261028144852451348) (lf 1630343) (lf 1630343)) (lf 8523341879) (lf 1974385) (lf 102262903357468)) (node (node (lf 5972893717) (lf 8117315077937450762272) (lf 5972893717) (lf 5972893717)) (lf 51132727140421) (lf 3260711) (lf 13690896460)) (node (node (lf 3288670245) (lf 8560280150977884684358) (lf 3288670245) (lf 3288670245)) (lf 14564384921) (lf 3285391) (lf 102261292744756)) (node (lf 131953275027628) (lf 108203214782563297027211302) (lf 1144008872278605868) (lf 117654455795798))) (node (node (node (lf 11476770955) (lf 8117396136133673811988) (lf 11476770955) (lf 11476770955)) (lf 499745) (lf 1085497268139327664) (lf 11543150636)) (node (node (lf 12483518610) (lf 8117504229121800667168) (lf 12483518610) (lf 12483518610)) (lf 8117504253868195217548) (lf 3506491) (lf 15033172052)) (node (lf 3154485291) (lf 51133398294557) (lf 3539325) (lf 126452159529012)) (node (lf 34638307581975) (lf 893003) (lf 1144016568860000314) (lf 7010429357724455305228))) (node (node (node (lf 113259295359110) (lf 8117288050842128351254) (lf 113259295359110) (lf 113259295359110)) (lf 98530627489893313900199942) (lf 1007707) (lf 11677761582)) (node (node (lf 51129505521677) (lf 7305766428382346068006) (lf 51129505521677) (lf 51129505521677)) (lf 62127843434573) (lf 3424597) (lf 1015898)) (node (lf 103915728511117) (lf 1810636) (lf 11678031918) (lf 1144016568390221882)) (node (lf 104466222637226) (lf 130857723052202) (lf 1144040758115811430) (lf 7231916387398939181068))))) (node (node (node (node (node (lf 1204357) (lf 8117423153333391573004) (lf 1204357) (lf 1204357)) (lf 4094124085) (lf 8389501029) (lf 12214255644)) (node (node (lf 5435957263) (lf 8117459187627968741398) (lf 5435957263) (lf 5435957263)) (lf 8486466157489772093574) (lf 14093884496544902529086) (lf 13690830900)) (node (node (lf 51131384569869) (lf 8117414165925346115632) (lf 51131384569869) (lf 51131384569869)) (lf 132506252353743) (lf 3227993) (lf 15033401440)) (node (lf 8707709976289488486540) (lf 15034138830) (lf 12483338298) (lf 1144026463994544204))) (node (node (node (lf 1155205) (lf 8560136005003482988558) (lf 1155205) (lf 1155205)) (lf 68723570810909) (lf 8523735119) (lf 5637570588)) (node (node (lf 10201768068) (lf 8117414153830718210074) (lf 10201768068) (lf 10201768068)) (lf 14564270277) (lf 3260681) (lf 131953610063926)) (node (node (lf 56628540203047) (lf 8560181066288524214332) (lf 56628540203047) (lf 56628540203047)) (lf 12544200348022960848916) (lf 3359079) (lf 963864884297777196)) (node (lf 105015105904783) (lf 123709622460577) (lf 16107217008) (lf 1035941172315209806))) (node (node (node (lf 1646727) (lf 7010483405318030360596) (lf 1646727) (lf 1646727)) (lf 140200551833775) (lf 132507192074449) (lf 1144026463994478620)) (node (node (lf 12416393367) (lf 8117360113933724549152) (lf 12416393367) (lf 12416393367)) (lf 100344827939107644646129676) (lf 3457327) (lf 13691224140)) (node (lf 7046897705) (lf 12765696388745191374874) (lf 3473779) (lf 1144026463994478644)) (node (lf 3959873587) (lf 1908841) (lf 95666438111278) (lf 139646433263706))) (node (node (node (lf 11476885643) (lf 8560136008302017871892) (lf 11476885643) (lf 11476885643)) (lf 5033746499) (lf 8523800631) (lf 11543543852)) (node (node (lf 51129505521691) (lf 6936768495413189017636) (lf 51129505521691) (lf 51129505521691)) (lf 44535523106831) (lf 3260743) (lf 17046683732)) (node (lf 12550774955) (lf 68725987057749) (lf 3244417) (lf 963870381587464246)) (node (lf 104465886920854) (lf 909355) (lf 117653516222469) (lf 6789095450437302304780)))) (node (node (node (node (lf 1204359) (lf 8117540246923703418892) (lf 1204359) (lf 1204359)) (lf 33539064504365) (lf 8389500973) (lf 688156)) (node (node (lf 3288604689) (lf 6936696432321592819738) (lf 3288604689) (lf 3288604689)) (lf 5973286983) (lf 1040497) (lf 737332)) (node (node (lf 1319064) (lf 8117459201921619902512) (lf 1319064) (lf 1319064)) (lf 1008921229322191048) (lf 3391835) (lf 1015908)) (node (lf 34637904994343) (lf 6510321745) (lf 13825531982) (lf 1144026463994593356))) (node (node (node (lf 122887) (lf 7969669061156398088212) (lf 122887) (lf 122887)) (lf 12685099180) (lf 17114734831) (lf 100061598367772)) (node (node (lf 963870386017198214) (lf 8117504225823265783834) (lf 963870386017198214) (lf 963870386017198214)) (lf 1663051) (lf 3195157) (lf 12482936890)) (node (node (lf 6715398561535624495238) (lf 7969876249829001691198) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12618104419007622332438) (lf 3539303) (lf 927837186790375470)) (node (lf 8781505959233624260750) (lf 57731139018789) (lf 17046741118) (lf 123151745499220))) (node (node (node (lf 1384601) (lf 8560009907512451268628) (lf 1384601) (lf 1384601)) (lf 139650796011694) (lf 132507057856689) (lf 6711574556)) (node (node (lf 14563877013) (lf 8117396142730743578656) (lf 14563877013) (lf 14563877013)) (lf 121509793849485) (lf 3408183) (lf 13825163342)) (node (lf 15637749927) (lf 1810525) (lf 3219847) (lf 117653784674356)) (node (lf 33538661720085) (lf 132506789404873) (lf 918834388467810358) (lf 126452159529060))) (node (node (node (lf 112711552835723) (lf 8117450179329202356244) (lf 112711552835723) (lf 112711552835723)) (lf 13624729795) (lf 1908953) (lf 100067235512366)) (node (node (lf 33537051025421) (lf 8117396144929766834212) (lf 33537051025421) (lf 33537051025421)) (lf 14027448519) (lf 3490125) (lf 131955757547606)) (node (lf 12550758539) (lf 68725987057693) (lf 100064618266652) (lf 1035927976699183158)) (node (lf 12416639129) (lf 109412288176133264657432618) (lf 139646903238740) (lf 6789122472035066576908)))) (node (node (node (node (lf 1597579) (lf 8117243010447808053262) (lf 1597579) (lf 1597579)) (lf 68723570860061) (lf 15906480301) (lf 819228)) (node (node (lf 10134659219) (lf 6494001596149522546714) (lf 10134659219) (lf 10134659219)) (lf 5973352521) (lf 1024097) (lf 1015860)) (node (node (lf 11208532131) (lf 7674692312553558081592) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 3539291) (lf 16107143280)) (node (lf 91277957943850287122169894) (lf 6510288929) (lf 737285) (lf 113255738146894))) (node (node (node (lf 1171591) (lf 6789095454835348815892) (lf 1171591) (lf 1171591)) (lf 4228341807) (lf 17114718415) (lf 102260621656092)) (node (node (lf 3825410071) (lf 6936714450018637217824) (lf 3825410071) (lf 3825410071)) (lf 13893214411) (lf 3326231) (lf 12483264570)) (node (node (lf 8486322024707295297670) (lf 8117459212916736180292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12691792317210438467608) (lf 3441003) (lf 100061598367796)) (node (lf 132503030849705) (lf 1892455) (lf 94566926155820) (lf 123153624596564))) (node (node (node (lf 1006739467) (lf 7231952420594004721684) (lf 1006739467) (lf 1006739467)) (lf 516129) (lf 1085498367919587504) (lf 139646433181724)) (node (node (lf 50031738724379) (lf 8117450185926272122912) (lf 50031738724379) (lf 50031738724379)) (lf 130305886822541) (lf 3359035) (lf 139651802185806)) (node (lf 12416589993) (lf 53332555816989) (lf 3441021) (lf 139646433181748)) (node (lf 34638441930791) (lf 1080992019110232232) (lf 918836587491065914) (lf 5903624713299868942348))) (node (node (node (lf 9961448974183116652550) (lf 8560280123490093989908) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 112163609419908) (lf 15571026104) (lf 117659421818926)) (node (node (lf 33537319477269) (lf 7231952430489609371686) (lf 33537319477269) (lf 33537319477269)) (lf 13893165199) (lf 3490127) (lf 819290)) (node (lf 97318390292621) (lf 68725718491165) (lf 139646903238684) (lf 918836584605384762)) (node (lf 94905178124558541550600218) (lf 1958091) (lf 139646433263621) (lf 8117306059743079727116)))) (node (node (node (node (lf 106501) (lf 8117261024846317568014) (lf 106501) (lf 106501)) (lf 4094009373) (lf 7584210991) (lf 17046683676)) (node (node (lf 46732801187861) (lf 7010555466210603302938) (lf 46732801187861) (lf 46732801187861)) (lf 14027399367) (lf 3514795) (lf 12214501430)) (node (node (lf 774711505958748292) (lf 8117450199120411656248) (lf 774711505958748292) (lf 774711505958748292)) (lf 51133264076821) (lf 3391845) (lf 837764092583641132)) (node (lf 105015240155303) (lf 15101304993) (lf 1106020) (lf 113256409284686))) (node (node (node (lf 598033) (lf 6051252713483388846100) (lf 598033) (lf 598033)) (lf 8523341871) (lf 62129722695761) (lf 1144016568389681180)) (node (node (lf 5972959257) (lf 6789194540624220913696) (lf 5972959257) (lf 5972959257)) (lf 44535388872717) (lf 3375405) (lf 117661435084876)) (node (node (lf 3825541157) (lf 8117540284307098763344) (lf 3825541157) (lf 3825541157)) (lf 15101272265) (lf 3482023) (lf 1144016568389681204)) (node (lf 131953275027624) (lf 128108608413863) (lf 819750798618968110) (lf 1144031961552732246))) (node (node (node (lf 13624254603) (lf 7231970434992514236436) (lf 13624254603) (lf 13624254603)) (lf 466993) (lf 811059) (lf 113261241024556)) (node (node (lf 12483518602) (lf 8560226086891635212320) (lf 12483518602) (lf 12483518602)) (lf 8707800064226900869260) (lf 3522875) (lf 819284)) (node (lf 3959791659) (lf 68725718605901) (lf 3359103) (lf 837769592289312822)) (node (lf 93696104730989123407855654) (lf 892971) (lf 112155823800325) (lf 8117234002149041668108))) (node (node (node (lf 113261375774854) (lf 8117315072439892623382) (lf 113261375774854) (lf 113261375774854)) (lf 98531217821735768226848774) (lf 1007675) (lf 126455514972206)) (node (node (lf 51131384602653) (lf 8117423167627042734118) (lf 51131384602653) (lf 51131384602653)) (lf 62127843434569) (lf 3473749) (lf 17046683738)) (node (lf 130304007577741) (lf 15101255887) (lf 11678048302) (lf 9371873843126332932172)) (node (lf 104466222637210) (lf 1941613) (lf 1144046255673950320) (lf 7674638245168773726220))))) (node (node (node (node (node (lf 1335429) (lf 8117450174931155845132) (lf 1335429) (lf 1335429)) (lf 4094124077) (lf 7315693645) (lf 12482723868)) (node (node (lf 2214731789) (lf 8560280124589605617686) (lf 2214731789) (lf 2214731789)) (lf 8486466157489704943750) (lf 17114718399) (lf 13825065012)) (node (node (lf 85837127663781805736280084) (lf 8117423173124600873008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 132505178579145) (lf 3277145) (lf 139653010145376)) (node (lf 8707709974640019669132) (lf 17047404750) (lf 12483354682) (lf 1008918473160212556))) (node (node (node (lf 1220741) (lf 8117423154432903200782) (lf 1220741) (lf 1220741)) (lf 68723570745373) (lf 8523735087) (lf 8321925148)) (node (node (lf 10256777027746147745798) (lf 8117423161029972967450) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 15638012101) (lf 3293449) (lf 12214829110)) (node (node (lf 88858040197222780681601030) (lf 8117504244514963456060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1761367) (lf 3408231) (lf 95663551840302)) (node (lf 105015105872015) (lf 1013430876934635680) (lf 1015813) (lf 1144027563506499662))) (node (node (node (lf 1253509) (lf 7674566191972782178324) (lf 1253509) (lf 1253509)) (lf 105015844192430) (lf 132507192074417) (lf 113255335444508)) (node (node (lf 14563877015) (lf 8560081971703559094304) (lf 14563877015) (lf 14563877015)) (lf 100344827939109294114897932) (lf 3375413) (lf 139651667968076)) (node (lf 11342766245) (lf 12765696388745191309338) (lf 3252619) (lf 113255335444532)) (node (lf 33538930286629) (lf 62129454243881) (lf 1144009971790233646) (lf 126452159529050))) (node (node (node (lf 13624369291) (lf 7231979442191768993812) (lf 13624369291) (lf 13624369291)) (lf 5570617411) (lf 7986798679) (lf 11543740460)) (node (node (lf 15944730714125) (lf 8117360116132747804708) (lf 15944730714125) (lf 15944730714125)) (lf 12322920481182758551622) (lf 3375437) (lf 14362034262)) (node (lf 12550791339) (lf 53332555767837) (lf 1089564) (lf 100061598613558)) (node (lf 1515577) (lf 811083) (lf 6711574533) (lf 6936669403027247153164)))) (node (node (node (node (lf 1597575) (lf 8117234003248553295886) (lf 1597575) (lf 1597575)) (lf 33539064504349) (lf 7315497005) (lf 14362001436)) (node (node (lf 1543675923) (lf 7674566195271317061658) (lf 1543675923) (lf 1543675923)) (lf 7047028807) (lf 1040481) (lf 15033172020)) (node (node (lf 1835169) (lf 8117504237917893689392) (lf 1835169) (lf 1835169)) (lf 1080978823360118984) (lf 3440987) (lf 17046683748)) (node (lf 26941189316623) (lf 6510321697) (lf 1089620) (lf 1008918475039309900))) (node (node (node (lf 188423) (lf 8117243013746342936596) (lf 188423) (lf 188423)) (lf 1548460) (lf 16175194319) (lf 1035927976698888220)) (node (node (lf 1253401) (lf 8117540254620284813338) (lf 1253401) (lf 1253401)) (lf 5302231115) (lf 3162391) (lf 12482986042)) (node (node (lf 8486285992611741450374) (lf 8117450202418946539582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564384919) (lf 3309929) (lf 8486430111093989425198)) (node (lf 1450033) (lf 13134568226422340206660) (lf 17046757502) (lf 126450683035732))) (node (node (node (lf 1646745) (lf 7674584206371291693076) (lf 1646745) (lf 1646745)) (lf 4228325409) (lf 132507057660081) (lf 8322187292)) (node (node (lf 12416458905) (lf 8117414157129253093408) (lf 12416458905) (lf 12416458905)) (lf 114912724033677) (lf 3424567) (lf 123159127523406)) (node (lf 11879653541) (lf 53332555817045) (lf 3375485) (lf 117656066375732)) (node (lf 11363464596172608782372) (lf 132506789404841) (lf 100064484294710) (lf 139646433460324))) (node (node (node (lf 94567463469188) (lf 8117459186528457113620) (lf 94567463469188) (lf 94567463469188)) (lf 55531042086981) (lf 1908921) (lf 102266258800686)) (node (node (lf 51129237069837) (lf 7674692301558441803812) (lf 51129237069837) (lf 51129237069837)) (lf 114912858267791) (lf 3408207) (lf 14362312790)) (node (lf 24741897609229) (lf 68725718556749) (lf 126452897726492) (lf 100063880364086)) (node (lf 101717040758936) (lf 1958125) (lf 8926298202) (lf 6936696424625011425292)))) (node (node (node (node (lf 1335443) (lf 6125012664882062114830) (lf 1335443) (lf 1335443)) (lf 4094074925) (lf 1957999) (lf 15435874332)) (node (node (lf 10403094675) (lf 6789149501329412243482) (lf 10403094675) (lf 10403094675)) (lf 7047094345) (lf 925793) (lf 17046683700)) (node (node (lf 11476983971) (lf 8117414170323392626744) (lf 11476983971) (lf 11476983971)) (lf 6107603027) (lf 3318163) (lf 139654083887216)) (node (lf 97318524510375) (lf 6510223393) (lf 1089626) (lf 1035941170838667342))) (node (node (node (lf 1237127) (lf 6936669407425293664276) (lf 1237127) (lf 1237127)) (lf 8523341883) (lf 17114718383) (lf 1008908577555300380)) (node (node (lf 5972893719) (lf 8117306070738196004896) (lf 5972893719) (lf 5972893719)) (lf 13758980291) (lf 3522845) (lf 139650460008506)) (node (node (lf 3825541159) (lf 8117540277710028996676) (lf 3825541159) (lf 3825541159)) (lf 12691792317210304249880) (lf 3457387) (lf 918836583665713204)) (node (lf 132503030833321) (lf 108203214782563847118798918) (lf 94566926204972) (lf 126452159529044))) (node (node (node (lf 9597722763) (lf 7674674278363839266836) (lf 9597722763) (lf 9597722763)) (lf 499769) (lf 1085498367919390896) (lf 123153624596508)) (node (node (lf 102264984453258) (lf 8117459193125526880288) (lf 102264984453258) (lf 102264984453258)) (lf 130306960629901) (lf 3440955) (lf 14362001492)) (node (lf 15637815465) (lf 51133398294605) (lf 3473789) (lf 8322318388)) (node (lf 34638441930775) (lf 893027) (lf 102263507550266) (lf 6789068428839538032652))) (node (node (node (lf 9961593089371192508422) (lf 8117261029244364079126) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1630279) (lf 1024123) (lf 11677679662)) (node (node (lf 51129505521685) (lf 8117396146029278461990) (lf 51129505521685) (lf 51129505521685)) (lf 8781587041621250719886) (lf 3244369) (lf 15435874394)) (node (lf 103915728511141) (lf 15034196172) (lf 11543814188) (lf 963872580879171642)) (node (lf 105016045559963) (lf 1958059) (lf 139646903238756) (lf 6789149493632830849036)))) (node (node (node (node (lf 172037) (lf 8117288046444081840142) (lf 172037) (lf 172037)) (lf 8389107757) (lf 8523735143) (lf 94561490010140)) (node (node (lf 83418980732527781374738436) (lf 8117360110635189665818) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14564270279) (lf 3383707) (lf 117659958689846)) (node (node (lf 92370051022980) (lf 8117540271112959230008) (lf 92370051022980) (lf 92370051022980)) (lf 48933972254741) (lf 3424613) (lf 94566321913900)) (node (lf 105015240155279) (lf 15101272273) (lf 15435874309) (lf 1035941170838716494))) (node (node (node (lf 79791760605869320014184452) (lf 6493974571253223391252) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 34638576148527) (lf 7584161873) (lf 112155823800348)) (node (node (lf 5973155865) (lf 6936768493214165762080) (lf 5973155865) (lf 5973155865)) (lf 51132727140365) (lf 3440941) (lf 13690945612)) (node (node (lf 7046766629) (lf 8560280156475442823248) (lf 7046766629) (lf 7046766629)) (lf 15101272217) (lf 3359091) (lf 927853678659469364)) (node (lf 131953275011240) (lf 130857454854342) (lf 918829990421299246) (lf 123153624596570))) (node (node (node (lf 10403045515) (lf 7674692292762348781588) (lf 10403045515) (lf 10403045515)) (lf 466977) (lf 13651140118577370775602) (lf 11543412780)) (node (node (lf 18143888236565) (lf 8117540257918819696672) (lf 18143888236565) (lf 18143888236565)) (lf 8707854109071898132620) (lf 3350935) (lf 15435874388)) (node (lf 3959808043) (lf 51133398229021) (lf 3383707) (lf 918834385582129206)) (node (lf 104465954168998) (lf 909411) (lf 112156897542149) (lf 8117243009348296425484))) (node (node (node (lf 1140973581) (lf 8117360108436166410262) (lf 1140973581) (lf 1140973581)) (lf 7896134315035445444742) (lf 8389369917) (lf 131953073193006)) (node (node (lf 33537050976269) (lf 6936804530807277813808) (lf 33537050976269) (lf 33537050976269)) (lf 62127843434513) (lf 3490133) (lf 15033204832)) (node (lf 6936768500368374268044) (lf 17114603735) (lf 1089588) (lf 112156226519116)) (node (lf 103366643761306) (lf 7584194661) (lf 139646903238780) (lf 8117360102938608271372))))))
set_option maxRecDepth 524288 in
private def p12698 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c623e81f083e711f40f9448188ee1202242c47909090d1e23d8346869711ec1a5434388f60d0a1a2c47b06890d2623d834887630ea41d843b387520eca136c03b04d9168601a85a082231044088428580762572098c14d026104b601c812c825f00e40974135807204d2141c03b05050a0601d828084ff00ec13f413380760a12051c039026501c60128070804f009c05140ab806e02aa056c037015901f601a807c80f300d403c407b806a01ea039c02500e5028601380a0823b00a408e412180520482138c029023d00ae015827084e700ac1394275805609d2175c03505d5166e23b859a8aef11dc2bb45d38826261a2e3c02b1281018e03c806100c60fea04fc0bb0046027a2e1c5c31192097445f45c384be098447f45bd8032004415c42eb85d61682136c26d05011686031807a8b3711ec23e877882e3102408d81708aef11ec23c87ca8a5b0ea41d587cc89ab097c462449f83da127a269c4c7074d132e402886b01e6234a089c0d10225131e19e873a86bf0d7c321878306b61e2a260c0df01e61fa219dc33b066112f61d68017013204bc0f2449f83d6014a1dec7f1108a040446943ad806e00e40f243718016003406c435f875a0dc41af87b0875b193c1ab8652849321b445480e7100d08a638281090c350446217830308ad01061d5842308d204941dc4009893e1352002c57f0b5200144c380090452086c02089870aee044408d859a8223011c02481ef005223a412f810d116901064c384310a62265c10d8477080a122c2ed85bb0082070c08d815d04a2094c0e781710996035e29e84c08083176c2dd81c3023605740f884d50abe12f4263817104ba073a004c5a9000a00240028167130e262a004c2431309001e1598942800b15fc2d4848b0082012400380d7025a15340158047004a000c0048005049210b44718111073a0ef41d1838103720b8415c8957048d0926023804903de0104003812d0ba6171c2fb85fb047207040f483a9084611a409283ad03ba0f1426983b909c214b2002c0410092001c06b812d0a9a011c0f780050b42174c12485c70bf608e447945a1848e238a2bdc15f12c114860af8946800b0104024800701ae04b42a6804703de16a400280030af606e43fb842d08aa0f1406c85a10b8616f429085b08fef23942fb457b80820124003812d004a00a40b281870fee238c0fb857b0b4316042d0802703d2049444b85668fef01040248007025a174c2e385750bf607a409287f68a9b0f2c2a647f7804e009442888b901e61fda44bc89710a2037c45c40d791ea035a4cbc48b0bed2656217830508ad264e1e5899188561152472c049037200a42e385bb043606c408d822f11c916b612088e281af16a406b85ac89e714f427945ad91c6261206bc5a9091616b4115821b004e0094002800301ae264441b88430fb203842b34991800a000c06b821b004a159c4c7c98d0fde039c446498d81be03cc3f345ad848216b204fc31f013d261624585ac8a43046c29048f3824a07a4479497b92f62612290c4090752085c0e081e90762073c290853d0995262e11781fa931311e420f8484930f009401481b302c6060a4c2c1c103d207724c1c3f708ad23e626284d891eb011c08648e3885a12221d6c0290056238c47c83ad11e9153621583c08a5314a42a484f08a9714f42904541883e0eda251c547094600fa281c51f0a9215520cec19d025d12be2a584ae897314ac28844ad819e014a19bc5530a82117a085c10b097212c204fc337013e140c2a684ac866f0a4419b478f86a61e3a3c3c7ad06de1e1a3c7c35d06b21e021b1c08f014d0d461b183510f1e0d5c3da4351869e0d443c143638f7e1e2c1b187b0899f1524267471f8432087438f45438a92150c22f45058a8e141225cc54709711cee19f80528bf3086c105873a894b0cdc01f84a50a0d03762fb85f900a5036e06e801101b526060f281df01320314055496d886e25b226ec4dd09c214524bfc433091114062a4850089eb146427a497d89c213724bdc4d10a5714f429549799292153a4b0c47d046625824b1c3ab12c525de13c83b692eb0f14229497386320d0a4b8c4a5007d127e24f84bc8aa3104422945378a6e0fb20d4c4310351126e24d855092df059c1fd450b8abe142a1ddc3ab077525b612184888a6309142444513893e14c41f6449d893a144a286c5530a1925ae00c80d889d714f42754969862e0d5c1a149678a9214a24b2c15f032914ce29983ec92c709e41dd4961838a07c2273c50b0abe139a4afc50b0abe153a262c53d0989129629d84a492bb09a4140495b8052051c08a811e80df00940bd806e82d310c4039806f082201740b483fa92b3009c05243bd8746115a098c3bd054204c2179c03b04da0ad413f4287850e0bcc142828305da09a416c42f385360a7416c428785e60a1a4abc16507f504c601c813100360a0a4aac0cf02192376220844311b9254e012806e92a3051c01c81150261253e01c81490265136e23b84d509b6127c24e854f0a260d1c1ed8480929b0aac029453f87ba12042a7849f09aa14fc0f883e908bd0f761eb83dd08be07c42a1854909ad252e27683ed093a14e24a4c55f09a925161d484091289251e0e181f0928b046c1d945338aa614ca4a1c47b062e0d641a1494184d20a6c139455d8abe1572143c26d050d) (ReplayFast.packedGroup 6 0xacc1a4440f856a0b7a103c6b5040e199a0b9c06b081e05ca4b5c04d03712536431880301e6233a48dc0ff0202233a135c26b0571216648e831d0642246a42ac8550636216248fc2190d290d2e159834a90d30c8443448a18e261a9c092868085ab0b2c16a83fa853b0eac23481250539200645088cd01c2200241fc973021904662a584eb0231061e02d807080b3268c02c818690670fbc1fa82d889f30a9413944cb923e20cc07b84ca860300544b5403f807e13e418047db809e0432265c83301d622221dec4cb077a03dc07d87da906720cc072883e923f231442980df113d216e42d88a101ce20020a5c14b025d247648f885b063e247245fc01500f5194e26182008ca31a9c11c86808c872444429831f12151586321856089a3104c22b44c583ba065426284d08ab706bc22c43b1880a0ec2292c4c312ed05c610b81b102b605c2266c16308260fea261c013002e03621a3c2b106ba0d1a25ec4c30ab5128e1858052841b070c10688be887312f4051432f87560cba05fc299017d042e049810a810b02dc2514077810a01da08fc0b7135100a6014811e850f1084143422786e6089a1b1c0b106c50bb62308524833b05240ce40a58192029202bc05712a50a6e0a38438850b0a6c1424179829e05e40df429d866e13340ee4133853a0bb409944a38652024c05443a5805e02dc251414580a206e421881be80bf0bc402f40bf828a02fc2514113874a044a324c00f04e506061f783f703010d961a786510c920d94329415782ae2532032c06700ca0fea4b8c42f056a1ed620883fa8f5b102c158835d05851e3e0cd80628f0f0abc1614781853a0a0232bc37f07021b2a327c65705b1192e027827286a701644a9434f8c960d3c1aa83530c9d1dfe32887ad06e61efa1bac37506e61e0232bc41512a60b6a325c77f0cae0d64325477f86c20d6c3da4641809a0432177c29d05de09fa283c9710a0e0cd20c4c2ef00f505fe0bf83f303111486178807a854f03440124269854e09ca015c269053600aa1ddc28b04f5042e059810b014d0a7e14f827e812f025c4d340038006002c029432f866e149c1dd405b80b601741fd40c7865e031a08ec147023901de1728076818f031c0554025804a014a1b4c205046a14821a8c63f06a21e1c1b283690efd18fe3c7835086bf0d7c0d1c1a30c7e0dcc1b786408c7f068c32483750efd068e1b0835906ba18fa0cdc19b03460fea4d4c329014d269e06680a0934b0bd413f4079802601e2148c023052225c2297c52f0fa6038c3ec49a380e2061a4d0c5190a4d0256060809501410b461688070933f037c048809e933b030c086451781922562253c517094d25ee2348239008204944bd499b8196256222ac1b308a907ce28a897d03e513862708300823b045408e444f889e11241fd499986320d2a4cbc1490371201e21583cb08a5116e2a9835d100d116622d83ef08b12636208830908a50a1e1d58286931710fc1734987818a02b222fc51f08bd13b62a58510875f0ebc16184ed0a4504860a98120930b0a9c13a498189e60b9a45fc15d03e110e608a812c85c3015c4a9807112ba01e415a8439117d0b6e17083f105b50b5e16b82cd07f525de0b581fe8627112c22283fa85930b241894973809a06f24b4c1bd02aa055c23a42a1854204ca4b0c3ef07ea0b7a45fc415117d0b4e1f883f903010b2616482d307f5257e295845e9197016403848c191960974460495d80ae01ea0e7c1c103d2073a141c29b05051c7610f820b04361c724a3c0cd12b1157e0f481c103a302740e84227844e157a479c24111e623d244bc407112d25060e1820503e523fe15882c48157026405544bd897a04bc00980d891eb090424448f387ee0802474c11b0761239610885208a6310dc29848bf82c60fea45cc3170689225e13783b290a30acc21482e887cf0f9c1a14223881a088a422c40b0901201e20585da8447088c24047f7838a07ca3f8c2b507091f360a580a28f0710dc244477983ee036a0fdc16503f513de02d895289c3138427b473b813a0894192848109fe1562321c50d06851506137854083df05540f743478bb60d1a29dc4070a7515061ab8541076d17ee2b0850d076d176e4af84808abf103424044af8152128625784a080bf017c03d455386320d742a4c2b10685151e18b854585660d0a2a0c3230a7f13ec287453d82ae0f5229dc26f075d14e620284808a6f13c4280832a850709a414143b785620eda29ac4770a7d018e01a806287bb0eb44c04169804a05a21ecc3d907b90a1e233897682a300ec143411f82a2047a260c0f7098114be07a898c8a4311f42904363805e0d8a292c3ab0a81067601c819c895b0554256451d88f625ca1dbc47b12d1029601280a483eb11f40fa43af87520eba093c3ab076d02a601780a8814f00bc0534075805a01d203bc02d00ed00c60188126825300c4094427b806609ea13ec03304f90ee61d583b88a33154c28e44e58abe149225dc53b0975138e29d84e48963151c25844e18a8e138a261c4e1098512de27084b689ff146427f44ed8a3213b228fc53d0a6d13262a484c889f7152427d45098a92147a26fc4df0a1113e626f84f88a2f145c297445f8a8a117a1f6c53907d912a629a83ec807f12a401f44a7894e00fa250c4a1007d04661378407058a01a40c381190765)) (q (ReplayFast.packedGroup 6 0x14dc17343f98c7e0d243df4005800a14721e7c0050945055e0028156879b0014269436b800a127a160c005098d0afe00284ac80a7001402942bb85760afc48782bd12150afe16082be85771ffc3fe82bb0ff5053603382b88147028c3e6814d08e90ade21b8433025d0a6e23b82b6822f045c14d404b8386012a1aac40713590b0e23d82c280af10bc02b434986aa0daa144c23b0ca5098e14482628197032c066847484d310441344057856a015a17fc41b05fd0c361b9873a860f08cc1a442078e3a081a0f5c22103d50bce15e88d485bb0edc276853a823b0b8417b411792a20f2c22a811c80d710441df854d1326201c035811705e6113a111c3cf13210186175807d00f60c44186806108621ed20f5c21b043e187a08fc08f023d077e0f581de824f049c29482e6842f184436c83730df5073e0c8818f11f906764118821031a209a0b8c08301121f4208dc1e1033a078a06ec931100a0af4497406b882210ac18383cd08a5012e10884ce800b001424985a8800b00142d2404987f20b72002c0050afd011e12081de800b152c03580470bfe17142f988e3000a104c2dc800902e2046c10b85d9097e090426481cf0ba1011e2a585810bda159c2a58049008e012c06e82230b76104c00245818b0216142f4821b0aea17ba2c2c58100d6001420985850b82088c2d84585800a104c471821b0b0a16d42ba85b68b0b086c00481710236088c2eb84bf048213240e785ce8b03001420888e300d616042df85e1043600240b8811b0baa12fc12084c9039e16122b3c5670bc516162b385cc83bb08cc0ee419582be0652299c1250a6509fe1c0837f04fd0afe15f8908877f10ac1df45818822104c2d945438382150a2bac3590816176c1db422384de0dbc111456788220012111c2230a062512035c06b0a97122c2d444af805e12ba2a1c3a90a850d1e2058346868b22cc0e688c880d7152c03541f383e60d122a5c58f0b2e10dc2448243048a159c1ad854b117214544be85850b0208244d1454b81aa161222ec84b135e22420b7c8d5134e212a035c5ed0bfe124c2fe85f708ba0014202821f0822178c1b7826f0902155c2a584eb112e05bc0358574835b1f6442180e1106d0576206815c806b00e401a83f907ea06b227bc17509ed0d961b28637092a18ea2adc4690ab50d96311863b04360d94245863c86cb18e431d84050c660e0431a82970c610d3e1b2834f0efd09ee0bd822e84c7098c13d478789161e823bdc04302191cf605384b509be0cd21b6c03700760cc21b5c36b06da1e2a35bc407075d195e01a80390359194e11986b687cf247430e415d82ba0f9a112c653044a083c3bd46538cb2084431e42c7858e26f410640038006254a2e9c21b04161cf228fc4050ca511762e985ba872f09c40c14395829a04ba1c8c2a906210d9e1b38397072a24f21b3c8df0722236a1b2c51f069e0d941b387b083fb11740fe412b803604ac140451d87a20f4c02943c388660f0a1dfc3cb077d01ce03880730826016a25cc2b30a3a12e429940c5818a02aa1b4c92310c60c7c494400986d200240b84195884606521a5c319069514ce233853283bb11a40ee457b88c2262211fc3a9080e0abc1f64195847e15ec09288f9032901be02d806e8a6710844b144a9884209e41d584a90a66259c277898b050d0c8643083211241154621685508a3f0db41b240d788fa035a23cc4310366102220fc0db119605940c2416f87d605ba192c26f0f0d0b0e0af89aa852f001c1ac85da832f0ac41ab8317080e09bc23c83a9032e0edc2a085110a1e152c275851f09f614ec16282c3083e0c9409f8297011602ec1e4465386de14ec2818480894f013c02683d508e905be0b782c48793129c1e44197876e13b444b41178292045c0cb812c82ef05dc08e41d184320742204c41112f10f6e158851e87af08744d843838cae0e0a079c0f3123505ae0b5865285b710444db42c7881223a20eec1c503ba15ea15bc31706b20b1c24083d707b6150c287894284d30c2416f82db12c20adc134898c92f30c2422b47bd862e0c543de4787855e1e1a3fbc15f03e1028600c80a0869308241a445fb841208143134455882610c422a42ff85fe0b9a242c5fb09090d2606a87f683570d6c1a4416382c606aa4afc30908b1156e1d5895f0081135e0b281b8899f057c1f3c1f112f212020eec12509ae133c0ee42c78aaa153c2a1850b07cd05ce1b982150a69035e0af89ba80d701ac13784090a9613ac06b853b058e05cc1e282f90ab50d0e2a1850f068514fe29f8342937b252428d49bb88520abc28949ab856626aa4dcc3f7030925be209818480af0c0c02b840e899b10c426646cf886e25ba22ec45d0401103e2088303081d0e0e36783830dd126de18182b505b926d6151827481ff03fc3f0494b88660efa3c3c94b0f0d150618b854093670eac21082b30a3d015e02b82f69363056c0d881728a6b071429a445d82ca08ba1f4c3e908ba07c229ac3150a6926be07387f2935b09bc3c349ab8852147a29ac46b0a690d2606a8348878700e401d83c2806300c425dc4bb09650d2618b8348820f034c08349a9803e008c192485987562162127c24f020d07d606a823502be07d24d3c31f11bd268e11987f691ff0d5c47f491d81aa1bf242cc4670a850f0621983c090ab216442a891c8693) (q (ReplayFast.packedGroup 6 0x2cc058884881e303c433782330cd9086610c820b0959049e093824a8313062400a82ee845b08b41b441bd837a0baa147c98508e90a263f780ef1119096e02680aa845b0c8418d831d10b908a6434892c844b089431441a1881a0682113c87b11ae0ca446f42198bf61ad210bc367071a0e3c1c588d883f30c0c4b8840f07ee05d426841cf92e607ba0ccc3d1033106462178303039e04420c7c86b114e039c402418d831e06340c88816831f206c0c7889883ef10b426841d5851e0a4c49a408983aa231404487f283ab023404387fe839f1e3c17b41cb89161b8a0dac1b500a507260db8052838f122c3d841c589161c120dfc2350fed06f60e281c30e6906ee2ba86b90d8606b62028296834b0dcc11385390cc9068620286648337101438741998c9200120a3c5a10335049e0cc81a107f504561308490820711ec4d940b98432157a059c0b9016503f60a3811481eb108409340f1847208d434c403380660dd2074c86f1156039c40440e383ae075443e40818102023441140df81be03a4078884b01c620ea078c0fd01e220c2074c0df020603d407440df81be210c07e886281bf040c46780df114905ee17987f282f306b422181790fc20404418417981de03ac3ea4153901e1f44073881c81ef03ac22040f391c2098448940c7859e0a8a05ec25f122d02ee10b835b06c21b8a04bc153030101b605d806c80c70694031406d86a2170a028c051012e03da028c0f701b611c423680f700a20e7c1cc80c701e625b4028838100da03dc1cc839f07420c0414f843b12ba02f40bc894b092605ec0e381c904b610fc1fc86d282f70ccc21d842b0c4e10fc0dd40bd839e02f2079c1f70602122427c8832818f03dc465806d88e203dc06d80f7018e072c02883a1073e0e0403684370732258424382fb06920ef2036c05107420e6403680f3097101b6116848880a301b4028843b01ee0aa4188843509120b240fc80da80db10ec0288391086a0aa41a080f701b612240fb837902f501462368379037a014407b8385086a01b41a94051821e06f41bc80510fe210ec14481bf045202f20dec05101ee0ddc21d82b701b625b40de422d8ef203da0e7c25b0b8505ee079841881ef251c07b4103820603f4075888c81ef125c1d0839f0732117425c843b01ee073c21f817b08da10520bdc17b045906ee0dd846d02f6105222ec49707320e8425c81ad09261bec1ad86e2888713040d680e501f61f4a220c10102061f9a1a8c25b04ae22f217dc35f05f6117412d88da833f067c03e41cf8996110c07bc0f7039d03b607c80ed119d08a624982288693124c32842b786a211041a440f781ee0adc423445d8c22183430485750c351106221844081ef03dc0e74441887e244a1a4c90f088224fa116c1bb12da08b20d6c1ad08b9073e456887101be236a07bc0f701ca20e20cec1cf033a0d24483449184aa097c480441b90e2202c07388ac817b237405e40fd81ee03f4072883680930fcc02443f9904a0b9449240f981f212fc40180e11149041607881050fc103e607180fd01f10dd6017888485f7182c17d86088693064c478411d86920dd41fc406d856a01b42e3811c81d303a444842b781d6223a08ac115056d106630984910c3506b6260883b01c21f7207fc41b035a106407f8830898f082411086b4897f03ec07287e681f303e43f440ed8fe603b444844b98926186a0e7c1cf033912b6110821b0c4501b6036864e82fb05d40be83fa85a725441694415882a12b407a80fd10e912b649580f710c91056468884d020623821a2c3ef137103ce20a834501e61f54082884a882b105407c80f501fa1f7220ac94d01ee03ec3ec40f3820603cc3f943458fde03cc4214289882a0b7a0e6c2890d3208dc35441cb848207820e3c345107a21040e38842839307240e6885f039623ba0e4c1cd0392071c427442b8e961d6c3a9842b0e9d07364758857039a24520edc1d703b623da250c02f09410d161a281c9039622d2251c02d102912860168810892f125c2498704817b230c21f88c6817709642e140b1817202ec0588878816702cc05e882c82771284481813b11d9128609e814111cd107645d8137119905260a4812c883706b407c852e883303a407687d4835b263c0d643eb934a0bd445f434181a20d021f1c12509710f7e0e0855a87b7107420d84190e5d0ebe1f983ef0cad01e603c812c83cf0f140f341f18386101c29d826f0a360ebc4a483eb03e10146028804d06810bae39c81c10eb906960d282eb07f50ece4c08510876300bc042828d09410d0e05b828d06520cd2187c0b70e79093e1f183df068507460e8809d049d0b1623d83da8043169c2ca859f09260b142f88571004208841b084a2858b0ec418783c5058a263421684ac80430084011840507650ec61d884ad8916008401185730bea08841b084050766128e281853887630e042c5430f89160acc18783b10bd60dfc2f243b186b20c5c29f84be861f008414385270a1a146400383b10bcd0b1616285df080a128c29184ff098e1772162c40b058a13a428484a3095a179a151c2a3061d133e1cf845886bb268417641e783ce11d2162c01d00460ac41ae82c4898f0d6425fc317135112b61ac8317135213f4275801d0046102c47f44a38042008c1d9449f8436082c39b442b88ce09e421082b30632) (ReplayFast.packedGroup 6 0x3e4af800f036e0b041754145801e257c18482a905a2083c20882d908a60c0c0a281b7058211d406781ee828b0514169430386120aa4168841105b20116022864885d7255423a400f86120aa4168841105b20e9c175800f09f10bae4af830905a20e9c19f833d03920aa4107841105b20b4e139801512a50b461cc847505a2033c0c842d1873204340c842cb892a186a15ec96511f22392131c28b057a138413142c786060d6a12dc46704b50a762a384e706a90a6e0c883a684a718cc129864c84b709e41d5847d06320acc19b832f08be13bc17583d884a718941638620822b045412d825104a622f212dc115118108ee10a80d5059506ae11981aa83670e640c841638446104c0dd849f0bf225d416e4063848e080c38e84130366133403182d302c5088e10381ba842706ec10d868483fb086c0fe868683e3091c164871c83831b9c34686f70cee0c540e04197847610ec3628465090a07c41f285cb0b92065c3ab4209881610143c441f589161eca0eec5750436087c39041c1838207741ef41f18476070418b8213090907461d5842307d9053e0a7841e8357082c29a41a5860205320c8c39b002d05861ae853a820f1ad436286e30d2a07c438640ff8796115205cc167089d012606a86b4802f005c30880170c36012400b837b069a0e0405c860d0c16001c24e8559043214e430a40b986fe0e040a5834b0c1a183c3058605000e124c28886190a56104440383508093005c30d848b002e1872020c411070e0ad44b8842f0222064416885c70091005e00b86fb002e041c1bd834d07020dfc37386cd0442124c37c84110aa2201c37a83c504121bda00bc107069a005c02086e30d6a035445c851512fa07d2020c6e307021b4c2a3850f099204bc37186a701721a5200bc10706f60d34020812f01b6131c2988161070208ac0d28411085a201c20480ff012a266c00b8026834b124c36886b30d2606ac06a81d082c31ab433980d502c10106020810706f6131c1a6837f0702088c12d8007052e12742008559053610b420488e3048e06cc0d2429b8d661a940b986ec84b71b2c35581730d35088e356869d01aa136c1834041820e0dec1a6838106fe25b4111825b000e144424e852b0ab20104035849305ee1c2a020c29b0aa20f1414e86750d3e0104375429d850e088429c870885370a6c24986ec8537124c33f86a50a661c4212dc6cb0d360884235825b0535088e36b86c9063208842a2849d0ab2088a12dc69b03821a1a12ac47b0dae1a7436f8673053a1a220fec68b0d221a0c299866a825f09040b5824106fe14c4479897f07ba079412d812e829714c447a88f3048210cc26183dd02960da20cdc221052d041e1b386fb06ce0cb41a6810706fa1b8c35a819b01aa074434a419b8dc6151c369410786ce066c196837b069a0df437183250da6151c20888070a2a1274389832b0d2a12dc2b1857b013a08c412a810703f90da61ca847486cf122c0cd409981320cc20cdc19b0e310d6e208880683371bf4196837d0dca1b54110819b052d0cb61bd8387064a1044088842f100e0b441414325864a123419643518a66185a104c209050d07d60fa83070d0214c435342b98036004c15c4017802e046a1a3c7630a621cb2112c6590c8a195431e822507ce0d1a1a5c96d0c010d06301821b0c350cb638a848b0e2d08de11b86068657088448f424f8d8e093c37243258e32124c38b432188de01b2127c70f0a3e1c620e5c1cb0dc9088e36e85390dc5055e0a4822281c711440ab405d80ba038a109c3e1049d02de05b83b082bb084c0ae40f5855e03d20fdc24d03f50c46168807285ff03843fc42c5901a0b1445741e583ca0782033c06701b10b6e209842d030d09ae008802681ef09ac46f40ef81ee1f640778836859b249c14a892885070b6c15a828303210b2e1b088a485470b0c26c4223844604b2144c3f31305088e111813484d7038440641db83d608b2082c26d0661038e165826a8167076c0718880816302cc058410190060b3445240eb90b6040407780eb0fad04063f28101106903e607c876706c21da207cc37306b61dba076c0ed01f2041414440b181620a8c05b882a85af00bc016881283d707ac38f42d189ee0b5a166c0e710c503fe216841101be03fc166805b05a2154422b83d302fa06e217dc2fd0a1d04962348124858b039c43941258846049207dc40305f5039616282ff01f603943f142ff913e03843ff42c59112231407787ea8473200411c80fb01ca1f9211cc88b01de1fb20f4c3ab08460b12092c125047207040f484c485fb11ac2a142fb82b612a217bc2210a710b7e1aa82f9100d083e184841105bd074628a897d096e143c264820f03a10bce1d4832485df118c242415792e6055a175c19310a10ba61378431082606cc22a8457078a0be435b42098a4e126c29c41f5841207d211ac2eb060d079e1b083e282c3136c0fa410384f2108423383ab06320acc0f385110a1e13cc295850105d20b9c17f828706560cb421e82fd078e0e9416181030956058403a40d7929208d41f480d682e708cc0b942eb89ba079a14ec31907bd07960a581e483cf03541a541dd83ce0a720cac1dd04ba06520b3c16709ad0b3e46d88ad01c2202a164c431036613420e8c1c303a2250215bc25d09a90a7e00d829e85530fc41fa84528547)))) (q (q (ReplayFast.packedGroup 6 0x116c360800f058e0a0a025c705008b071438386f3064e0e0c37f86130442101414b86da80870bc4030403786de211200bc011000600dc1ac8043002e01143a287510eb20ac42a981dd0aea144420982030ba6059408c4045862e0d64001842d070216b40dd849f0a921444275816305f21eb413785f8802f010c01b801100061a5c4718381002e15d439f81ad0e85005e216804b008a005a025c22303e2091c07f8062808b10b41218045043e196a022c2030826255c022801b029a25da022c31706b21524288852b0826055c2a681fc808700dc02280430702000c00b404580061b1c01b8043843615d201bc011000600dc47183810462010c0d180450d7a1d343cd877708160abc0e1804b0f76057439882e90e49011602287390e921d0410581ab0816211439a854f0a62035c3934045862a08c423b821b008a06f412386af0356014c422875e80a715542a78859129208343b680ff0e4501160e98531008a21142ab85550a9e13ac4a486af08160c5423b81c30096083442c83470e361ccc20982df0cf501163ba87290412012a021c00306be16b400880030dce0c54346820908ee086c24085550dea0bf435040378022000c3de878d08161d543e2826f061a1952008c339002211d44aa8339053600dc24586fb0672004423a836d06160dac01b800306be1a9c0cb86e2806f010c19c8003061600da021c37d00860ce4008836d08ea0dfc1b58191074e0be402287cb0f721f3c3d3835705390116372836f008a1e8c3e2875506aa13ac2ab821b108901160ee857508aa080c0fd85d28087000c1be80178d8a005c35f403786f60e9a009c3a308b10046008800306fe004c3c6848b0f15004e00880030d8a122c009401784261aea009c00306fe00443c88793080a1e14322837d03361df2008c01707960f441e9833900060dec1be80110456004c1d38037089a111c0b3810d07f6030c082403787a20f4c1e5828900a6030c117833108260a0400a801b00e20e5a009c00304560df41e98451089611140c3822f02ca255c0c182b904e10046001837b06720df41af83d104ea005c1e5802106fe0c9c1c480450022004c1d3807b006e113422382bf021a061c0618331050209b400d81270236073406e403785120f441e9805312aa01c405780c3057625bc0b88121040e04ec16b8929059a141a009c0450022036c001837b06fa0d7c02183c506fe0be41d1807101da089411b8341020e06ec30640118022004c06d800306f60f4413a83d3078a0dfc19c803708a2112c22283a3030e03b41388027044a05fc11b8253040e08b201bc33906fa0f2c1e880150502005c1d3803700090116001837b002e0ce402283a700ae0194061800480af0ce41be83d10796016c02b406586720df41e883cb002a0a04198404588961114022816d00ca07fa022c33906fa0f441e5805b00ae1144022405787a6015c0b381fe80b70c0406c82810131015e14481fe808b0e8c190404380060f4413a83cb078a0dfc01c837d00860e742bb80450f961f1432a87b30442147a022c1c700ae01143c3405789161f1a022c04509161f0a022c40708c20eac21282af078a14ec137851b0d6e157427285130af60bb41dc815904620b94091882900fa06a4226814680870ce414d837d00720f441e583c506fe0ce417c857700860cc413b826d0626056402280570f921f2c3e287a30842102c179405780ae1e740b0879e80af0abc21282e709e213d44b3823f05da1f02022c7af0f661e5423080f480870e6c00b83d3079e0ce41e884510072000c13a837f0182010c0fa87b0808705bc020c2610c8500e6001835e802f0f1400185890b22166416e859c801f104415a842f0222016c0be89528007005c184829b0006003c1e8830906b610441ce837d00720b641368037021900e61428199006f030c19d400380060c24020841106120d6c0a8803703f2015a01bc003070d005e236800e80070c2400783d3007210b4204806f002e010c01b83d1078a0d6c001837106220b240ba83a705aa251c02280a480df238c2168409007208c4208805b07020dfc01b800f07a20f14184835b073a0e8428b877b057e254c03782c902ea05f412382d5055a07fc06980f902561d84395879712f61d1a07cc0f9028a05a437d847703821b620b4c9990a2214ac1438255045a0cac30b4145825609543d4412b845a095c42a40f9828a03e4315876502561daa07cc0f9133105163b787670c5a04ae110822c81f3144424e852b0ab20a1c3b9862f0ee203e417b40a58c0215b42b7897b0ad500e601c826906120e7414d4037806e0c240528039053502961ce803704d100e61cc8268806f00e4007846f006d01762d5848b0b5d011618484111066037c03784088073003c184803907a6005e1e682c1002d00e600783d107a60c241ad804500721024088842d00ba014c1b580c303c60e54095833b070d01761ce800f0086011401c840906120664419404588f205a201cc00f088e06bc1e883d306120d6c236846f04f6029401b805303720c44061817d03f207840f1811b00ba08c409185250986086411686e300721ab411d86d8807318041b286250c8e10a415e4037806e00e40f1400f8612104415482d105b2011418482a905a2083c4af814504f61044229843107ee154400781b906a6265c0ef81ff0495) (ReplayFast.packedGroup 6 0xaac020822b012e0f52006c37f12fe10ec0228051003e0e9c09980db070200340f6822b12b2037c031400d814603c4249800d0ddd009623a82ab0a79007e1c0807d107e010424487db0c82007c11583450302009407e89550186078a00fc0db06fe01444bf8381014601840238493005a007a023c66f0cea19f433b8579020619c2018c37f018a25fc018804680830e041bf897f09261b4c37d86ef0e26199c340847b056603ea006c713114200343694023878a008a01ec03d008224bc18e886680830c7c18d886a807b08a44994035801212542478718805f0a8c0df400f801e1a9200fc02f003d00ce3db86d90f321eac159827907662662018c0ab009a10e2017c18d112a064c40c402b83d6018a011c3330043000423a401f831a227200ec39d0022000c01c8001051e01bc031801f003a08bc0ed401f8d761b64371803d081612742ac822109010076001800108ea00441c382db0592104c031839d133a10b4241806f051e0f2c150803908760e2400b80310932255c2b285bd0a0a019c16280e904920d0c18f882e80032554237800102aa007414d8003060a036c0d280b8803b266c14d819100021124001807302f2018a000c29b061600d40c8899b0022007c02f89870072000400183890042008c46f887b011e027c00e88d4804700e402a803900060e240118261113d008e048899f0046221c4898939011a00ac08583291275008e14c826110fe242c187802b06522432010c84b04c2214a00fc99b05360c2c01a8191003e00cc017401f8072000c00f8023004221b401583be80670a6c18580350022261a017c191007203cc0c88039005e050c09f813911ce045c478402f8072064401780b10536000c00883890876013c040801d006604cc1da83c905320a4c49b402f805e128a019c191010202c41c4803303aa015402084a480ab0984488404f8162237c25088c5103e0a640418507094a089c015816e8093253c0a4829f077d010e23984ce807f0cfc19e8057073e07da01ec3b700d500c62cd86fb0dc614b4216870d00620f1422983fd0d8a0edc288849d0d6a0ac4340815f058607443d2403185ba1b12013c217074e002200ec985136a116200dc0cf01a2129a00cc0b300ed005606d80ef02010006170801b0a2e006c135801b004e000400d8019002a22a43258958802b000429088ad112201e4457839300361fa4043809510ee01ec17182f511560ca413140018036266c000803d00f2006c00a821700110056021804f12b1000601e82390036007403f803d00d2067c07281410112006c04a8049016a024c03e807b0316069c00a807503b20e7c07b8001013606243c08327076a02a425d8128800302dc0428001006100761be82f5007a08e400d8095009202d417882cf07020b8c017838901360a2c052832901ee028412f823901da1fcc00e808b02f600fc02a841c8143033415280a104e5029601e801b012a012405a809300d208c414586f10dce029c25984e3077609f413282670ac215ea04dc8d701c2202203fc947074d01e64a3801a80ab04f40a0805502ee039203bc8fd0166220c0ec891880d301a400d880501c2145c469407585fe22ea034c03d003609444cd823880ab22dc07087f480931f7c070887a807b145c00d402d80921bea00dc01b02f22674016810d0fb60344162806902f2043406882c5021e0e8c20d829500362674016838901260c3a016c82f01ce1f7a00dc179021a05e408780af02f2030c43b883b0fd2006c0478075015212d426f80d1058a033c075803d00aa00b203ac17901a20b140618877009e01a6193832907d603a202ac137027a226c4ad8892807b0e2401e8334805b02bc0bc80c310ee20ec3f4801b011e02a4259802f01a20b1400e84af05220a3412485c701d1006e04d806901ce01e404d806902f225540738069013603ac0bc80bb133a21dc0ec889b02a6074c3ed8641021a043c06882c5005a12ac1d1801a805b039c0ec889b00fe00b40e980690136007c25880bf06c6047c052401b80d2106c0a9805500fe01d403b818b01d204b4126801b04fd029605288b0817702ec034809b12aa05e205dc0690136063c04d806902f2039c07581d7133a21da03cc17903a619040868955018603ac43b81d903ae226c0c781a700f1029607483270261026605d806280e30024084806280df251c28b829a80d7152418c86d680cb25ac086405982ca0164292814f04e1018e30d806109161872030c06109721862030c60d0c36120c16580170011002e00580e280bb002c0da40578016072201dc00b054d00160058004804b002c012403580160daa006c27911f5002e02e800b00b616aa005c3c30b5615a401d800d00160dfc1c080d9006a168c2c9858d0b0e166413c821501aa08ac451403587020dfc1e185ab00ae00d42b485830b46164c2c6857d03ce166201ac2430069016e24a800880af09041d64035806a0ebc367405382b607a2025c15f04b501161ce81b2801f08cc35940098e0a124c0078663038a1c1c38186ff008a1a8c2d685310d6219e4004868e808b184c38280450dd2012c35881730db5012e3818705008a074c0e28707001e198c4b6867902b606c4025806b0e020494347404b8c261c1437f800f0cc60874360811d07ae12f429c400f80961bcc37487030826184c1c287050442)) (q (ReplayFast.packedGroup 5 0x42003c00f07a6001c0018985002e002c2268451053600140b38063019207fc195801900ca25b40e5837b045900660018058802f003c01183d307a2001c0368017082605940c2899500760e8c00e4017801e008c003803900560046022890504ba245a007c0070042002c22c811308e201b2005c399067e001c01c800f001616b400d83a103de02f4467400f867e0cf402e80030022072c007801b002d003e38c86c5004e1bba003c0030022003c00380190e321b14377802500420cfc19e81cb00ba009e340823d084e0bbc37d40258032000c3628007078a1c3401481ca8033001c10180030916005c01083c5049d005e001848b0d8e004437880390666072c01b83150aaa13ec191826f0e1d001e00782030022002c2d6838112da011400c8021009200fc1e080070342002c24180030072120400b85570d761b6436f80530ce50066228846d003a009a007c039004a008c0168381008a0064007402d804a0f1410180030396093c245870d0d8a00a629d851b0a160edc37d4025899e0082011c4730001003e15b88cd04c2240a006c00b0e2a125c1bf86ef0df60c6423d8381003e003434086950dc61c341d483ff001e04bc04c86a705f6151a007c6950d6a08640e1802e801b008c1c080230df60dfc377800d048a1a9c00786b5003e08d403140238016125c38a400b8d2a238c118800b0d6a1bec01181c3040a1b8c1a7831703e600b4031400b8d2a018c011834f0dc60024038809d06f2043c42589591336251c4b680cb119a085c00582b680471b8c00186fb0e1a1b1416e80230a81007e012801f0011009624a86d2803f1b4c00f86d10036000c36481bb0d99007e24986d2800f197c24586690cc2006c1ac81a10902153c28580070cba0e0402d401b8442018a00cc3a307420072007c243001b1e0c00688e30e2a006400d800f12fe05ac01881e48037036c00cc38106fe25fc006800f0912238c47984170df21acc00d867e801f0e0403e897f001a238c02287150032007c007867f004a11fc12c8906804b1a9438881950d65007e4bf800d11c61be40228715003205ac031813506c2067433f401991c6003400c838112fe0dfc24484170d6619fc38a86f900371c4436886ed0d2608440e1804a803325fc1bf88e3008a05ac4b9801b0d4a0064031401b92fe0dfc47980ab03c900664b981d30e2a253c05681cf00320d8437c400d86fe10ec0288969008200341bf80510876052c24483f712fe05ac00d8115070201141d382f907de0f6c014899b0402060c249834901a6031c01e8032803710ec4bf801b0219003621d804509120dfc028897f003e0e9c0068475004a) (q (ReplayFast.packedGroup 2 0x2419287150702007c00d870b035a1be2001c32500030004003822a8003002c0008021067e0432000c0010016001c0018447000a01cc06480630432011400a400b8002002c01084510535002e000800700720cfc1cc833d00ae081c467825f08e2245a000c00b00da010c000400b8026001c01c80230432) (ReplayFast.packedGroup 1 0x309261254000800880070034001400180020012001c003006900163708715092a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12698 : (runProg 6 (evenMask 217) (s12698,get4 s12698 0) p12698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h72 h78 h79 h96 h106 h109 h111 h122 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12698 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6835,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2755 53),(R (R (R Z4734 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z339 4),Z7244,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1814,(R Z3183 u58 58),(R (R (R Z4935 u15 15) u79 79) u126 126)⟩,⟨⟨Z670,Z7634,Z670,Z670⟩,Z2052,Z3719,(R (R Z5037 u15 15) u79 79)⟩,⟨Z1124,(R u111 Z2435 111),(R (R Z4062 u15 15) u79 79),(R Z5665 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6967,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u32 Z1516 32),(R u53 Z2818 53),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z7349,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u68 Z1854 68),Z3351,(R (R (R Z4958 u15 15) u79 79) u109 109)⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z7743,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z2154,Z3780,(R Z5087 u90 90)⟩,⟨Z1164,(R u111 Z2487 111),(R (R Z4102 u15 15) u79 79),(R (R Z5730 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z7071,(R u68 Z159 68),(R u68 Z159 68)⟩,Z1592,(R u64 Z2877 64),(R (R Z4841 u78 78) u109 109)⟩,⟨⟨(R u68 Z574 68),Z7425,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1942,Z3531,(R (R Z4995 u15 15) u79 79)⟩,⟨(R u4 Z987 4),(R Z2290 u106 106),Z3835,(R (R Z5355 u90 90) u109 109)⟩,⟨(R u57 Z1239 57),(R (R Z2661 u113 113) u123 123),(R Z4214 u106 106),(R (R Z5823 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7132,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u64 (R u32 Z1626 32) 64),(R u57 Z3010 57),(R (R (R Z4913 u15 15) u79 79) u109 109)⟩,⟨⟨Z654,Z7484,Z654,Z654⟩,Z1976,Z3620,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩,⟨(R u53 Z1043 53),Z2358,Z3882,(R Z5454 u106 106)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u53 Z2727 53),(R Z4490 u114 114),Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6865,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1503 32),(R u53 Z2760 53),(R (R (R Z4739 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z346 4),Z7295,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1822 4),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106)⟩,⟨⟨(R u32 Z774 32),Z7661,(R u32 Z774 32),(R u32 Z774 32)⟩,Z2070,Z3732,(R (R (R Z5042 u15 15) u79 79) u114 114)⟩,⟨Z1128,Z2454,(R (R Z4076 u15 15) u79 79),(R (R Z5681 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7012,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u53 Z2822 53),(R (R Z4798 u78 78) u90 90)⟩,⟨⟨Z517,Z7373,Z517,Z517⟩,(R u68 Z1862 68),Z3359,(R (R Z4965 u15 15) u79 79)⟩,⟨⟨Z942,Z7759,Z942,Z942⟩,Z2198,Z3787,(R Z5250 u109 109)⟩,⟨Z1177,(R u57 (R u53 Z2512 53) 57),(R (R (R Z4114 u15 15) u79 79) u126 126),(R (R Z5753 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7077,(R u68 Z166 68),(R u68 Z166 68)⟩,(R Z1601 u96 96),Z2895,(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨(R u68 Z583 68),Z7434,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1954,Z3566,(R (R (R Z5002 u15 15) u79 79) u106 106)⟩,⟨(R u68 Z1002 68),Z2320,Z3861,(R (R Z5365 u90 90) u109 109)⟩,⟨Z1300,(R Z2691 u60 60),(R (R Z4305 u90 90) u126 126),(R Z5831 u109 109)⟩⟩,⟨⟨⟨Z228,Z7140,Z228,Z228⟩,(R u65 Z1689 65),(R u57 Z3014 57),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨Z658,Z7512,Z658,Z658⟩,(R Z2003 u47 47),Z3674,(R (R Z5022 u15 15) u79 79)⟩,⟨(R u117 Z1065 117),Z2362,(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R Z5471 u106 106) u126 126)⟩,⟨(R u32 Z1395 32),(R u53 Z2732 53),(R (R Z4566 u106 106) u114 114),Z6775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6902,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1507,(R u117 Z2782 117),(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109)⟩,⟨⟨(R u1 Z392 1),Z7303,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u4 Z1833 4),(R u64 Z3278 64),(R (R (R Z4947 u15 15) u79 79) u90 90)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z7678,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,(R Z2081 u72 72),Z3738,(R (R Z5047 u15 15) u79 79)⟩,⟨Z1137,(R u64 Z2471 64),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z5697 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7053,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1553,(R u117 Z2836 117),(R Z4815 u78 78)⟩,⟨⟨(R u4 Z548 4),Z7393,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u53 Z1879 53),Z3425,(R (R Z4972 u15 15) u79 79)⟩,⟨⟨Z967,Z7783,Z967,Z967⟩,(R (R Z2239 u105 105) u123 123),Z3801,(R Z5277 u109 109)⟩,⟨(R u32 Z1184 32),(R Z2582 u58 58),Z4122,(R (R (R Z5766 u106 106) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7096,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u64 (R u32 Z1613 32) 64),Z2904,(R (R Z4876 u78 78) u109 109)⟩,⟨⟨(R u68 Z590 68),Z7451,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1965,Z3577,(R (R Z5008 u15 15) u79 79)⟩,⟨(R u68 Z1010 68),Z2350,Z3874,(R Z5389 u90 90)⟩,⟨(R Z1311 u58 58),(R u124 Z2709 124),(R Z4362 u126 126),Z6727⟩⟩,⟨⟨⟨(R (R Z276 u72 72) u78 78),Z7159,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,(R Z1760 u106 106),(R u124 (R u122 Z3094 122) 124),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z662,Z7574,Z662,Z662⟩,(R u111 Z2012 111),Z3683,(R (R Z5028 u15 15) u79 79)⟩,⟨Z1098,Z2366,(R Z4033 u78 78),(R Z5494 u114 114)⟩,⟨Z1469,(R u117 Z2740 117),(R Z4677 u114 114),Z6784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6920,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1512 32),(R u53 Z2807 53),(R (R (R Z4747 u15 15) u78 78) u79 79)⟩,⟨⟨(R u65 Z424 65),Z7323,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u4 Z1838 4),(R u64 (R Z3285 u60 60) 64),(R (R Z4952 u15 15) u79 79)⟩,⟨⟨Z864,Z7701,Z864,Z864⟩,(R u57 Z2095 57),Z3763,(R (R (R Z5056 u15 15) u79 79) u126 126)⟩,⟨Z1157,(R u111 Z2481 111),(R (R (R Z4092 u15 15) u79 79) u109 109),(R (R Z5715 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7062,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1558 32),(R u117 Z2848 117),(R (R Z4820 u78 78) u114 114)⟩,⟨⟨(R u4 Z557 4),Z7412,(R u4 Z557 4),(R u4 Z557 4)⟩,(R Z1919 u109 109),Z3471,(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),Z7813,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u124 Z2274 124),Z3808,(R (R Z5332 u90 90) u109 109)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2635,(R Z4182 u126 126),(R (R Z5788 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7123,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u64 (R u32 Z1621 32) 64),(R Z2910 u128 128),(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z7474,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z1971,Z3594,(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109)⟩,⟨Z1023,Z2354,Z3878,(R (R Z5407 u90 90) u114 114)⟩,⟨Z1349,(R u53 Z2723 53),(R Z4414 u126 126),Z6738⟩⟩,⟨⟨⟨(R (R Z328 u72 72) u79 79),Z7197,(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,Z1782,(R u57 (R u53 Z3116 53) 57),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z666,Z7586,Z666,Z666⟩,Z2030,Z3696,(R (R (R Z5032 u15 15) u79 79) u109 109)⟩,⟨Z1114,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R Z4053 u15 15) u79 79),(R (R Z5564 u109 109) u126 126)⟩,⟨Z1487,(R u117 Z2751 117),(R Z4692 u114 114),Z6814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6844,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1500,(R u53 Z2757 53),(R (R (R (R Z4735 u15 15) u78 78) u79 79) u90 90)⟩,⟨⟨(R u4 Z340 4),Z7261,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1815,Z3211,(R (R (R Z4937 u15 15) u79 79) u90 90)⟩,⟨⟨Z671,Z7639,Z671,Z671⟩,Z2059,Z3726,(R (R Z5038 u15 15) u79 79)⟩,⟨Z1125,(R u111 Z2444 111),(R (R Z4064 u15 15) u79 79),(R (R Z5670 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6978,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1518,(R u53 Z2819 53),(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z7355,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,(R u68 Z1857 68),Z3353,(R (R Z4959 u15 15) u79 79)⟩,⟨⟨Z917,Z7744,Z917,Z917⟩,(R Z2157 u58 58),Z3782,(R Z5094 u109 109)⟩,⟨Z1165,(R u111 Z2489 111),(R (R Z4104 u15 15) u79 79),(R Z5731 u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7072,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1594,(R u64 Z2879 64),(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R u68 Z577 68),Z7428,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1945,Z3534,(R (R (R Z4996 u15 15) u79 79) u114 114)⟩,⟨(R u4 Z989 4),(R Z2316 u47 47),Z3837,(R (R Z5357 u90 90) u114 114)⟩,⟨(R u57 Z1242 57),(R (R Z2665 u113 113) u123 123),(R Z4230 u114 114),(R (R (R Z5826 u109 109) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7133,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u1 Z1663 1),(R u57 Z3011 57),(R (R Z4914 u15 15) u79 79)⟩,⟨⟨Z655,Z7490,Z655,Z655⟩,Z1977,Z3645,(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126)⟩,⟨(R u117 Z1053 117),Z2359,Z3885,(R Z5456 u109 109)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u53 Z2728 53),Z4510,Z6767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6870,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1504 32),(R u53 Z2761 53),(R (R (R Z4740 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z347 4),Z7296,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1825 4),(R u64 (R u32 Z3268 32) 64),(R (R (R Z4943 u15 15) u79 79) u90 90)⟩,⟨⟨(R Z780 u15 15),Z7663,(R Z780 u15 15),(R Z780 u15 15)⟩,Z2073,Z3733,(R (R (R Z5043 u15 15) u79 79) u114 114)⟩,⟨Z1129,(R u64 Z2466 64),(R (R Z4077 u15 15) u79 79),(R (R Z5685 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7038,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R u117 Z2833 117),(R Z4804 u78 78)⟩,⟨⟨(R Z541 u79 79),Z7379,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u68 Z1863 68),Z3385,(R (R Z4968 u15 15) u79 79)⟩,⟨⟨Z958,Z7764,Z958,Z958⟩,(R Z2210 u47 47),Z3789,(R Z5258 u106 106)⟩,⟨Z1178,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4116 u15 15) u79 79) u126 126),(R (R Z5759 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7078,(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1603 u79 79) u96 96),Z2897,(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u68 Z586 68),Z7435,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1957,Z3568,(R (R Z5003 u15 15) u79 79)⟩,⟨(R u68 Z1004 68),(R Z2321 u47 47),Z3866,(R (R Z5371 u90 90) u126 126)⟩,⟨Z1302,(R u124 Z2697 124),(R (R Z4307 u90 90) u126 126),(R (R Z5837 u109 109) u126 126)⟩⟩,⟨⟨⟨Z248,Z7141,Z248,Z248⟩,(R u65 Z1692 65),(R u57 Z3015 57),(R (R (R Z4921 u15 15) u79 79) u90 90)⟩,⟨⟨Z659,Z7516,Z659,Z659⟩,Z2007,Z3675,(R (R Z5024 u15 15) u79 79)⟩,⟨(R u117 Z1067 117),Z2363,(R (R Z3988 u78 78) u90 90),(R Z5479 u126 126)⟩,⟨(R u124 Z1429 124),(R u53 Z2735 53),(R Z4585 u106 106),Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6907,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1509,(R u117 Z2783 117),(R (R (R Z4744 u15 15) u78 78) u79 79)⟩,⟨⟨(R u1 Z398 1),Z7316,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u4 Z1834 4),(R u64 (R u32 Z3279 32) 64),(R (R (R Z4948 u15 15) u79 79) u90 90)⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),Z7683,(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,(R Z2082 u72 72),Z3739,(R (R (R Z5049 u15 15) u79 79) u126 126)⟩,⟨Z1146,Z2472,(R (R Z4088 u15 15) u79 79),(R Z5707 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z7056,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u32 Z1554 32),(R u117 Z2843 117),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u4 Z551 4),Z7400,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u53 Z1885 53),Z3427,(R (R Z4975 u15 15) u79 79)⟩,⟨⟨Z968,Z7787,Z968,Z968⟩,Z2242,Z3803,(R Z5287 u109 109)⟩,⟨Z1212,(R Z2585 u58 58),Z4142,(R (R Z5767 u106 106) u109 109)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),Z7114,(R (R u68 Z174 68) u72 72),(R (R u68 Z174 68) u72 72)⟩,(R u64 (R u32 Z1615 32) 64),(R Z2906 u128 128),(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨Z599,Z7457,Z599,Z599⟩,Z1966,Z3579,(R (R (R Z5010 u15 15) u79 79) u126 126)⟩,⟨(R u68 Z1012 68),Z2351,Z3875,(R (R (R Z5395 u90 90) u109 109) u126 126)⟩,⟨Z1341,(R u124 Z2710 124),Z4366,Z6732⟩⟩,⟨⟨⟨(R (R Z280 u72 72) u78 78),Z7163,(R (R Z280 u72 72) u78 78),(R (R Z280 u72 72) u78 78)⟩,(R (R Z1762 u106 106) u114 114),(R u124 Z3098 124),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨⟨Z663,Z7579,Z663,Z663⟩,(R u111 Z2014 111),Z3684,(R (R (R Z5029 u15 15) u79 79) u109 109)⟩,⟨Z1100,Z2367,(R Z4045 u78 78),(R Z5501 u126 126)⟩,⟨Z1470,(R u117 Z2741 117),(R (R Z4686 u114 114) u126 126),Z6789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6923,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1513 32),(R u53 Z2809 53),(R (R (R (R Z4749 u15 15) u78 78) u79 79) u126 126)⟩,⟨⟨Z440,Z7328,Z440,Z440⟩,(R u68 Z1848 68),Z3331,(R (R Z4955 u15 15) u79 79)⟩,⟨⟨Z882,Z7707,Z882,Z882⟩,Z2147,Z3775,(R Z5065 u109 109)⟩,⟨Z1158,(R u111 Z2482 111),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z5717 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7064,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 Z1560 32),Z2859,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u4 Z561 4),Z7419,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1935,Z3503,(R (R (R Z4992 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z982 4),Z7828,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u124 Z2278 124),Z3823,(R (R Z5334 u90 90) u114 114)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2639,Z4186,(R (R Z5790 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7124,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u64 (R u32 Z1622 32) 64),(R Z2911 u128 128),(R (R (R Z4905 u15 15) u79 79) u90 90)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z7475,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,Z1972,Z3595,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩,⟨(R u53 Z1027 53),Z2355,Z3879,(R (R Z5410 u90 90) u126 126)⟩,⟨Z1358,(R u53 Z2724 53),Z4418,Z6739⟩⟩,⟨⟨⟨(R (R Z329 u72 72) u79 79),Z7198,(R (R Z329 u72 72) u79 79),(R (R Z329 u72 72) u79 79)⟩,Z1787,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4931 u15 15) u79 79) u114 114)⟩,⟨⟨Z667,Z7598,Z667,Z667⟩,Z2033,Z3710,(R (R (R (R Z5034 u15 15) u79 79) u109 109) u126 126)⟩,⟨Z1116,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R Z4054 u15 15) u79 79),(R Z5586 u126 126)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4706,Z6821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6852,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1501 32),(R u53 Z2758 53),(R (R (R Z4736 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z341 4),Z7274,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1816,(R Z3237 u47 47),(R (R (R Z4940 u15 15) u79 79) u90 90)⟩,⟨⟨Z672,Z7648,Z672,Z672⟩,Z2064,Z3727,(R (R (R Z5040 u15 15) u79 79) u126 126)⟩,⟨Z1126,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R (R Z4066 u15 15) u79 79),(R Z5671 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6999,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1519,(R u53 Z2820 53),(R (R (R Z4789 u78 78) u90 90) u106 106)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z7358,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,(R u68 Z1859 68),Z3355,(R (R Z4962 u15 15) u79 79)⟩,⟨⟨Z935,Z7752,Z935,Z935⟩,(R Z2161 u58 58),Z3784,(R Z5157 u109 109)⟩,⟨Z1169,Z2498,(R (R Z4106 u15 15) u79 79),(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7073,(R u68 Z163 68),(R u68 Z163 68)⟩,Z1597,Z2891,(R Z4848 u78 78)⟩,⟨⟨(R u68 Z580 68),Z7430,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1949,Z3540,(R (R (R Z5000 u15 15) u79 79) u126 126)⟩,⟨(R u4 Z990 4),(R Z2318 u47 47),Z3839,(R Z5362 u90 90)⟩,⟨(R u57 Z1248 57),Z2666,(R Z4246 u126 126),(R (R Z5827 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7135,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u1 Z1672 1),(R u57 Z3012 57),(R (R (R Z4915 u15 15) u79 79) u114 114)⟩,⟨⟨Z656,Z7502,Z656,Z656⟩,Z1984,Z3647,(R (R (R Z5020 u15 15) u79 79) u106 106)⟩,⟨(R u117 Z1058 117),Z2360,Z3889,(R Z5464 u106 106)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u53 Z2729 53),(R Z4553 u106 106),Z6768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6874,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1505,(R u53 Z2762 53),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106)⟩,⟨⟨(R u4 Z351 4),Z7297,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u4 Z1827 4),(R u64 (R u32 Z3273 32) 64),(R (R (R (R Z4944 u15 15) u79 79) u90 90) u109 109)⟩,⟨⟨(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),Z7669,(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96)⟩,(R Z2078 u72 72),Z3735,(R (R (R (R Z5045 u15 15) u79 79) u114 114) u126 126)⟩,⟨Z1134,(R u64 Z2468 64),(R (R Z4080 u15 15) u79 79),(R Z5686 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7048,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u117 Z2834 117),(R (R Z4805 u78 78) u109 109)⟩,⟨⟨(R Z544 u79 79),Z7384,(R Z544 u79 79),(R Z544 u79 79)⟩,Z1871,Z3413,(R (R (R Z4969 u15 15) u79 79) u106 106)⟩,⟨⟨Z964,Z7771,Z964,Z964⟩,(R Z2215 u47 47),Z3792,(R Z5260 u109 109)⟩,⟨Z1181,Z2576,(R (R Z4118 u15 15) u79 79),(R (R Z5761 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7080,(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1604 u79 79) u96 96),Z2898,(R (R (R Z4862 u78 78) u106 106) u114 114)⟩,⟨⟨(R u68 Z587 68),Z7440,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1959,Z3574,(R (R (R Z5004 u15 15) u79 79) u109 109)⟩,⟨(R u68 Z1006 68),Z2348,Z3868,(R (R Z5382 u90 90) u109 109)⟩,⟨Z1305,Z2698,Z4322,(R (R Z5855 u114 114) u126 126)⟩⟩,⟨⟨⟨Z264,Z7148,Z264,Z264⟩,(R u65 Z1698 65),(R u124 (R u122 Z3092 122) 124),(R (R Z4922 u15 15) u79 79)⟩,⟨⟨Z660,Z7518,Z660,Z660⟩,(R u111 Z2008 111),Z3677,(R (R Z5025 u15 15) u79 79)⟩,⟨(R u117 Z1069 117),Z2364,(R Z3992 u78 78),(R Z5483 u109 109)⟩,⟨(R u124 Z1430 124),(R u53 Z2736 53),(R Z4586 u106 106),Z6782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6913,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1510,(R u117 Z2789 117),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114)⟩,⟨⟨(R u65 Z415 65),Z7320,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u4 Z1836 4),(R u64 (R u32 Z3280 32) 64),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126)⟩,⟨⟨(R u65 Z840 65),Z7691,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),Z3741,(R (R (R Z5052 u15 15) u79 79) u126 126)⟩,⟨Z1151,(R u64 Z2473 64),(R (R (R Z4089 u15 15) u79 79) u109 109),(R (R Z5709 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7057,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1555 32),(R u117 Z2846 117),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R u4 Z554 4),Z7401,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u117 Z1900 117),Z3430,(R (R (R Z4977 u15 15) u79 79) u126 126)⟩,⟨⟨Z969,Z7799,Z969,Z969⟩,(R Z2267 u60 60),Z3805,(R (R Z5319 u90 90) u109 109)⟩,⟨Z1215,Z2613,(R Z4150 u106 106),(R (R Z5772 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7120,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u64 (R u32 Z1616 32) 64),(R Z2907 u128 128),(R (R Z4882 u78 78) u109 109)⟩,⟨⟨Z609,Z7464,Z609,Z609⟩,Z1969,Z3589,(R (R Z5011 u15 15) u79 79)⟩,⟨(R u68 Z1013 68),Z2352,Z3876,(R (R Z5396 u90 90) u109 109)⟩,⟨Z1346,(R Z2715 u114 114),Z4374,Z6733⟩⟩,⟨⟨⟨(R Z302 u15 15),Z7168,(R Z302 u15 15),(R Z302 u15 15)⟩,(R (R Z1764 u106 106) u114 114),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z664,Z7580,Z664,Z664⟩,(R u111 Z2021 111),Z3686,(R (R (R (R Z5030 u15 15) u79 79) u109 109) u114 114)⟩,⟨Z1105,Z2368,(R Z4046 u78 78),(R Z5524 u109 109)⟩,⟨Z1471,(R u117 Z2744 117),(R Z4689 u114 114),Z6802⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6928,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u32 Z1514 32),(R u53 Z2810 53),(R (R (R Z4750 u15 15) u78 78) u79 79)⟩,⟨⟨Z459,Z7334,Z459,Z459⟩,(R u68 Z1851 68),Z3337,(R (R (R Z4956 u15 15) u79 79) u106 106)⟩,⟨⟨(R Z911 u90 90),Z7708,(R Z911 u90 90),(R Z911 u90 90)⟩,Z2149,Z3776,(R Z5074 u90 90)⟩,⟨Z1160,(R u111 Z2484 111),(R (R (R Z4100 u15 15) u79 79) u114 114),(R (R Z5726 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z7068,(R u4 Z154 4),(R u4 Z154 4)⟩,(R u32 Z1562 32),Z2871,(R Z4825 u78 78)⟩,⟨⟨(R u4 Z564 4),Z7423,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1937,Z3527,(R (R Z4993 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),Z7833,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u124 Z2285 124),Z3830,(R Z5339 u90 90)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2649,Z4194,(R Z5795 u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7129,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u64 (R u32 Z1624 32) 64),(R u57 Z2927 57),(R (R Z4910 u15 15) u79 79)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z7477,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z1973,Z3596,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114)⟩,⟨(R u53 Z1032 53),Z2356,Z3880,(R Z5423 u109 109)⟩,⟨Z1363,(R u53 Z2725 53),(R Z4473 u106 106),Z6744⟩⟩,⟨⟨⟨(R (R Z332 u72 72) u79 79),Z7223,(R (R Z332 u72 72) u79 79),(R (R Z332 u72 72) u79 79)⟩,Z1790,(R u57 (R u53 Z3123 53) 57),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z668,Z7601,Z668,Z668⟩,Z2036,Z3712,(R (R (R Z5035 u15 15) u79 79) u109 109)⟩,⟨Z1118,(R u111 Z2432 111),(R (R Z4056 u15 15) u79 79),Z5662⟩,⟨(R (R Z1496 u89 89) u125 125),Z2753,Z4718,Z6823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6859,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1502 32),(R u53 Z2759 53),(R (R (R Z4737 u15 15) u78 78) u79 79)⟩,⟨⟨(R u4 Z345 4),Z7288,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1817,(R u111 Z3257 111),(R (R (R Z4941 u15 15) u79 79) u90 90)⟩,⟨⟨Z675,Z7656,Z675,Z675⟩,Z2068,Z3729,(R (R Z5041 u15 15) u79 79)⟩,⟨Z1127,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R (R Z4068 u15 15) u79 79),(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7005,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1520,(R u53 Z2821 53),(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨(R Z515 u15 15),Z7366,(R Z515 u15 15),(R Z515 u15 15)⟩,(R u68 Z1860 68),Z3357,(R (R (R Z4964 u15 15) u79 79) u126 126)⟩,⟨⟨Z938,Z7755,Z938,Z938⟩,Z2189,Z3786,(R (R Z5200 u90 90) u109 109)⟩,⟨Z1172,(R Z2506 u128 128),(R (R (R Z4113 u15 15) u79 79) u126 126),(R Z5752 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z7076,(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1600 u79 79) u96 96),Z2892,(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u68 Z581 68),Z7432,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1950,Z3563,(R (R Z5001 u15 15) u79 79)⟩,⟨(R u68 Z999 68),(R Z2319 u47 47),Z3854,(R (R Z5363 u90 90) u106 106)⟩,⟨Z1299,Z2673,Z4250,(R (R Z5830 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7137,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u1 Z1674 1),(R u57 Z3013 57),(R (R (R Z4919 u15 15) u79 79) u126 126)⟩,⟨⟨Z657,Z7508,Z657,Z657⟩,(R Z1998 u47 47),Z3671,(R (R (R Z5021 u15 15) u79 79) u109 109)⟩,⟨(R u117 Z1064 117),Z2361,(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R Z5465 u106 106) u109 109)⟩,⟨Z1394,(R u53 Z2731 53),(R (R Z4565 u106 106) u114 114),Z6769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1506,(R u53 Z2763 53),(R (R (R Z4742 u15 15) u78 78) u79 79)⟩,⟨⟨(R u1 Z389 1),Z7301,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1828 4),(R u64 (R u32 Z3274 32) 64),(R (R (R Z4945 u15 15) u79 79) u90 90)⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),Z7674,(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96)⟩,(R Z2079 u72 72),Z3737,(R (R (R Z5046 u15 15) u79 79) u114 114)⟩,⟨Z1135,(R u64 Z2470 64),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z5691 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7049,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R u117 Z2835 117),(R Z4808 u78 78)⟩,⟨⟨Z546,Z7388,Z546,Z546⟩,(R u53 Z1874 53),Z3422,(R (R (R Z4971 u15 15) u79 79) u109 109)⟩,⟨⟨Z966,Z7772,Z966,Z966⟩,(R u111 Z2222 111),Z3799,Z5263⟩,⟨Z1182,(R Z2581 u58 58),(R (R Z4120 u15 15) u79 79),(R (R Z5763 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7089,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u32 Z1612 32),Z2901,(R (R (R Z4866 u78 78) u106 106) u126 126)⟩,⟨⟨(R u68 Z589 68),Z7449,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1963,Z3575,(R (R Z5005 u15 15) u79 79)⟩,⟨(R u68 Z1008 68),Z2349,Z3873,(R (R Z5388 u90 90) u126 126)⟩,⟨(R Z1310 u58 58),Z2699,(R Z4330 u106 106),(R (R Z5862 u114 114) u126 126)⟩⟩,⟨⟨⟨(R (R Z275 u72 72) u78 78),Z7154,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,Z1729,(R u124 (R u122 Z3093 122) 124),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z661,Z7525,Z661,Z661⟩,Z2010,Z3682,(R (R (R Z5027 u15 15) u79 79) u126 126)⟩,⟨Z1082,Z2365,(R Z4032 u78 78),(R (R Z5486 u109 109) u126 126)⟩,⟨(R (R Z1441 u90 90) u96 96),(R u117 Z2737 117),(R (R Z4626 u109 109) u114 114),Z6783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6919,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1511 32),Z2806,(R (R (R Z4746 u15 15) u78 78) u79 79)⟩,⟨⟨(R u65 Z418 65),Z7321,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u4 Z1837 4),(R u64 (R u32 Z3284 32) 64),(R (R (R Z4951 u15 15) u79 79) u90 90)⟩,⟨⟨(R u65 Z849 65),Z7693,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2089 57),Z3756,(R (R Z5053 u15 15) u79 79)⟩,⟨Z1156,(R u64 Z2474 64),(R (R (R Z4090 u15 15) u79 79) u109 109),(R Z5712 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7058,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1557 32),(R u117 Z2847 117),(R Z4819 u78 78)⟩,⟨⟨(R u4 Z555 4),Z7407,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 Z1903 117),Z3458,(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),Z7808,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2268 u60 60),Z3806,(R Z5328 u90 90)⟩,⟨Z1221,Z2634,(R Z4158 u109 109),(R (R Z5781 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7122,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u64 (R u32 Z1619 32) 64),(R Z2909 u128 128),(R (R Z4887 u78 78) u126 126)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7470,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1970,Z3593,(R (R (R Z5012 u15 15) u79 79) u106 106)⟩,⟨(R u68 Z1015 68),Z2353,Z3877,(R (R (R Z5406 u90 90) u114 114) u126 126)⟩,⟨Z1347,(R u53 Z2722 53),(R Z4382 u106 106),Z6737⟩⟩,⟨⟨⟨(R Z303 u15 15),Z7184,(R Z303 u15 15),(R Z303 u15 15)⟩,Z1765,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4929 u15 15) u79 79) u109 109)⟩,⟨⟨Z665,Z7584,Z665,Z665⟩,Z2026,Z3691,(R (R (R Z5031 u15 15) u79 79) u109 109)⟩,⟨Z1113,(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R Z4050 u15 15) u79 79),(R Z5551 u109 109)⟩,⟨Z1476,(R u117 Z2745 117),(R Z4690 u114 114),Z6807⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6942,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u32 Z1515 32),(R u53 Z2817 53),(R (R Z4752 u78 78) u90 90)⟩,⟨⟨Z462,Z7339,Z462,Z462⟩,(R u68 Z1853 68),Z3341,(R (R Z4957 u15 15) u79 79)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7723,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2151,Z3778,(R (R Z5086 u90 90) u126 126)⟩,⟨Z1163,(R u111 Z2485 111),(R (R Z4101 u15 15) u79 79),(R Z5727 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7070,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1564,(R u64 Z2876 64),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R u4 Z566 4),Z7424,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1939,Z3530,(R (R (R Z4994 u15 15) u79 79) u109 109)⟩,⟨⟨(R u4 Z986 4),Z7838,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u124 Z2287 124),Z3833,(R Z5352 u90 90)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2660 u113 113) u123 123),Z4206,(R (R Z5821 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7131,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u64 (R u32 Z1625 32) 64),(R (R u57 Z2929 57) u58 58),(R (R (R Z4911 u15 15) u79 79) u106 106)⟩,⟨⟨Z653,Z7479,Z653,Z653⟩,Z1974,Z3613,(R (R (R Z5016 u15 15) u79 79) u106 106)⟩,⟨(R u53 Z1038 53),Z2357,Z3881,(R Z5446 u109 109)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u53 Z2726 53),(R Z4489 u114 114),Z6760⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7234,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1813,(R u64 Z3174 64),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z669,Z7633,Z669,Z669⟩,Z2040,Z3713,(R (R (R Z5036 u15 15) u79 79) u114 114)⟩,⟨Z1123,(R u111 Z2433 111),(R (R (R Z4058 u15 15) u79 79) u90 90),(R (R Z5664 u106 106) u109 109)⟩,⟨(R (R Z1498 u89 89) u125 125),(R u53 Z2754 53),(R Z4730 u126 126),Z6825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12698 ok12698)
