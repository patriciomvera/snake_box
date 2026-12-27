import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 9298140914424935563348) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 107763145932836) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 8486457132691753697326) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 1022425977131155478) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7305703369191469744150) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 14227767301) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 8486529194683838267446) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389353557) (lf 999913473130086480) (lf 8389353557) (lf 8389353557)) (node (lf 1153056760108089528) (lf 7674728330355460833316) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 999903581216882830) (lf 963886877416013908) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 68723570860085) (lf 138553095848026) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 118756785979406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 1153043563551637572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 139649520484396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 8486529214475047567450) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 114361021104176) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 1080958476085460997) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 819754093462863924) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232641470535) (lf 1044959918857977888) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 1153035863883120662) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269907) (lf 15301927012) (lf 1269907) (lf 1269907)) (node (lf 93696104730988573316399126) (lf 1008908577555464250) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364418639) (lf 87970325725196) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513900345131196) (lf 1153030367398641702) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476967587) (lf 1008923973201428566) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 139654889193596) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 1153012773601722382) (lf 135805324288167) (lf 135805324288167)) (lf 3211553))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9298194935630231552044) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 140752723214348) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 118759872987196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849709) (lf 1026919677798481972) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1022421580158320678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 7674674284960909033504) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 9060335692) (lf 12684894349) (lf 12684894349)) (node (lf 31339772813353) (lf 15435874380) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338081) (lf 7231844329804901122060) (lf 6510338081) (lf 6510338081)) (node (lf 140203773386943) (lf 7674737344151785357360) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570650179) (lf 1135026961187029068) (lf 5570650179) (lf 5570650179)) (node (lf 15638241449) (lf 84672461881366) (lf 15638241449) (lf 15638241449)) (lf 3211569))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 123156980039726) (lf 103915728511117) (lf 103915728511117)) (node (lf 131956429430928) (lf 15235317828) (lf 131956429430928) (lf 131956429430928)) (node (lf 9445818464107209818288) (lf 17181573200) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 126456051843126) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139)) (node (lf 16577798361) (lf 8560262115688654241824) (lf 16577798361) (lf 16577798361))) (node (node (lf 14966841505) (lf 116557158711374) (lf 14966841505) (lf 14966841505)) (node (lf 94905178124558541550665770) (lf 125358553464916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622460577) (lf 1153029266142167052) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 1153035866433257532) (lf 3162371) (lf 3162371))) (node (node (lf 96218610196643) (lf 1144037459715145824) (lf 96218610196643) (lf 96218610196643)) (node (lf 125358554259588) (lf 1144031961552699470) (lf 125358554259588) (lf 125358554259588)) (node (lf 1941675) (lf 114359544709146) (lf 1941675) (lf 1941675)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 8264961094718503436332) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527527676485877828) (lf 9298194957620464107604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175177957) (lf 96768163708966) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 11543830572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 8265123225404600696878) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 119311307530437) (lf 1044959918186889238) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 7969840199041750106134) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 14362386518) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 116560715481146) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402701) (lf 1022439175700070488) (lf 8389402701) (lf 8389402701)) (node (lf 1007707) (lf 1153035864822644772) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 1008922873824018516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 131956428636256) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326223) (lf 8191327255104513048646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 1035922479140929580) (lf 3959808043) (lf 3959808043)) (node (lf 5436448781) (lf 9372081016405773746266) (lf 5436448781) (lf 5436448781)) (node (lf 8523735087) (lf 17181311024) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 11678031918) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 102266661453876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 1022418281489170468) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007253) (lf 8191291202118238208026) (lf 2007253) (lf 2007253))) (node (node (lf 12550627475) (lf 16107044869) (lf 12550627475) (lf 12550627475)) (node (lf 101717107859607) (lf 9298113878533520130106) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 101164465455116) (lf 15101321435) (lf 15101321435)) (node (lf 2089087) (lf 1153040263003439142) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 1035945570965700694) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 131948912164940) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076843046387410583718) (lf 1153025967741452302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 7822230230848925761582) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1022420479036063758) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363537) (lf 127556100358206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805715085) (lf 12214902838) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8412724202890844700724) (lf 132503030833297) (lf 132503030833297)) (node (lf 103971162662587912732344344) (lf 1022435873809694758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023655) (lf 7969840204539308245024) (lf 2023655) (lf 2023655))) (node (node (lf 103364831690892) (lf 119855693643852) (lf 103364831690892) (lf 103364831690892)) (node (lf 1405154423445192728) (lf 14227767374) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510288977) (lf 7674584201973245181964) (lf 6510288977) (lf 6510288977)) (node (lf 9408965512754617893054) (lf 8560226095687728234544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1135026961925505114) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 1135030259721961548) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 96767089967126) (lf 893027) (lf 893027)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3391869) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 138550143057966) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107619411) (lf 15235481688) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 17181687902) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 963872583764852794) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 100060793241654) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 1022431477373730878) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985305) (lf 7010510435711887654948) (lf 17248985305) (lf 17248985305))) (node (node (lf 12819062927) (lf 119855693643854) (lf 12819062927) (lf 12819062927)) (node (lf 94905178124557991190806554) (lf 139652204838996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564909216) (lf 1153035863212032012) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3514795) (lf 8560226103384309628990) (lf 3514795) (lf 3514795))) (node (node (lf 127005338427555) (lf 1080990363332509798) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1135030259721961550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 91270202834976) (lf 1958059) (lf 1958059)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 116559775957036) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 114360350015526) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887797121270329483268) (lf 954857687928700972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155307) (lf 8486511175887282241582) (lf 105015240155307) (lf 105015240155307)) (node (lf 134154915848402) (lf 1022413883174158368) (lf 134154915848402) (lf 134154915848402)) (node (lf 1859795) (lf 7674728322658879438870) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 14630469639) (lf 12416393367) (lf 12416393367)) (node (lf 1098981675520925860) (lf 125356808634426) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53332690034767) (lf 140753059471464) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056411) (lf 7674638259462424887334) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 1080980467727859796) (lf 1843361) (lf 1843361)) (node (lf 12685058221) (lf 131956697071716) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 7674539167076483022862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 8191327260602071187536) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3408231) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 1008900880974069804) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 9372026976508780085344) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 114361557975096) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 98964972601396) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 1022425978070679588) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 7969741125347505913888) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 16912523388) (lf 12550627475) (lf 12550627475)) (node (lf 135801968320663) (lf 9298185936127558189114) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202699612375) (lf 118756651761676) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544365527102) (lf 8560118009296671146032) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 1135024762902249558) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 981901273039798348) (lf 12819292335) (lf 12819292335)) (node (lf 62129454227529) (lf 1153030365788028942) (lf 62129454227529) (lf 62129454227529)) (lf 3260711))) (node (node (node (lf 204817) (lf 3457393) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 100067235512366) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 15235022880) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347121) (lf 114362497499206) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14027071633) (lf 963870384741597238) (lf 14027071633) (lf 14027071633)) (node (lf 1080961229026328720) (lf 8264979114614571089974) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 1022425978875985968) (lf 14564384981) (lf 14564384981)) (node (lf 17114783959) (lf 7674737335355692335136) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797007) (lf 125353251864652) (lf 10805797007) (lf 10805797007)) (node (lf 12416639145) (lf 15301640270) (lf 12416639145) (lf 12416639145)) (node (lf 12986944728738332016672) (lf 7674638245168773726220) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249067249) (lf 8191246182614638837816) (lf 17249067249) (lf 17249067249))) (node (node (lf 8412526040113556504708) (lf 1026943869403299936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1135039055815114828) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 114359276273686) (lf 909355) (lf 909355)) (lf 3211577))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1008901980485681198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 2097379) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 10256777044238889312262) (lf 1080966174076698682) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 6863008549520194945170) (lf 981884780365332534) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331868826) (lf 1044959921273897028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17248887001) (lf 7674638258362913259556) (lf 17248887001) (lf 17248887001))) (node (node (lf 14966513807) (lf 125353251864654) (lf 14966513807) (lf 14966513807)) (node (lf 103916399648923) (lf 126458199326806) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 84671925010446) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 8486322021408760414342) (lf 1135039056419192944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 126458200121478) (lf 1135033558256894030) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224444023323630321834) (lf 107762877497376) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 125355869110316) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 103365904662576) (lf 7584211047) (lf 7584211047))) (node (node (lf 774698310208405636) (lf 981879285692973100) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155279) (lf 9298194936729743179822) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022425977802244128) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8191246163922941165590) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 15033171975) (lf 14564139161) (lf 14564139161)) (node (lf 31339772698647) (lf 139650460008506) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701903) (lf 7674485122781442850828) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050675347516) (lf 7231979452087373643814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813457) (lf 1144030862511161428) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 138553901154406) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 7969714093854136991758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 1153043564356943952) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3211625) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 9298122878036193493036) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 124805710831654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341934) (lf 17181376568) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5435957261) (lf 981883683739484212) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1044959919126413348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 7969786161343779700768) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 17046741118) (lf 14698373275) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 14362001484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479638) (lf 8559964867118130970636) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358953151) (lf 1153024870511509552) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99517145063587) (lf 1008926172358901850) (lf 99517145063587) (lf 99517145063587)) (node (lf 1144019321196298414) (lf 1035945568885194828) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901)) (lf 3457325))) (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 11677581358) (lf 95119232770189) (lf 95119232770189)) (node (lf 16107962577) (lf 15235153968) (lf 16107962577) (lf 16107962577)) (node (lf 141303419117745) (lf 17181491270) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493337) (lf 1044959919931719728) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577650871) (lf 8191291205416773091360) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819112087) (lf 131950455947340) (lf 12819112087) (lf 12819112087)) (node (lf 833265998702641304) (lf 17046683726) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345490641) (lf 7231979437793722482700) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249050849) (lf 7969849227131725791292) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628540203047) (lf 1080987064931844192) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 1144030862041055310) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958125) (lf 91269800181786) (lf 1958125) (lf 1958125)) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1008901980485697582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 1022407285433204758) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7305658333195195957270) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 1105996) (lf 14429642899) (lf 14429642899)) (node (lf 11363716799950966136882) (lf 8486466144289054965814) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510305365) (lf 1022439174492110918) (lf 6510305365) (lf 6510305365)) (node (lf 1153056760913527000) (lf 1153022670682914852) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 999887088542466190) (lf 131950321729614) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 9224218816401005428890) (lf 123159932829786) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 96766553096206) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765))) (node (node (lf 2751782949) (lf 95669054717996) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 8486466160781729382484) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 127554087092256) (lf 7584194637) (lf 7584194637)) (lf 3490125))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 8264952087519248678956) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 9371927890719907987540) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 114360215797796) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 1105925) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 9298113871936450363438) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973385299) (lf 1022431474689376278) (lf 5973385299) (lf 5973385299)) (node (lf 2007219) (lf 7674674279463350894614) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 14228168788) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 9372080996614564446262) (lf 103915996995749) (lf 103915996995749)) (node (lf 8389353549) (lf 1022439175163199568) (lf 8389353549) (lf 8389353549)) (node (lf 1153055660596461752) (lf 1153029267752779812) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1318945) (lf 963886877550231636) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 139652607492186) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 127552879132686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 8191291226307494019142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 94563235102764) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 9298194960918998990938) (lf 5167996941) (lf 5167996941)) (node (lf 7449927759) (lf 118759067680816) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593105863934074886) (lf 1080958477495304236) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 105015105872015) (lf 7896026217641687826484) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641372183) (lf 140752723378208) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1153043560464629782) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269899) (lf 15435874309) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 1080966172667134010) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913288357932669026382) (lf 90169349013516) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1153060609606975676) (lf 7969930279830390702118) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 69823216672815) (lf 119852807864396) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 7305703364793423233038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244321))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 9371981911925203976236) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434573) (lf 15234875406) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 127555966140476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 1080962875541815348) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849705) (lf 1135006070466002996) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 1022424878693253158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 8560118000500578123808) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831690892) (lf 116557292929100) (lf 103364831690892) (lf 103364831690892)) (node (lf 31339772813337) (lf 16107044940) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690018385) (lf 7674566187574735667212) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099734106334) (lf 8191246178216592326704) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 1080983766262743130) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 1144034160575987788) (lf 13356277955) (lf 13356277955)) (node (lf 16175145129) (lf 87970996813846) (lf 16175145129) (lf 16175145129)) (lf 3326257))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 125356003328046) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728595) (lf 15235334214) (lf 1728595) (lf 1728595)) (node (lf 9445818464106941382832) (lf 127557845188696) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013756563) (lf 12483354682) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 131953610063926) (lf 12148170915) (lf 12148170915)) (node (lf 6376087579) (lf 1022431476971077688) (lf 6376087579) (lf 6376087579)) (node (lf 16577798329) (lf 1153040262600785952) (lf 16577798329) (lf 16577798329))) (node (node (lf 10403111055) (lf 116557292929102) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550665754) (lf 126458065109076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441441) (lf 1153030365653811212) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195139) (lf 8191327249606954909756) (lf 3195139) (lf 3195139))) (node (node (lf 100616656707747) (lf 1080989263820882020) (lf 100616656707747) (lf 100616656707747)) (node (lf 1630279) (lf 1135026961187029070) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 118757591285786) (lf 1958115) (lf 1958115)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9298239993616737894484) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 101166210285606) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 94563100622853) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 8486484154289517969454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 1022420479841370138) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056419) (lf 8191201127926667378710) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 1098981675520925874) (lf 117660227125306) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8389304397) (lf 1044959922616074328) (lf 8389304397) (lf 8389304397)) (node (lf 1007675) (lf 1153040262869221412) (lf 1007675) (lf 1007675))) (node (node (lf 1297089471455625232) (lf 1026937272199315540) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107373) (lf 138553498501216) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132933) (lf 7969669057857863204878) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 1153040265150922822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 1080958476085723180) (lf 3959775243) (lf 3959775243)) (node (lf 5167947789) (lf 8855464099248444571744) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 103366441533496) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 11678048302) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 12080218164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 1022420480512458788) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 1153035864151556122) (lf 2007221) (lf 2007221))) (node (node (lf 12550627467) (lf 16107217008) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841255) (lf 9298122885732774887482) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862871) (lf 107761535320076) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529118) (lf 1153043561538371622) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8338730055520019054755) (lf 1080981567239487574) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 138546787237964) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 7305793436785970806798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 8264952088618760306734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 1022431474152505358) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 17181425726) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 12214919222) (lf 11879456909) (lf 11879456909)) (node (lf 797232803100295312) (lf 9298194940028278063156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691792317210438467608) (lf 1044959919260631078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023639) (lf 7674728328156437577760) (lf 2023639) (lf 2023639))) (node (node (lf 12617728140) (lf 119855827861580) (lf 12617728140) (lf 12617728140)) (node (lf 1405154423310975000) (lf 14362001486) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288929) (lf 1153011673955860492) (lf 6510288929) (lf 6510288929)) (node (lf 17249067261) (lf 1153035865627951152) (lf 17249067261) (lf 17249067261))) (node (node (lf 6641602578041397330052) (lf 1144034161046044762) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 1144037459110920268) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 101165136543766) (lf 893003) (lf 893003)) (lf 3424567))) (node (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 15235530846) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 17181769832) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 981886982408585274) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 981884780365316150) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 1022425980218163268) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248985273) (lf 1153012775078117412) (lf 17248985273) (lf 17248985273))) (node (node (lf 14966546575) (lf 119855827861582) (lf 14966546575) (lf 14966546575)) (node (lf 105016045559987) (lf 119861129461846) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214564843680) (lf 1153040261258608652) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3383707) (lf 1153035866567475262) (lf 3383707) (lf 3383707))) (node (node (lf 127005875364007) (lf 1135033558995271782) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 1144037459110920270) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 96767761055776) (lf 1859787) (lf 1859787)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 117659287601196) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 9298167937122211463254) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 127554489745446) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731940491) (lf 963864884028997637) (lf 9731940491) (lf 9731940491)) (node (lf 97318524510351) (lf 8855446057362144362542) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098997070630109380) (lf 1022420480244023328) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859763) (lf 8560172038198548529174) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 78074720927756) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056379) (lf 8560081975002093977638) (lf 2056379) (lf 2056379))) (node (node (lf 15100813465) (lf 1080980467862077524) (lf 15100813465) (lf 15100813465)) (node (lf 139100905971885) (lf 138553766936676) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 6125039686479826386958) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293463) (lf 8560262142076933308496) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 1080958476085739564) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784527) (lf 9298194966416557129828) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 118759604551736) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 98964972617780) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1022431475628900388) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547861) (lf 6789194540624220913696) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 16912449543) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 9372080998813587701818) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070935) (lf 127552744914956) (lf 14967070935) (lf 14967070935)) (node (lf 115457101795695841518534718) (lf 7010609521500759752752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1144031962022789206) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833775) (lf 1080980466318344268) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282128667113555558440) (lf 7969930266636251168782) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 9297978763947629002798) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192721) (lf 16845635616) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 118760544075846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 981884783251111990) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 12214435894) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 15101272279) (lf 936845486160740400) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 8560181050895361425440) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819112091) (lf 126452763508812) (lf 12819112091) (lf 12819112091)) (node (lf 12416639129) (lf 15435874382) (lf 12416639129) (lf 12416639129)) (node (lf 123710025179345) (lf 1153018271025725452) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249067233) (lf 8191291218610912624696) (lf 17249067233) (lf 17249067233))) (node (node (lf 8412526040113757855876) (lf 1035951068523839584) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505183301) (lf 1144046255204073548) (lf 55530505183301) (lf 55530505183301)) (node (lf 811051) (lf 118757322850326) (lf 811051) (lf 811051)) (lf 3227961))) (node (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 1135002771931103278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 2097403) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899))) (node (node (lf 10268893331) (lf 622597) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 1080963973643878454) (lf 1482805) (lf 1482805)) (node (lf 1126021967331803290) (lf 140752723673156) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17248886969) (lf 8560081973902582349860) (lf 17248886969) (lf 17248886969))) (node (node (lf 14966841495) (lf 125353386082382) (lf 14966841495) (lf 14966841495)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843875) (lf 87970459942926) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 8191246189211708604484) (lf 3260681) (lf 3260681))) (node (node (lf 8486322024707362447494) (lf 1135039056553410672) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 1144040757645852750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 108862389141536) (lf 1941613) (lf 1941613)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 119860392116362) (lf 9371981935014948159574) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523751535) (lf 104465416306736) (lf 8523751535) (lf 8523751535))) (node (node (lf 43433863553039) (lf 1026915279751708677) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458762415) (lf 9372080992216517935150) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 1022431475360464928) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 8560181045397803286550) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 102259816497210) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938767) (lf 8190993956846249820172) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304224719037) (lf 7674701309857208188966) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2617548835) (lf 1144030862645379156) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 1153009475066789902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 1153043564893814872) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3309929) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 8486511174787770613804) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 15234859020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 104466221613116) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 981883683873701940) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 131953475846196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 140752723410980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 8191147090228696973344) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 17046683655) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651826838) (lf 14630469708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1153003977374351372) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 7674728336952530599984) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125905424130211) (lf 1026940570734198874) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 1008926169741606988) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 1153040261392826382) (lf 15638257893) (lf 15638257893)) (lf 3522861))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 116559910174766) (lf 103915460059277) (lf 103915460059277)) (node (lf 15034097808) (lf 15235219512) (lf 15034097808) (lf 15034097808)) (node (lf 9445818464107210014928) (lf 118761215164496) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5570256915) (lf 1026920779524898870) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 14564368537) (lf 140752723509296) (lf 14564368537) (lf 14564368537)) (node (lf 17249001705) (lf 8560226086891635212320) (lf 17249001705) (lf 17249001705))) (node (node (lf 14966595735) (lf 138547391594572) (lf 14966595735) (lf 14966595735)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 7674728317161321299980) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304224686305) (lf 7969885255928744820796) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88858040197222780681601030) (lf 1135030260326170720) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 116561454579844) (lf 981902372551442510) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941731) (lf 96767358402586) (lf 1941731) (lf 1941731)) (lf 3391803))) (node (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 1035923578652573742) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022408384944848918) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7674593214670058078230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782145171) (lf 638981) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363716799950764785700) (lf 9298140897932261146678) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510305357) (lf 1044959921408114758) (lf 6510305357) (lf 6510305357)) (node (lf 1153056760913526968) (lf 1153024869706203172) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 999903581619568790) (lf 138547525812302) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9224227823600260169882) (lf 125358956118106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 101164599672846) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149))) (node (node (lf 3288670247) (lf 783720898263105580) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 9298122900026426048596) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 17181179936) (lf 7584194605) (lf 7584194605)) (lf 3359055))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 100067101294636) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 8855446078252865290324) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 127554355527716) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 11543085061) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 8043744282121173909550) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973385285) (lf 1022435872735952918) (lf 5973385285) (lf 5973385285)) (node (lf 2023651) (lf 8560117995003019984918) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 14228185172) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447589) (lf 12482871354) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256205) (lf 1044959922079203408) (lf 6510256205) (lf 6510256205)) (node (lf 1024123) (lf 1153030367264423972) (lf 1024123) (lf 1024123))) (node (node (lf 158331889188880) (lf 981901275925528660) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570810925) (lf 125359358771296) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 17181032462) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 8560226107782356140102) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 981879282807177260) (lf 3154485291) (lf 3154485291)) (node (lf 5436448837) (lf 9371981937213971415130) (lf 5436448837) (lf 5436448837)) (node (lf 7449927727) (lf 122057602613296) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 1135001673023848492) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 8043600170231632674868) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 1022408385884373028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 7010609509406131847194) (lf 2072821) (lf 2072821))) (node (node (lf 1532059) (lf 15436128358) (lf 1532059) (lf 1532059)) (node (lf 105015777091751) (lf 1135009369000886330) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 91268860657676) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606910140) (lf 8191291208715307974694) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11476983971) (lf 1026938371710943318) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 123151745400908) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394278) (lf 7674638246268285353998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9372080991117006307372) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 1022399588314824718) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 17181409340) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456911) (lf 1144013270325116980) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849681) (lf 9298122882434240004148) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 7010609512704666730528) (lf 7986667575) (lf 7986667575))) (node (node (lf 10738679948) (lf 117656670355532) (lf 10738679948) (lf 10738679948)) (node (lf 11511025036863824265240) (lf 16912449612) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018337) (lf 8560009903114404757516) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106302) (lf 7969930285327948841008) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905692598437) (lf 1080983766396960858) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 1026943867054456908) (lf 13624713411) (lf 13624713411)) (node (lf 1080992019110461608) (lf 90170020102166) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375413))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 126455514972206) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 15235416144) (lf 5839167571) (lf 5839167571)) (node (lf 9445818463007429755056) (lf 17181638744) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161240211) (lf 102263507484730) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 1044959920468590648) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577667257) (lf 8560289137286418513952) (lf 16577667257) (lf 16577667257))) (node (node (lf 12819062935) (lf 117656670355534) (lf 12819062935) (lf 12819062935)) (node (lf 94905178124558541550600218) (lf 131955623329876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345375905) (lf 8191291194421656813580) (lf 141302345375905) (lf 141302345375905)) (node (lf 3416479) (lf 7674728344649111994430) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 1080989263955099748) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 1144034160575987790) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 127553684439066) (lf 2056431) (lf 2056431)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 11543347244) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 9372081013107238862932) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 103365233573926) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652990688889487364) (lf 94566926090284) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 9298140893534214635566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098997070630109380) (lf 1022407286104293408) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056403) (lf 7674701301061115166742) (lf 2056403) (lf 2056403))) (node (node (lf 5973155865) (lf 14630469637) (lf 5973155865) (lf 5973155865)) (node (lf 1098979476296319140) (lf 119859250413626) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 1044959923018727518) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 1153043561404153892) (lf 2072827) (lf 2072827))) (node (node (lf 1319065) (lf 1035944471454072916) (lf 1319065) (lf 1319065)) (node (lf 139100906021037) (lf 139653010145376) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 8191029986742780477454) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 8560289158177139441734) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 1135001672419475500) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 9298194964217533874272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194343) (lf 104465953177656) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 12080685108) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 12080234548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 1022421580024102948) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 7674584212968361459744) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 16107233392) (lf 14698111115) (lf 14698111115)) (node (lf 100617327796375) (lf 9298140900131284402234) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321431) (lf 108861046964236) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 6936804530807277813808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 1080981567373705302) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 139646433083468) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 7674728318260832927758) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 8486313017503677579310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 1022435872199081998) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 114362363281476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 100064484229174) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328744) (lf 102266795671606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691792317210304249880) (lf 140752723427366) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023607) (lf 8560172043696106668064) (lf 2023607) (lf 2023607))) (node (node (lf 12617777292) (lf 123154228576332) (lf 12617777292) (lf 12617777292)) (node (lf 101717107974313) (lf 14630469710) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510223393) (lf 7010555458514021908492) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002353) (lf 8191327243009885143088) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1135032458745249868) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 103364159832086) (lf 892971) (lf 892971)) (lf 3473719))) (node (node (node (lf 756688309946728580) (lf 3441021) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 130304812884109) (lf 95662746730542) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586579) (lf 15571116136) (lf 6107586579) (lf 6107586579)) (node (lf 1007735) (lf 6051225692985136201750) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 1008908580038639674) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 1008906378532192310) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 1022431477776384068) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443580633) (lf 6789194542823244169252) (lf 16443580633) (lf 16443580633))) (node (node (lf 14966841499) (lf 123154228576334) (lf 14966841499) (lf 14966841499)) (node (lf 105016045559979) (lf 123159664394326) (lf 105016045559979) (lf 105016045559979)) (node (lf 1153045214162190496) (lf 1153043559793541132) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178761) (lf 1153040264614051902) (lf 3178761) (lf 3178761))) (node (node (lf 6715398561535624495238) (lf 1144040758250029158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 1135032458745249870) (lf 117661100425350) (lf 117661100425350)) (node (lf 1859755) (lf 101165807632416) (lf 1859755) (lf 1859755)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 9371954913417183887446) (lf 6107521035) (lf 6107521035)) (node (lf 1135039063399366828) (lf 17181229094) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11610988683) (lf 963864887183458348) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 9298167915131978907694) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154714497220) (lf 1022421579755667488) (lf 134154714497220) (lf 134154714497220)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 15033171973) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930791) (lf 131953878499386) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001999) (lf 5903597691702104670220) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072701) (lf 7674674288259443916838) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 1135023663256404052) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 139653278580836) (lf 16980091061) (lf 16980091061)) (node (lf 9003074083391570215076) (lf 6493974567954688507918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326231) (lf 1153040265822011472) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 1135001672419491884) (lf 11745452195) (lf 11745452195)) (node (lf 43435743043599) (lf 9372081023002843512934) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 122058139484216) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 954862085975212084) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 1022435873675477028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 6936768493214165762080) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 16912539772) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 639052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587355) (lf 17181016076) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953199) (lf 8191201142220318539824) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88253503491431971867082756) (lf 1144031962157006934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 1135023662652096588) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960348811304) (lf 8191291195521168441358) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375405))) (node (node (node (lf 598033) (lf 3506545) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 102266258800686) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 15235055652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419314385) (lf 122059079008326) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7674638256168252850316) (lf 981884783385329718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1080961228892078224) (lf 12214452278) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384921) (lf 1022431476434206768) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 1153030366995988512) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966595739) (lf 126452897726540) (lf 14966595739) (lf 14966595739)) (node (lf 12416622761) (lf 16107044942) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490649) (lf 7010609501709550452748) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904033) (lf 1153035866164822072) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1144052852273938508) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 127553416003606) (lf 614443) (lf 614443)) (lf 3277113))) (node (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 963865983540903982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1022401787874983958) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 12282175639) (lf 1089612) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286629) (lf 1135007169977630774) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126020317460381850) (lf 1022431477910601798) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248755897) (lf 1153018272636338212) (lf 17248755897) (lf 17248755897))) (node (node (lf 14966841487) (lf 126452763508814) (lf 14966841487) (lf 14966841487)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 90169483231246) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 8560181070686570725444) (lf 3293449) (lf 3293449))) (node (node (lf 8486322024707295297670) (lf 1144052852743716988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528773) (lf 1144046255204073550) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 114359947362336) (lf 7584194661) (lf 7584194661)) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 131952938975276) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 9298167939321234718810) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 107763951239216) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961448974183116652550) (lf 1026915281966759980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 100067638165556) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775720983) (lf 1022435873407041568) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 7969930271034297679894) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707979) (lf 15301640197) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 1008908577555447866) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 82472767504396) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224653501) (lf 1153025969352065062) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87650737709102135901454371) (lf 981902375437156438) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 7305658328797149446158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1153049062854688862) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 8855446056262632734764) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1022405085738827788) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 107764756545596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 1008905281503756340) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571222) (lf 1022413883576811558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 8560081971703559094304) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894363) (lf 17046757502) (lf 12684894363) (lf 12684894363)) (node (lf 9076653868811560468630) (lf 15033172044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338137) (lf 6493974566855176880140) (lf 6510338137) (lf 6510338137)) (node (lf 141304358887615) (lf 8560172052492199690288) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413499043) (lf 1026940570868416602) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1026940568519524428) (lf 4765294659) (lf 4765294659)) (node (lf 16175145191) (lf 8560289127390813863950) (lf 16175145191) (lf 16175145191)) (lf 3408175))) (node (node (node (lf 1253511) (lf 3473779) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 117659421818926) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107839632) (lf 15235252284) (lf 16107839632) (lf 16107839632)) (node (lf 9445818464107210014896) (lf 122059750096976) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403111059) (lf 1135007170581987382) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 1022420481854636088) (lf 15101272217) (lf 15101272217)) (node (lf 17249001689) (lf 1153035864554209312) (lf 17249001689) (lf 17249001689))) (node (node (lf 12819112079) (lf 138547525812300) (lf 12819112079) (lf 12819112079)) (node (lf 34638710399003) (lf 119860995244116) (lf 34638710399003) (lf 34638710399003)) (node (lf 141302345490593) (lf 8191237151226128269324) (lf 141302345490593) (lf 141302345490593)) (node (lf 17248952545) (lf 8191246184813662093372) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811084653856798556166) (lf 1135030260460388448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 1026938369496236110) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056429) (lf 101165404979226) (lf 2056429) (lf 2056429)) (lf 3440955))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 1135002771931119662) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1022413882503069718) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 1153012774138593302) (lf 2023669) (lf 2023669))) (node (node (lf 14429905047) (lf 1089614) (lf 14429905047) (lf 14429905047)) (node (lf 11363716799950966136868) (lf 8412724203990356328502) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8389402715) (lf 140752723689542) (lf 8389402715) (lf 8389402715)) (node (lf 1153056760913395896) (lf 7674701308757696561188) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 999903581619568782) (lf 139646903238734) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 107761669537806) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 1153035866970128452) (lf 3244301) (lf 3244301))) (node (node (lf 3825541159) (lf 7822203208151649861676) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 9371909876321398472788) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 96768029491236) (lf 8389501029) (lf 8389501029)) (lf 3408207))))) (node (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 819749695282135084) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9298167936022699835476) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 17181212708) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 11543814188) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 9298122879135705120814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308436063486623812) (lf 1022439171270885398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 7305757412386998288406) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 14362001413) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163571364) (lf 12482887738) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389402709) (lf 140752723771472) (lf 8389402709) (lf 8389402709)) (node (lf 1040507) (lf 8191291207615796346916) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 981901276059746388) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 126458870415456) (lf 12685107381) (lf 12685107381)) (node (lf 107598382910851810972958756) (lf 5682272792713718054926) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260687) (lf 1153035867104346182) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 1008900880974053420) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 9298239996915272777818) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 127555160834096) (lf 8523735119) (lf 8523735119))) (node (node (lf 11745222795) (lf 1144008871808172037) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 8486322028001467220020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215151126) (lf 1022413883442593828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007269) (lf 7969930273233320935450) (lf 2007269) (lf 2007269))) (node (node (lf 1794203) (lf 15436144742) (lf 1794203) (lf 1794203)) (node (lf 105015777091735) (lf 8412670162993851039802) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 96766418878476) (lf 140202833862875) (lf 140202833862875)) (node (lf 1139548161054703804) (lf 1153035864956862502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013854883) (lf 1026938371845161046) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 125351037091916) (lf 12819325111) (lf 12819325111)) (node (lf 8781695141208057757862) (lf 8191147080333092323342) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522851))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 98967723868206) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 1022405085873045518) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 114361960628286) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940559) (lf 1144013270459334708) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833321) (lf 9298140896832749518900) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 1022431475763118118) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089207) (lf 7674692299359418548256) (lf 2089207) (lf 2089207))) (node (node (lf 12617777306) (lf 117656804573260) (lf 12617777306) (lf 12617777306)) (node (lf 11511025036863824265240) (lf 17046683724) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 1153009474932572172) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099733975230) (lf 8191291214212866113584) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229469349) (lf 1135026961791287386) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161584323) (lf 1080987063388209228) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 91269531746326) (lf 909421) (lf 909421)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3375485) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 131953073193006) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 16846028880) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 127558247841886) (lf 974965) (lf 974965))) (node (node (lf 945853788618670227) (lf 954865384510095418) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550856883) (lf 139650191573046) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 1022421581634715708) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985321) (lf 1153043561135718432) (lf 17248985321) (lf 17248985321))) (node (node (lf 14966546583) (lf 117656804573262) (lf 14966546583) (lf 14966546583)) (node (lf 94905178115550791936065562) (lf 138552693194836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976446263456) (lf 8560226075896518934540) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3482023) (lf 1153030369009254462) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360931) (lf 1135032459349426276) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 1080987063388209230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 90170691190816) (lf 1958091) (lf 1958091)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3178841) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 11543363628) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 9298140915524447191126) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 104464745218086) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 94566926106668) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 8412724199592309817390) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761551708356) (lf 1022408385615937568) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056371) (lf 1153025968278323222) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 14630821978) (lf 10805780631) (lf 10805780631)) (node (lf 1098981675319574692) (lf 123157785346106) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690034775) (lf 140752723886174) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089211) (lf 6789194543922755797030) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 1035944471588290644) (lf 1319057) (lf 1319057)) (node (lf 16980091067) (lf 126459138850916) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1153003977508569102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 1153043563685855302) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1144008871808434220) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784583) (lf 9298240000213807661152) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114734831) (lf 107764488110136) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 12080701492) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 116560312827956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 1022424878559035428) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549845) (lf 7674593220167616217120) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698373275) (lf 16912449541) (lf 14698373275) (lf 14698373275)) (node (lf 105015642742935) (lf 8855446063959214129210) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 114358605185036) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 7674674293757002055728) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528894275619) (lf 1135024762768031830) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 963886874261880908) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 8191237152325639897102) (lf 62129454243941) (lf 62129454243941)) (lf 3227943))) (node (node (node (lf 139271) (lf 3441009) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 9297969756748374245422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 15234940950) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347153) (lf 127556503011396) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879587985) (lf 100064484245558) (lf 11879587985) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 7896044233139708969014) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709622509781) (lf 1022421580829409328) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783975) (lf 1153029267484344352) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797015) (lf 123154362794060) (lf 10805797015) (lf 10805797015)) (node (lf 12416639157) (lf 15033172046) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 7231916387398939181068) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002337) (lf 7674701319752812838968) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 1026943869269082208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1135033558256894028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 108861718052886) (lf 909411) (lf 909411)) (lf 3178809))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 981880382318805038) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 16846225512) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 7231817313704694988822) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 1008908580172857402) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1135007169977614390) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868874) (lf 1022439174357893188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16443449529) (lf 7010555471708161441828) (lf 16443449529) (lf 16443449529))) (node (node (lf 12819030159) (lf 123154362794062) (lf 12819030159) (lf 12819030159)) (node (lf 105016045559963) (lf 125358687682646) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 82472901722126) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 1153049060707205182) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 1135039055815114757) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 1080990361923141710) (lf 126457193447558) (lf 126457193447558)) (node (lf 1663147) (lf 103364830920736) (lf 1663147) (lf 1663147)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 123156845821996) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 8486529212276024311894) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 101166881374256) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 981879282806915077) (lf 11611021453) (lf 11611021453)) (node (lf 97318524477583) (lf 9298185929530488422446) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154915848388) (lf 1022424878290599968) (lf 134154915848388) (lf 134154915848388)) (node (lf 9224480056518695862450) (lf 7969885235038023893014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563942553) (lf 15033475168) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930775) (lf 138550948364346) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701911) (lf 7305550241306580729868) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389566525) (lf 8560118003799113007142) (lf 8389566525) (lf 8389566525))) (node (node (lf 15100813465) (lf 1135023663390621780) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 131956831289446) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 7674566188674247294990) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 8560289163674697580624) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155205) (lf 3506535) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 8265105209906579554348) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 124805576613924) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 127555697705016) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 963869285229969460) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672337) (lf 125356405981236) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415255) (lf 1022439172210409508) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 7674638256163890004000) (lf 16443416757) (lf 16443416757))) (node (node (lf 14698111115) (lf 17046683653) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 14227767372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587351) (lf 7674521151578461880332) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 8560136023695180660784) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 95119098552483) (lf 1008926172224684122) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 1144030862041055308) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960214593576) (lf 1153035863346249742) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3440941))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 11677564974) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353681) (lf 15235072038) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 127556637229126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 1008906381015384118) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1022435874480783408) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 7969930276531855818784) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764239) (lf 131950321729612) (lf 10805764239) (lf 10805764239)) (node (lf 12416622745) (lf 16912449614) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 1153024868095590412) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249050865) (lf 7674701321951836094524) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199971) (lf 1080987064797626464) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926090784102505085681668) (lf 1135023662652096590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 17181098006) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309881))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 981880382318821422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1022405086409916438) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1153009475603660822) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 622599) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593337380) (lf 8855392018564662329398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 1022435875957178438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 15638143161) (lf 8560118002699601379364) (lf 15638143161) (lf 15638143161))) (node (node (lf 855771900466610318) (lf 126452897726542) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 91268994875406) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 8412679184486756958292) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 118757993938976) (lf 8389533805) (lf 8389533805)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 138550008840236) (lf 15637881001) (lf 15637881001)) (node (lf 5167996997) (lf 9371954915616207143002) (lf 5167996997) (lf 5167996997)) (node (lf 7584210991) (lf 108863462883376) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593089371192508422) (lf 1035922481221517356) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105904807) (lf 819754093328646196) (lf 105015105904807) (lf 105015105904807)) (node (lf 48934106488855) (lf 1022439171941974048) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 8191291199919214952470) (lf 7852564565) (lf 7852564565))) (node (node (lf 1270064574753816586) (lf 15301910628) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730989123407855654) (lf 1080966172667117626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451407) (lf 84671790792716) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606975724) (lf 8191246172719034187814) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11208532131) (lf 981902375571374166) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 139654083887216) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 8191102044336818536462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 8855464070661142249516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523156041) (lf 1022431474018287628) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510992464) (lf 114361826410556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 1008905281637974068) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526737) (lf 139650057355316) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076770979996205891734) (lf 1022420480646676518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 1153018272367902752) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845197) (lf 8926117964) (lf 12684845197) (lf 12684845197)) (node (lf 1515577) (lf 15301640268) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 6789122472035066576908) (lf 6510338129) (lf 6510338129)) (node (lf 141304358756543) (lf 1153029268558086192) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692565667) (lf 1035947769988956250) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 1035947767908483148) (lf 5570601027) (lf 5570601027)) (node (lf 16175145189) (lf 1153043559927758862) (lf 16175145189) (lf 16175145189)) (lf 3457327))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 119858445107246) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430928) (lf 15235268670) (lf 131956429430928) (lf 131956429430928)) (node (lf 8892402629997261095088) (lf 127557308317776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 12482723845) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (node (lf 1008925627905638552) (lf 1022421581366280248) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249001657) (lf 8191327234213792120864) (lf 17249001657) (lf 17249001657))) (node (node (lf 14966595727) (lf 139646903238732) (lf 14966595727) (lf 14966595727)) (node (lf 33539064487963) (lf 123159530176596) (lf 33539064487963) (lf 33539064487963)) (node (lf 141302345441489) (lf 8560172032700990390284) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564759124345056) (lf 7969930291925018607676) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88859811120682653817520134) (lf 1144037459580928096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 1135024762163740750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941707) (lf 108861986488346) (lf 1941707) (lf 1941707)) (lf 3473723))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 8412670156396781273134) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 1022420479572934678) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 6789194535126662774806) (lf 2007267) (lf 2007267))) (node (node (lf 7896026202252887867526) (lf 1105998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447603) (lf 9298167919530025418806) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107603021) (lf 1022435876628267088) (lf 6107603021) (lf 6107603021)) (node (lf 1108019664322756792) (lf 1153025969217847332) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 999903581619536014) (lf 139647037456462) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 33539064504365) (lf 131956025983066) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 8560262135479863541828) (lf 3326221) (lf 3326221))) (node (node (lf 7046766631) (lf 8264925065921484406828) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 8265123246295321624660) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 101166076067876) (lf 7315693645) (lf 7315693645)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p29603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bea882c03700720b041168272a207092c41388610f6d44063df87de90b72184231885a9fb73f6c33d50ff80720b7c1a7830ca1fb06cc65550fb83f2332a803d00700ad43e6149829906f543de02b9007012143b611890eca1eb18bc3a250f38c5a1692878c9c721df11c424a458f8aee163a419c83310c21ffa2c7c6a70b7e163a876c38b04ed43ae26884b8a1d3214c41450e789ae124a872c6210b351dc642f877100ad438e34c85fd0ae20c3418581ad06fa161438c90e1904e218443650df822201b286ec29503dd436e25784b502fd4366407878b90c61e2a86bc4dd00d942d608a90b490b321ac42c867aa1ab43545058381140143561c183851551434e0c390bda17a1e3a868c5031795433e1ff84cca00f42e43b74c158f46062a608c4fd18012ffe5ff850b17752f86608850f0a22144c5f04c11a00e2fac28d8c1497cb304428a8be497b7145c28c8bdaa19b2de4803c51d16d930765bc8c018a022d7a5e0cbc118022f2427f8c06980313e427d8bb4978330745e0850518011dee803877aa1971374864c45700d9431e5d083a114d1431685d8ba096071aec3618b028f9721843e550c38d424306430885b90b619ea408c85f102142fe3cf878190c61e0285ec85f0f4542ee58b839f15c942e6432877aa16f045c85ac0cf00d942ce27c8996937b034403649bb937a26ec0364bdd8a3a147c5ee50b187f242be266877380ae1dcc40948059022217c40250ad807601b2855c047056142a6063806ca14f04640364fb18e1a3ec224bc47707960fb2247c48f0d02125a841c71109e613c42f39082a14b41f427a85f108fe11f4119822f005d428e1e583c3091942860928fbb87163eea829c70f0c6e414a84fc70f0d9e18cc3a2509d8e160e7c40f50158e22405284dc70d2029202e430880aa13311c427747fd8c3a110c2eb87fd0871425e41088029e1b3e042c08f0ca12b186c28e86bd2095424e08c821b2123034c036508f8fca1f82846c7cd2117214c41a5089824e05ea80dc70b073e406a43ac8750fb21cb6383872d0ce60d82843cfd710cd421632082b30551420e3438748a10317742ec83b51f451fee43b87faa03f15cc80f4d4d8492353283fc6bb0c421caa83ec5eb0d2213d283dc3e50b3541e63898fab06f23eb417682ef20891e5e4318796a0ef1e9483ac77300ad3eae38985ef047608f47d548418f461f4e42f87d28ffb210443587fc902b20543ebc81b0fad129e23484a681eb03d403650738c361caa838c8450bad41be3178742a0871c4c34a82ed05de410c27b48698e2621a4278506d8e2604bc27984f10bde21a634a837a8ecb1d94434506b8886190a834c2e720491dae3b588670e31419e092905e8e631c1c39850658d5e1c8a831c6270e613f263898fc8903f1afc39747698ed2207a830c4c7094d417e38982e7074e0dd282ec47308ea00ba168c713075e1d22166c2d100d20b3282dc713027240ea260c6d901fa0cf225dc4c10d0e12ea82cc6290e0e1afc1d1872ca0af1ef482ac7070d761884396459f8ae6167a829c3ad0e8941461d98744a09f084c1068590a09b15e42be81eea0973edc395483f8ed620fc2eb50498bae219c43b883ea08f136403650338e2640ca40bc86b102d411620c9043882e00ba7e9cfd3102d0e361c6861304e141062d7859ca07f408c43d503d8af615f4017503b88ee14cc27b50398d7a148439547f790a61fda81bc86910d6213281acfb3109540ce1c78726a063186c817c7070e5940b62bb86ad0c1e1642815c713202540a60d382e703e9409636c80fd066d1ef680888748ecf15cc3ed87df0eca1d9c3de8831108a0a34812859ea04f1a542615025886a175a811c861106540861c583729f6b3ed42eb501f87ca167a80ec0cb05a5406e16e8360a0331194252501788ee1b6429980fd09851cae383872aa02b1abc38f5013824a0dea808c87710cd1efe42987bea01f012c0f686351fc540361a480570faa1dce4248772a0170f0c1f75009807208340cf81ce86230c9c1ac4307860e1a0c188500790ca1e82802c47709e1400e16f83369f4f1b5c7d35001895212c434b4ebda0023acc1058ebca003081c1048ec29fff3ffc77084051dad3ffe20384031db53ff60cf81cc9ff71aac1854ff5809a3fd27fcc5770af60f727fbc20f041a09c27f8cff11d9a0ff476d4ff587920fb27f9c1a5047d3fc620284011d953fbe38982310be13fb6025821100d93fae10383449bdf04fc6f74fe9809a01b27f3c26105a93f96355830e9fc3012c7f04fe3841a012c0cf81f09fc307c400b806c9fbf012c10781f28fdf218c3f74fdd832214bc2b44fdb90b621843ee4fd980ce137a09bc465098e1292099c133026e00ba7ebc8770fb13f5638382dd0d7e0da47e1872c9fa71d9443c4fd181fa06027d4cfa909ed0d9638383a10c5208a43988fc306c93ef62b886a10c023ef27e7c0fd09793f36170830e9f9715dc2c74fc986ea0ddc34185e10e4d3f1e36c86969f8b1a7430283850e313f0e43c8fc190d61f6a7dfc2db06c13ef60d985889f7708c41bb4fb98e0e18a4112872d1f6f175c43c8fb590d621027d9c87710e93ec635787269f5f1da443f4fad89ea1a541bc4fab89ea3ea623e847f005d3e9e2bc863503d616aa7d2c3c907e53e8e36987489f43145420683e508713e7e033806b05a9) (ReplayFast.packedGroup 6 0x6723ddc7e50f7510264108408901b208440648079042201a3fcc8210ff1209e42990709037214c42847c790c21f1a3f6c861104d1f8e3f187ec8feb1f8c41e47f38fc61fca3f4c81b10751ece40d87b28023219400847ab90ca1fa23ccc8650f311d8643187608f4f218c3d5467b90ba19ea3bbc8570cf5175e42385d68eeb210c2eb44098fea10220cec7a70339015e3bb80568edf1dd402b476d8ede015a3b1c76d00ad00463b180108fc31f843f288810e65410630c85732081418e383906286c31c2c1b043698e160da21b1c70b06c50d9e38583668e671c1c39944e58e1213922c2c5710b09161e2b885868b1315c42c443c9809a0f22775c70f1dd543d638790f4a1e715e48794497809a125a7ddc7131f75428638990a0a0df1c3c8375029809640a2807c20d201d41963869064a09f15dc827500b809a402a1c6c231071940e63139038a0771c4481d50058e2240127fec20d1ff907b602581ec83df012c0f741f1809607c20fac04b03e90fce02683f287df01341f743ed809a0fb21f8c04d07e13e960268fa48e8f1c3c3a347458e1e1d123a1c70f0e851d2638787489f471c3c7d141f3809607ca0e6c039039913ce38884f289e31c44278437b8e260dea27bc71109ed13be38884ee89eb1c4427a50998e224262391c70d0e4506ae2be81aa879f15ec1e740a9808e02a22d5c5790b5503fe02480fe813300dc04c45918aee16422c9c5770b2516a62bc85a88b4f15e42d345a58af216922d1c5790b45072e01c81ca83a700e40e941cf8072073a0e8c03903a10f7601d83dc87b700ec1ed43df80760f7a1f0c03b07c10dce389837286eb1c4c1ba43778e260dda1bcc71306f13f163828fc48b2b15dc2ca47278e1a1c9a392c70d0e491c8638687208e3f1c3438f51218e0a4482809c0392025163e304858ea20b1834882507d8e2241f2826c04b20993fe601d8ff89a97091c1218d4a8ec31d840085133820a4032898c0830be144be5ce8a69056a287a896c5ed047a08ec34b912b88f211ec01751298bda17ac044903ca24f0cd40b983389f5f05340a380790131200e7d7880287930f241f751258cfe1a1437c5123808e012c15550218af207ac81051218e121c2c596511f8d4e15dc2c886fb042e444288ec6a70b7e1be288dc6010366092a88cc2e7074e1302883c04d09753f3e2be85ed039e09ca619c5710ae630ca60cc6bb0d7a306278ec52d1f9d36a66d4827f1e39304e1a9910697bf304c28c851717bd304e5f485211825439e36586a909a21bf2381c6a921cd1c06380867d0e05445e86b856ca22b044c08886fca2231be437d811906b1443e35484710d2d441e1a8806ca1db2e641f28b74a0a71b342e183510df5404e02f801f039d3f86024804b06791dae382876a9e333ecc4114eff8ae6189436181d90b3921d638288748f9b00ec3e64ef98ae2208c3e2858505ee16b419f86fa906b1a642fe87198e0a1c623ecc5792041016649887050076163c6398059220a20d448f88ad110e17f434c90ff11924424470822707061f6477589390ed6406a775c6c721e91f6616e9105110e0e0c113803b0b1e247c34c85fd0e0a0e6c3ec483580b24414498803b0b1e00e4179891f110e0e140d98835220d3ba63639052906b016411b8c731dd220d43449012906b3ba403182f300ca31cc49880590076163c48f9105110e06cc41a8359119208dc03080391dfe3be418a8eeb20263f8434185bd0df53ba61d58058906b08dc17383a506f604bc487850311e91f6e3e487b990a61ee23e6c4d7091d016602c89310d2219fc01d84950f6f23d43b3c50b12050166498803b0b1e016400b803900ca31cc3b390ed0e521edc48f88a911c222b42b8862904520e8487f81ed11920ee481086bf05ba24940ec8f191dd216042ce8831106a21ac42987db0f9a406c18f837d067e0c1a884c3871f9b00e43558fcca1db24e4363906f1c1f14bc29a891709fa243a3dbc039115a1aac88447678076163c02c801700ca1edc0f690210ece43b4394806500b2005c0f683b91152238446489250742076470750ed923e2324454892503b20164032801703da00e4876888703663baa3b3cc730ece24e4363906f02c243d23b3c05900ca005c3db81ed204224c401d858f18e6443c49c87050d8e43d41cd891f11522384464892511fa17f41c082291f7e189436181d90ecd3efe1148fbea21f31cc49c86c721ea00dc888836f028940862de86c921e5356612985f08f6f00ec2c787b7123d211680881d505660a1a3dbc6cd12620bcc030806518e6211416590110f6e0e6401c8887070a06cc77d47b780c2019416585fd0ae21a741738d591272221c1c281b31152249431482250d7640841cd90130bd219742d685851046209c43b8861105e1edc2ce827d0495408601c83a71dfd40462de862d0cb935661d490f4908b24c42fe85710d9a1c1401b803b18e6443c87a8939115218a481088e1070208a416d83a106c21f7c42988450bae23d4211841f1ab121d638c901110e920064298800a0430b9c1189020a22714743955111806e0532887c931073617f434e8705115243b4470838104520b6c3ecc3610ed71dac3ec50578e0a415c38c510d85e21a5a87fc6ab21fd442e3858229073a0d82876c037007243b2884c2e1070e0c3a414c2f71052214c3e451078732)) (q (ReplayFast.packedGroup 6 0x219292cc3a91f45495e35f902e83a7085c0e9525582da0de291fc7d92022494c107923ea4a718b42de865aa35b15e436a91aca4a31e1c3ce51ad88de46b2332d14f0e55198e33285d90cc5218e2b9886289d31a542748fab06f5493e2988748a49b21bc925c81b0c7d410e27b84192085492623b84b8a2271af488952478ee23052922c6cd235d490e2068438a0b7416c09c85ef06f546be38991aea4833ecc83f51d9845e08cc8ec47c1a11e220481742b9816e0ae404690b90f8148fe06982caa47b1b542d1523b85ce0dca91cc8270cf548de2938742a46b11cc1ee523387ca40e4290887d100210e2918c70f0da648be16f8696a45b186c2fc844d0c7d48ae1138360a45316b41598640a44f067c0f651618d2a483c8b08378a44b2084426522384f209d40de8233005d48862389178a0071b341a79002a43f1a741c08718a43b40d4395508d8c22423290dd0350c7d48661da80fea42f1bb4370869681c303fc06fc0e101be1a5a3c4c7f30f11485611a81e9242718d4154518ba3161712908c2e305d20d62907c2ed04760de20eec59903b948363088590a4171e2c07552098b160f72903c6b50b291e563f987948fc718cc3a4477f87ae1f8c3bf5205819a117a901c0eb001e076a900c2d30436087438051ff88e247f609384f0950b19f434384908ef3138c3bc4a7594ea143c28a8a7694eb2a142888a74a3f701a422f51f987f61dc28fbc0d308bd409e16f91cc89831b6407e9027098147d636b863503d616928f9c6b10e4d0cee10180330082041483a433386761a2419951f18fae0d1a8f7c4df0d521b2434b51ed8912122c34b498592c2147c4c251eb8092011c0bf51e9a11619ea8e3c0c1238d038e0718696a3cf068c0e751e58fa60d2a8f1c6a70b2120663c38818a3c3002404747a983be1e9c3d451df8f4e077a3cbc0710f2d1e0e85c8782a3bb2e345a385091741476e1e183daa3b30b940174797813e1e5c3c1479b81b2047c076878f0f351e5e85c808e8ef301cc046811f0f2e1de28ebc6930d0a0ce2396c70b23aa209c3ef887d0e594756337867723a740bc8e8cfc306c1473e10a81ce8d6f1adc185830f042e07328e6c6cd0669472e86a8abd2393287c1bf8b16a38f01dc04c51c588ee12f2870d0e10b0519ce3398360a38703640754e01816202bc75b4d95817a02cc6ca4d0b806a00cc7004cc999ee33242cc8d0a8b6f1dbc3f485b6a383039c01741b5833606d28dfc25f03993f1e38982e71f8d46d617391b4a37b18a439951bb8f8e0be28c3c2d9230d46e61029074a36f0dd41bb86890bd21d128c9c5ff232546d61d2823706f5467e366919e964707ac19e4b1f9646110458f51b38da60ea43a251b18bd20dea8d7c2e70d2d467e355919ea35b1adc34b51ab83661a842c251a98ce61cca8d3c381108d46963148730a3470b7c7fd48518da618dc42851a185d207ba8cfc34f0df946762818b42a3370b7c1a78308a33308b413a5197845a0ab251fc5fd0c0a28fa8cac4d70df1464e1ea8588a32307241875185870e46128a4c6a72291463e3638746a31b01dc017518b8d9216aa8c4c1c9060d42360e48590863f423418f51878ae61b0c860518585c20dd28c1c6b70925460611e8376a2ff16b42d2517d8eee219a83bd077030941862329060a2f708440f951798d6e12428bbc491091e1acc1ee517588de12428b9c6b7061545c60338460a2df0b84185510f8716443a76fc5650abe3b7a8b6c1c922d718442ca5169825e41e28b3c61322cb0e5c3934fc9871e3f228b1c23b22c308f482e515f822a01b28a4c6c9229145760638460a13342642ef9014a2b70f1c1ed51598d9e18cc3a151578d4643028aac2a10be1454e2d686f8a2a316b41f185a2a29316ec827c5a30b52176431a904f229207b28a7c7bd0e31453631a85a2a297068c0e55149833e16428a3c2db07020d8a8a2c3c307d90d8e38c908706c5450e237848ca2830f74246513f9dba3b542188d9aa27b084c0f6513b87ae1f8c02b51398c1e1ab438f513790b221e285ac60f216944d610f85c4a21f08c41bc50f9870e0de287bc21b06b1439615682af046a07c2871c23706e53f3e0d98ef89edb17fc7e74e8f9d1e127c7b650dd8d663f2a85ac6ad1f9542962ef871ea12b18dc83dc6c70e852176220885ca0e3183c84d50518d4a1bea7f3c21d0b893f56292847709dd3f3e1ea858286d308a41b447ff8ffe3efe40584a49f5b0f0c1f94fa9821240323b1c7610ec53be63508ef89f4300c487b4f1d8e0a438a6f7c711214921de38390948ffb10343fe486b8aee3f3a432c7111f51218e360907a90c31c4c7d6485f873e3f5242ec6231f41215e36c8f1c90a71c4488748518e1e4142424c71321f1211e3858fbe908715cc872483d8096437241dc21b21690c460888310903f1c1c40f482f827637ba412c0cb1fcd160e2b885828b3715cc2cd41b5806606d21ebc03507ad0236018808c811f00c4047409180620242077c04101dd03b602080ec81e3010407840eb808203aa04ec03f0139028601f80a0813f00fc04f40a3807e028a0eec04303b9077e02181de83b7010c0ed43e7808a0f9a1f4c04507d11cbe383872e8b3b15cc2ce482190d620923bbc8770eed1fae43b882e8f6321243d8478790921e1a3f2c85f0fd51ebe42f87ae8f1f217c3c7419d8fca) (ReplayFast.packedGroup 6 0x18343305357a1d2206c2c282430c8148a631a82a9245216929aac23503ce06aa9a9cfa7092e3fd427a50458d2a0b9482284f6a6a314a49a7d34d026613c4279847f083200ba9a6c47d082e13ba9a5c1bd03554d26170910ea51b1a54277523b8e164a328d9d1b30bd248ea842c63523ea07ac2d69084908b21143ec5347845a18342f8534587da3e9a9a1c385044a0ad47e2911b267b1eec439514fa29e40ba18fc6c303b20c7c99e5341a43e421c8d3533d8b5e3bfa915c2db06fe48aa40ac10d102947be2bc91ee9f6f1c1c7db533b8bee4cea962c3f52589039608280e48f6707fc3d952a380be4a8a896c71322591ff62fc87fc8f831afc3e052df816a4b7a869c0d921a5027e03a809ea5a302d496852338206061a8eac6272465173e2e791d4a57b0b7499e50558c66415292bc61b24ad26f602489bca56302cc95e4edf818a4ac23cbc0ad0f2d07760ff81dc8aeb156476f419d8aea0672998c0cb266147ce1ca91f2a5b3030496c52c3842e4b0a0dac1f9036921ae2ed886aa04f0d3c81348638c46218a8dfc215237d38060598e009b2b02fc6ca4a3f8bee28fa421c6bb108520f6107883c904b086c412475b8eb60aba913c20d244d4cfe01f8d8499b3030466c47e38d9e1f8a8b6c6b522d9403e0cf900e9ffb00e47fe47c1873e1f0480d533d844e0e7c1b050558d9e44f27dbc5731f6e415291dc3a924754c561729314a677453c92b519985824662392c3970e494c463639310a673063c0c6806ca66f171c2e691d2a66b1b5c2d550a78436429a999c3dd004e0262998c21504be0b52997c6b30b2544c602081070ee1020606280a9010244c2996c6c90b45028600680a0a657134c25d53298c1a197a993c0350fca1dc4003c00707ad4c9631d845ca64700841ed53218bb217a4138531f80760334036802107b94c7636584c2a637031c0545319819a0262848c21d2121021e04380850be14c5e0688460a62b0b8c0175313805a07324dec10f13794c463a8906ea61f18dc1db87449fdf443c7f7812b82564c36094903ca6171a0434386fc855f182c84d42a7855e17a4153466d8cde19b42eb5309874e4612983c5bb23e949be307926ea60b1784393530391021cc2871c2e721c54c062bd857707bd496e34a84e924b53e262fb921e9b7336e47c884311f114bfe31685a2a5fb13d40aa84eea5f714d43a344cba0ea204c265520b8c121642072c34724161f3a071c0e501c54be621492f780e202b404752f584b217c295ec07525794b2608192c8853f0a7c2f852f38f4a061a978c40120ed4bbe31d84588f2b1ba436e80de84f315340c3426f84de178413c40ef81de1e541f44c11822e3042944c2e51ff520662c684948b4316840f841cf839649ac0e74523a512061204fc0b3086614fc271809f1032148a976c0b9084e023a975c429011d434e08190d301d94ba610f806ca5cf11c427a47d7820a082c07583490f271f5c3c952e586524b8e1088358a5c302b421392df88661e5a96ec5bf0c12197296dc18510820d22775c7511dd54b661d58cd8a5af08647f452d1a1721eac96852d58da61d1a969c47109e14b4621583d7001a023a8fcc04523f1007600a801d00d94b3e0d182f0a59b004c00d806ca59710ac04752c9808241da963c3c507b94b1602283bd22754b0e18081ce80fb01ec03e85f0902b133440a834aa58316341ee5263841a498a95fc7a303094af6218809ea57701a404c802707b54ae623784c2982300dc064806c97ff157c23043c7878e0f7a5e0cc1117822ffc5d8c5070a122ec2608cc1117810a76149829d0be147c6066807d013133c60fe8cf08edf47c43b747b380860fec2cc876f03bf1ecc0ef52b78066041c020840723714ad610f82170b214ace23784d10d52124a040c081052602a2958c29703de009405452af80ea0272956c82110614aae5c285af170d4aa603f903ca54f0d3c68452a58092012c8eb52a3808e016c15882d2a5432c3c94fc39f15b94a7602480dd2527048c81e4c5ba526316a94dc63d19353fde7fb81f0a2cb184c33f9164a52323e41ea892099e30c541a24ced99da33c41fe8d04a1f74a4487d8cb8a533042c6345297807200dc13b51cf8aee15f48e7529582be0ac2949cc5d05ea3152948c20503fe3292676c405080233b2947c03518c12fbe5f78c6a99b301dc0544ccba51e33640fd8ccaa51f08240ff8cbc97df15e46368c6518b2315c31e8c63085e16645f7528d904e1f7c1b3528b820e127486cc0ed21b213223bdc0b500e602343bd8186a513482c3cf4d098aee15f46844c978b02325a943c10301d94a16022804119014a0e3428691250315e42bd83ef097d49f6940927d19394a062a6854b19fd49fe2bb857d0432073a435c06100d20334069886a8fd31fa43b7527d8a92326a93dc5770af2017c2e24ce1995216046705279823201b410d821704e5342610b81ce99f31a842c082f6990f33e4684849f190d49de160865ca4eb15dc2bc927380d61712938c65723ed49be3568726a11b1ad484647738ee61322936d00924c649ae3088fcaa4d3044c25a80fea4cf084c3804c158fa63052932c21103e1498e0cf81caa27b16ac89e85a2a4c3165410c8fca94db11342238a6ca4bf1b7c3758696a4bb01240238180a087410c92dc13924b60dea821c6952085496e2f7823b047a))) (q (q (ReplayFast.packedGroup 6 0x19f2961c1a32585522e1c7812f06f21a0ca458860839318441c8916d039209dc8c883d9012a4c52414c601235606cc414549f872e50de3098fb08cfb149ca4f871f286e19f42f39236a93f149c2ec85df246e1a1c277549d8a5e4252852c1270a524292392c6130e494fa636793e8a937086418345c98b92487aa4cc5df024e13caa4bc60b23e552565c184ff168d524e14a93f6a9230e54358548f8a0e2d129c6c60f27195236033845aa917177c393548980ce1172a43c61d088e18faa42c6190c7d520e03a879aa903111c5a6547f94ae0ad4506510b85ba442aa3ec12702f151ee1148360a0d717e483554798bbe3ec2a3bc2c1265151d609384f4a8e70f0c1ee54718d6649aa94ac161252949de306863124ed51be22685f90c8551b62fc8a2ca8d7189c9c352438882490aa34c4fd0a12289286cc10721b10c8602180410641411e359904709214efe30193bea8cf0f7424a46b18d621c8aa32c70b044e17ec4134ba7888e11345d35463823605e2a30c3d109295176a2e8abca8bf11bc2679178a8bb0e4450f545b88de133c25d84bd0cfa1b54805849297af110c5eb54598c4e186c5aa5457969e144c5a65455a2721c7c3058b90a8a714845b5544f844e513aa28c6270a3e1cca852c4f109e61a0485254498c4e148439954458c525122a21c2dd073e4cdc38c94432889513e30d87c0a89b177c2f3865ca8971b5431a85a4a893189c53e45a7a28a169a8f4c57323d23bfaa23c123014e05f29b8c23105951ad635a9370a88b4cdc8a7544390ce17447eb901aa47b18d491e544188161dd2a1bd4370e3d50fea15887ca87b179c155533b8c364ceaa1dd36f0b552f9e30d862717cd50e6024804702ed46ee8dd886ca86f1a042775435844e1f028a8c40d0c7e454421c5229846a48a2a19c11101fd50c6114862aa85f42e4048542d846e0e3c9b2542b8e16089c9c3c40d270d50a62998b789fa73f4c88954278c36444aa12cffd0671474e1d086290452474aa11c7070ae6188491c54219fae208aa0fc6b1072a1c82315c62b081a20fa9dec411277903c685e80f09f7f3efc43d541d8c123f2aa0dc60d04e504b6096841909ed50663068274a74715cc9d1541785b650561148366a7ff1ad49ff830ca2fb0b6c8be921ea82717d44134edf841e3b7aa08c6d908ee03f429984bca81b068c34b53a185d24e82927d40d249d503e0939406a81b049c2f39402a81704e4a0354098da21a5aa03c53320094dc69c693709f6b0c0c34b46779f8219dc7da54058792130aa01c4770a6213da187c039061d5006313840d0e59493e368924e9f6f18847db53ff838e07040f74fd187623f42833c38f20cd4ff6314902e8ba7186c2fb914e8b9f174c2e753fb82fe05ec03f80a8a613049498453478c624d1a9fcc4bd097611e41f753f7841e0b2a9fac5351f454fce29b8746a7e304bc7d550f58da60ed487a537d8a6a0ebc09c937c9f470ed47d153ef8a9a3d129f6c1770e7e05e29f5c38f21c54fa631985a2a71b00ec01c8594a6e34dc49c653e7875e4f6a9f2c3af21414f8e31b83b70e914f8604b814ca79f016c01753b18a5213c4343869503224f3c1d8925d27620cd29e0c12f27814f7e2b986230822209a23dc0fb08f6039a986c68505ce0e9c9af81351fc24c329eec6d922594f6e0929184a7b3142c2808bc2a7af41149e9c5eb0d2d410e1d39042a7370ec4842504585c641129aac6c1208147ae093852909e21a540c893cf23d605f49cd9351028a051c66c826726aa4f4a9ead3150d2d19de2e9867706c1471626986cb23894f4e2949351024e0644014817d02f602949e6845d0acd48a60f49228a7a31b34355834f0dfd4f3e01b8144a79b137426980fea7971a9c93050f985c243e29e4c4050ee14f1e09c935ea78b08dc9e1c3ab06ed4f06170935ca77f103441353bd8c56209a9ddc04b009a16aa9dcc1db0f621e429a4c12f26914ede1c59168a76b067c0f7537f870e45a292cc12f26fd42fe85f8186a3630b9c1d491b124b14436015802d2219489634f85f9244a3db29d9c419082e4c5401781bd0611466e355919aa763079c9a853af87622c8a9d6c0a501a903d60be817b014a03d29d5d3210cbd4ea6093852909e14e9e2b98623104d4e9623b8696a747188c41f53a185d600ba9cfc6d70b514e7630e84430c7d4e6e0c88529024e4e5a9ccc211054d4e5e0be9395a38e05128bfc7df0f7e206c143864103aa45fa9a5c2e326954e4e31986cf0b494e4604a8148a69708bc9a5538f846a07a40d5426f807200dc13743b38c6e0ecc7d1441d883a190a9c6c3db240d2f362fc85f51799464635a9190a7171b548795389819602629c3c607104d4e1610d82caa7070f1420d506b8c3a41aa9c0c3ad046e0dda9bfc4f109e61a542f78378a6fb0dec2f485ef0e921a1c27b537b8d9612f2912d2250c814de63bb8822a60b4c141bc53778c3e19029bac5bb26e71b242d25371838200ba871c3a521c5476e35385bb2292476c2c9536f809a0fac017536d8bce13da9b5cffd05520ac410a9362a6d307ac9094b238dae2c8a9b3c0d305a9309609c852910d321a42f784f29837309460d851b17e54d960928376a6c7031416a5361824a4d7a821c1390a52410a930c59524c2072a8dac12523694d7e17383a706f54d7611b83ab06f54d6e41f884aa6b3) (ReplayFast.packedGroup 6 0x15e4a9a8cfb1f5a539aa9acb770af22e6c1f28b58aa672afc6848cb70aee2e5451081b319721bcc65d4d0f947e2e7c2bb8bd90ebe45941a792a70de62e5465b8a211a1e2afaa8ec5db0cfe05043934d0f836632e25ecca3f173e32dc5ec8d1099b706cc5104bd98aee15e489a4a3f8d0a1a4c5ec8a3f2a3a0cd419c953302b2343c5c64c419976336c1228c409a1f176c33f871f1742328c2a084fd1a1e2e0c0b3907caa67176ca5d95318d0a535c601552f84264132a96c0690b8928fe5ec8577147e15e43ac85ad173e2e545cd8b8d0bea1864a9687ed109e18fc2268b46aa5b45945108577172a176c33f872723564c061ca8abe947f15dc5ec86f10b5a1a4c2be867f260253c45d08a3f172a288434c94e707a2160c3f6886d1f8a20d455f837d0611539e348867f2a594c065d08b9f17b24c042bb86f10d2219fc2fb8b9529ce54b62468bfcaa53142c5a354e78d3216b42f685770bb615e41e885830b8a1fb410c886d29ce09c2a4ac5790af60fba980c5790aee3f9c5ec4133826641f265bc5770af232dc5ca4cef94d60ad45104bd98d2619fc6868cef292a32e45ec8a21036648961868abe9a1b15dc5ca4cef973e15e465bc5af1735306e31e8cda98072e845fecb470a162da25ecd495173e1a142f586910aee19fc8b286fb0dfe54b43af855509ae13bc980952905662f646868cb719de16045ca4bd98aee15e460d861917b22e545a385af24492f665fe8bd90a36300aa94c5db0d261a44a4a92a50bda15f42bd827104e600dc04a813f005e03dc07354958d0a1a4c2bb949520120ce407b857d0aee52540e88039254a40f404a8039254a15dca4a86850d26402419c83352a5205bc894552d8d0a19fca95c6fb0dfe134c3af55298d261a14a0154958d2619fca4a830aaa4f1a1433f84d70dfd5256342867f292a1beaa92c5770afa0974a91c215039952561ca9494a537328494d8c90a92b1a1433f86ff0bd61a443af855509ae13bca4a8b68aa43178c2f586930bb63fbaa8fc2db0d42089c0d9911b0fb60bda954c0dd255154762bb8579042617129eec5e10bd2197288cc23d026a4d7a834c40f08222cd282dc4d30a5a159ca8e80c702fd1bbe52f82b5142911ee82d83a720d203f4173911904221b647f0812529de0deca8f93dd047a1a0437784bf08f64dbaa8fd35d29de07ba7e3c46f1f8d416e092905a9f2b15342a58f94aa3b14b49fd505b80760e9c173905b01fa4d741ba951d071e4acc5e0551d80c2004c29680a90301546e26886f8aa3321744198862aa2f170c03655159b6e10dc7c355139f323e3c2188dbeaa231b4423b937caa1f10348ea46cf8c661b3c9dd550d8b7a4cb296bc03925ad4df6024804d09853f1e3548fc6a6db04e49be86890d2a4db2a85c6cd10a53a8e24d849f1d45240e481890500d9542621484330f2d541e30987269f2314ec28a844108b23e423f9c87b0f8e0b6c1bf86a1014306cc17d405780ae1dc43f9878501420f9a143c625050d54161c182270742540e314866aa85b0eaca165403866a059419c501f8d82407a9eac6ab0e2217ac20c93d4a7a71c449e984f6a7af1aac38884770a621b449eb9402aa0321f481c54ff8d761cca35ac47d08fe11c42ef86b4a8a348aca09cfc32891455e2339156a3a315c4a0950498ae217f482488348ed71dac1b348758cda5142335c87529fe19ac8e854ffa05e199c43a54fd87064af2a7dc39f24ad53e61ca8308a9ef17dc38c51018cd60d9a7facff50b550a1e1ce910b03b2440414354f58bee4d02a79c6ab244e07b41088308a9e308640e654ef85da08ec1bd501f8c46407aa76c6bb0cc94e9635e86648fc3084c199467980f200ba334c71127490da633c867107421f841b445d18cf219a42e885c70ed60d8287cc6ab00720c325f2c12521f11ea65f08be48d6b106435a41b583361ea40da536da6da1d22843d087106946663069198a8631c2ca1854eb8cb61974069845aa7ef031414b93f6a9d30e841d18acca9cf0df441a4bd7849e02dc1254bb597ae2ed2420c109031621041a247bd8f7a1cc2a21c383288553961d087308ce71cc439785d10ce5538e29a93e28eab08a49de462f8eaa18ba837c7550a5e41baa70c51f20c546a63838627081a209c3ef887d23520d827edc70705ba3f6c80d54df8c361cc2a6ec5af10c5536e2d78f7aa90b16bca4252378d7e510a317c62f246d5366313851f0e551d1e1d7852f0e8d535e26b94d58d521bf2849c6a70c5e1b1c84947e98fd216d2a69c6cb0dfd486e30d921b20e54b763ab82aea12718242df92dd223a196c84986faa9a3033c16a54cf8a6a4c42a66c60b0eae52eaa65cfd908b5532628b94c78d7a41ca96ac3b525a9531623893a8a98716b48d554c18d661642a5fc4cf08de215a901c46f09a212f20d2c20f034a0a3c0f647af8d8e1d223c7c78f0f5e480aa5ec071013952ee352871ea973066c3d954b78d9a0d62a5ac0cb05a952ce0ec8b9aa7e34fc4a4553c3846e04949e154b1824a051aa57c125221d52b640d87dea3b30e5483241c9872245b40e4919107b24762a55c40f104d52a61ca860b1f61529e81692630b49529651081b3157d528e1ca926ea9430e0455f54498d7a51228c9c69f23254fce36893f2a38b14948e2530d8bda4c327b6c69f1ed92f362fb8bcca35718048d5467d8e9e)) (q (ReplayFast.packedGroup 6 0xbe4573813514d6036c49c8340861715e45cd8cb706f1036e2bc8b9b0d8615dc5ca8c0d17421a642fe870501b60acc185837d0ade2c6416e883510de21b4433881b21823f5c2e88361044e28841608b9f196e19021b1c3a50d0a15dc2bc867f1fce1bea1a1c5790afa083c0f843418682012c2f185ed075642ac1a0422b8ebe0e9411543418d26495206dc693074a036c1a18c3706822afa1a1d0f911890d061d282f90d2619fc18685ed0bc6448c34886930af215f42bd8fe305560aa4053816f02d2470206dcc3701b617b42f191230d2624e492a8b188457549c60140db981a2edc06d81af8b5a0e94342867f196e1bec3ae8b9e81b70d6c1798c0d06160e6438582d9186e0df42b785770af230e43ae8c4906820d0c5d0893717362e5449d8b9f0d3a1b0c2fe88350c320d8c437886d10ce43a4845881b21823f5c2c285830b3618fc32080db06c206bc1df83f5017e08ac3b14c498bda178c89183a505f2176c66f8ce524fe10d413982ab006e05bca9b4c39981a0e94a984c37826a29aa606c30b072a120e2bc8b9b0d862afc2ed867f0e3e15f48b2857703a21a442b782d9172a288446386a10eae30dc5cf8cb7197246ac3788823196a12443bb848316d110d62bc857d042607c2185c135086a0c2c67348c7957e336c5ca430b874a1a4c33f830b118d2086410809c918f2afc1d282f90af2231c65f8fe318b50ae603882b8918f0e9466e8343063231fc0b2815902de322c6498c49015e20c695788218f021e7c0c24435874a15dc21a88212026316c4634821886a167c8b28939157e28841bf8ca91631167e7f78ba0886b0e9487e43798c321902146cc7b19121664640413585f215e42be827b03ea04d41dc8caf198104d617c827b0bda1a4c146813506f254942bc857d03ea15dc5ca8c8d194a0e1c88794a4851b24f449c812a826b09ec17c8579195e04d41be8693104252bc2bc8b9b0d86189417c8577172a09ec2be81f5197a30e45108bc3044a1d5c5d08835209221bc3df908b051a167c21a8b58904315e45cd8577172a15f41d286850d2619fc37d85ad1dfe20c44108c0d144253c48d59224981b1a4ca5741358bda1a4c2be857b06f204d4098893d127200ba5e1ccef173d27b64f68cf48927124c64c49ed9a0a16646634493991e166465043a59ff20e9424983051a11124e2bb8b9523ae0be432e8cc30af252542498599173519762bc857d24c9124e675858119610e961d286850cfe197424986f8933741f45e04493a3ae15dc2498b9518c2160462a4493a1a219743ab80390d2219fc24989ed133643443ab95291741266e606899b178527b6868875d0cba0e94892465d8232475c86883a505f2178c2ed85790afa15ec33f86f50cb61974390821b01a607c400e92cd00b200bc7f489ed199a166467e525582564d728ebc3a518d943461d28c6d196e2e7a679c21b26cd32ee6888cf30b0232ea829cc97194132be6468a6a995317b43499532994f17b4349925507713236a598ae6947f2c641ce8ae6937b1a4433f8490874b1bcc63842fd8f76093a17cc2f9147e1a142f185db0eae24f449c82fd0cba434482842fd85f245945108939127a15dc2be8a3f0cfe1d5c82981cd0bc6176c17e8661074a304c0668c40874b178c2ed8a3f05f21d5c17e86611ff245945108937127624e449e8577172a15f433f9053039a0c4c34286fd074a4a9408989bd157e545c0d980ab195e32a46468b4707a6329c7d443a5947e176c17c867f0eae1a142d69165144215dc5ca87210d260cdc8eb839b2a5e0e9458c9301220746aca10922a85fb28fc2d68577172a0be48b28a210c0224e449e867f0eae176c390837d0d0a0bf455f91032a2e304ca90541f8aee15f4a9152a585f20bf62ed941e85f30bf41be8ba10aee2e542fe8939127a54ec95282f9147e178c2ed834f06a6545c3798abf2a7a440e15982c9058a288453581b32356089488142fd92722e8449e8577172a54ec9528a3f254e0d3c1a99517157e54fc16482fcaa7f4a94a9d86f3127224f451f83532a2e2e842f185db2a7b198422b8bc2aa770be463654a19742528458c4c3d987a32441228c8ca79f15f42bd8061279d54e610981eeaa6f1a442f686930bb615f42bd8273012a04fc8e052a5974224e49528b470266140c5c15535a3561fb44368fc49fdf2afc49c85e30bd61a4c2ed94a1070a2c647f78a20994f080c1038ca6aa43445441e551f8d0a19fc37f86550df943f6349867f061534360f2822085fb0bf451042f98d0a16b417c867f147e1bec3ae8bb7971a2e8433f86911ff212545db4cc3994a16046614bb78a0e14245db486b82560dea17ec38521f90be668685ad0bb628fc2f182f90cbe2e842f692a7069e2afc17e88351f8a0df41388a2085fb24f449c834f157e0cfc17e8a2110d6304a17ec86d0f8e1a641c281b305f92f0e0998bc285f324f449c8577172a2e841a7951f0bfa0d3c19f8abf2a422c64a50921f10da1f1c34c82db05f1547e159833f1a1a2afc51083852a3e4c3458c553382560de2868c5e30bb6196c0698c12907b1a1434985790afa0cdc41e91d6992f325c6464bc3978613f48684bc3983e14245e141338afa15ec0994d0f817621025f9c6190c3a2fca5ecc5db0cfe1c7a51fca3f069e2e7c6878a3f0d2254cc8b28ba117b21bcc37a8857196e) (ReplayFast.packedGroup 6 0x16143618037007614844ba897107aa1eb44bc845d0b8a16bc7bd84291abd1eb6290897107aa145c4b69105111e00e401d90ff0eba22cc0d98f028d8700dc4d98659139625f428a89df03221ab609381448cb3146c4be458580324d12249c75929750fa61ea8fbc86871ab49c64297872e08b43099296823b14341d9811d12fe013428683b3023a012c0238049076205fc26089b50a2a06444f0428d8096012434a86870679077e02580470bde179c158411d808e0124286811d076205fc92e81df12ce1474093896a83bf1464290819113450476026804b0092143436c84c30d2a0ec419e40c7818e1172077c13105de4d7206bc6c323d1015602a8f7908623dca02ac43708663dc2029c3190fad013e027801100a60154348804f118e0f4433f951d092a1a442f584f503222f0202ac01118a1014e09d8c5080a300dc2be857b0b09013e46383d10d2219fc61d80b7023a4a0c1bc805119a231f466b849f091a013c46340518f5a0474941837901ae30ec05680110156231c1e885770af2195c3f7805106260d0c32c8c77188e32746508c8f0926326418e849f192a305c64b81692a4a050a028cc3b015a014414b8c4280a31fbc3d68657023a4a0c1bc80d70022014402a80530156231c1468659193a323c2498c99077a127c1f480ef0fe2003c0ef46598cae449410d86850bc617b432c8cf305a6459494a93e30ebd0a363d68657023a4a0c1bc8c3b015a004434286930af231dc622828d02ba0cf40af867915f11fbe3d68657023a2f6a3d6c11d187602dc05680b90022326c6258cd5052e331c67f8c830d0a1a44349815d19d20cf40af831d1a0612f424e8ad8823b047461d80b9016e33540568c4b0022326c06b80ab052e331c02381171906231c2bb85790af60fbc3d690a700da338c41e8215043a0c646598d0513da160458047ad99ea320c34285e30d2217b4349867f002602a494a93e302a2340c26180db27a6128c0eecbb712c9047606b80ab08b5035e61d80b7015a02e400888c70af2035c0ee811d0ac20de42a98c77188e324464c8c9f0cae0a5c251842b09262ee208ec0b9002204720eec11d0d0a1a442a994950985047664d85631a0d035e3428691250230ec05b80ad0022231c1e886910cfe0de408e87ad03ba035c63b47ad918e15e464e8c4d19ae156c32b82970cf233242158bb883bb14ec05b80ad0022014402a88c70aee15e40ee8c471922326432b8297077a127c24983e91772305c3f783d5101e13220eec8c707a21a4433f80d78ab619e406b411d86f230ec05c8c8319ea33fc24f8cff118e0f44348867f01af1234027c42b090a2eba008c0b5187602f463280af18860044023803700ee048481e4011808e00dc03b903d18fe0a5c32b857d0aee46fc02780ab0d0a1a4c2bc8c87015209ec14c8849023a5254008817101ee2f749f18ca5196232b406d859916260e7c570401181ae231c2f586910af231d463c8c7b19020a340cd83bd03ba2c4c27a80110f592f76463811d0b0201dc05580a918fe011c01b903d052e1a1434886930aee15e433f817101f24f4c9f1837901b631ac62b8c6317ba1664610411d98fe195c6364011918e00d42bb857903361604008811d1841321e03b8047006e40f4348869301d2039a642d3b901d531fe05d8c5898c302ec0c54c5b87ee41d262ac5770afa332c8df90fa986f30dc32e9284900b15dc2bc951f0b8911562018455100a1322624c10b0206321261cc49f0ee530de02280431989306e0199246981b42fc9574c038b5e2e6232ac65508bd2f6e342867f0dfd2ede28c90cc95cf048494944e389c6128c3cd46578aee15e432b8fe68cbb0ca432e48c79ff23182462c5fd0d32415a435cd111836341a3d8c49f21b11d8e5ed90cc8cf3321c33c849b093a320233cccf7094632121b9c04901ba0dca2e8c7830119167e34286910092013425f4585808e4632291c10301b2148a2b7c35d161d120e1408a54877f041418c81db06921ec43ea43a58a8248ca1bcc5790af60fca1b9c57d0af600dc33c4297841e0a5c826436380e602dc04643418aa613ba17cc27307310afe13091c6845702b4a5e41db83fa0c640ed41af85620d0c1564135923e46ac44340db857e08ac06d839b05f2178c2f68a6b035e04d4185c04700960ac20d7c5e30bda15e47f191cf055104d61a0822b0b3e04d406d82f90bda15dc2ed85790afa0dcc18a81af195632fc7fb88c6835f08ac1b18b19057e036c1cd8a6b06820be42f185ed07320c2c154843518da06bc8ee430b86822e842bb8b950bfa08ac1858abe86e70d045d08577172a17f4115859f157e0be41b18b19057e036c1cd8a6b074a33741cc837306170acc1608b9f1f1240dc18543738bc617b42bb857b055210d467283dd19c10d8e06d839b0bda1a4c81542bf826a036c1cd85ed0d260e7458c893d127221aa115c13501b60e6c1d285ed0d2643e4115839d163224f4435422b94d60d0406d839b05f2178c2f6857906e63f8c15482b1283e0b0415e82bf008e0d8c11586f124ea42b4a738ba086e70e94349867f06190d061d286850d2615dc2be867f22ca0dcc1a086fb29e20c321b9c37906e60e3c58c437381b60e6c2f6869306e62c621bcc34101b604d41ce916507360e942f185ed0d2615dc33f8a6b0eae4daca7c4341890604d617c8ae681b7)))) (q (q (q (ReplayFast.packedGroup 6 0x107c21582fd0bad108e1c28603104620b441f87bb0846093a448c62d2a19223e1149502911b0e0c33548498a2e1caa407c3a1234d1fbe08e88a88d870b6444745d1886e1e5a14bc6bf0ba107763f9907e823b04743f781dc823b0a5c08e90ff03ba203c44388c910921b0c49888990d7e510a361c88703ba018401b803b00ca0d0c48f888d11ea1b0c1ea8249048635846a7875705a9223608e90ff11921ed4470880f110e233ca1a48498d3e1a6c48f83431261196630d8640823b07744568659023a247c1a187ef9262142c47a411d910e06cc08e89310d8707740308039007623d41ea8f030eb21d5c48b84610fde24aa08ec887036615fc0ee880f00c601840328385106a21bc436886721d21f1c7d981350b5a1b0c464811d23ea257a361c6a305b20bea32cc8f50cb20a5c49846598a1607722e8c2271fb507760ee85d10cb224c4354803b112243bc01d92b30d861aa442485f7111a43fc44a837d21c6435411692970c22247a44ac7cd0e321a7445e84fd1171224636186a900764acc87f806500c6018408e85fd111a20d43e6837d091e1254871869508e222442bf880f0e5200e401d806521aa44142e2875f0a722582448d1f503d61bdc1d891cc911b01940318061023a203c437886710363ecc83f888d1122186ca6394df112a0e6c116908491234084495488d901e227c4d49105298e27a2361c03b256601940318061023a203c361888d20fe26a481c8974911b43fc43c876511b91b0e30290ff00ca018c030811d101e408498391f50b5a1b0c43e88790eca3f1446188c10c361a649ab88348d871b0ca9a88c3298e22da361c9e3298e269232cc5d103ba43fc032806300c2047440788b5132a19644488fc510de219c8748fb320fe263498391f52986262a32cc1dd0ba2265432c90ff116a1a74032806300c20474407822d220a264430d85f70e32199443788670d76206c7d9898d12ca1cc232cd0ff116a0df41c090e311cd17460ee86590ba215c487f806500c6018408e880f00764acc47487cd0d8625344a288b112921a84446907f2992254c8108956911b11a440786bd21fe22c4383887b21820b6c9f588e48d871f34474803b25661b0c4d084fb13391b0e3e688e90ae243fc40786c3117a26dc350888d0c3618844eb902113a5223623490ff117a203c35e806500c6018408e87070e5621ec86082db27d623b2361c80f0d7a17fc474806500c6018408e84fb0d861cac43e881b25ba270c226863f0b5a16bc8fa89be8d87203c30d8621138640844df46598686018c0308065131623a44dd89510f9a13ec4e741dd83ba174432c86c3111919663548659119a140c4b4488d8ba2077435480390076227444689e722d62292446c88d123d2276407803b256624c4484880f10f23f043b294fd1f8a22b444cd10911c12236354803b00721654308888d0a06236c44c4849807200ec44e858f0b2a184445141dd80c6018403281dd0f9a240a187c6c90b7a1be20eec1dd00761744354830f11ae125423888d309f62332187c917101e1afc3548707109221e418788d111d2243c27d88f491a31aa401d90f109f6256a187c57100761a6441a84fd06fa1254231869508e2216418782d911712126407803b2566212440786bf0e56233e31388fc83bb17443e6880f119e1afc354803b2566219c7d988d112e224ac30d872b21de0772468c80f1092203c35f872b20fe189c4ba41dd91a207724b8c63100764acc00c83ed2a19234628b851d136d233e01d92b310ce3ecc40788d12072233a4b6c6a909ae1d7437c496991b6234a46ecfc51159227646e889c92cb0e6c842490991fa40e448449619e1a3e724afd07f124924fe67c8fbc91d311c401d86af0929223e2b890c2901f203c447893891bb44144f1488f8d8e223c98793e30a5e1d2c487891709fa24c246dc03b21dd22ce34a8494911f00ec35490ee901f203c49c483d8d8e538a407c6c7261e4f8c29794e30e96174440789b70a02276a407c50709f2271a3f7c44d1e011ed61c48fcc8f5b0f9480c46c38686247a32cc8db068623722e8c06300ca0184481458580e202b42e894bc844715c441f87b522350476111811d00da1434407858501fa19643d6945b13091966286811d00da00641d8858501fa1b0c80b87ef07dd16164078223023a01b428683b30b0a20f432c48499092259428b896c9093146429089a0907b143441e91ff12c120f6286852123fe2602407c223023a01b428683b3133225f440785851366272c28a84712752277a407c11d00da14341d9897d04462664a5f89df0a22503c4e542238762047403680190a1a0ecc11180fd0d86203c3f783ef202e1eb44be89df0a22272a3d6c7ad136e14644b4480f8a1a134c36147f187de130a3f7d1f503d61bdc19947ad8a26147c4b646c38db203f425e93f90d2a4eba111c11d00da088c4a2850d0766257c290893e8447047403682230d860d0c28589ae8d870d0c28683b30d86142c4fa46c38a4223f232cc99d0a4225a22c2c5850a3a19622c2c5851365088e111850d0766047403686c30f5a26742c2c51f12c9088e28683b3023a01b42c286c30e0e1eb44b289a5135210341ea85ff0fde441444a82232746208c7de90ff116d088e1118227278e23a23f7c9a9134a259401d845d0b8a26ac22194da8f5b14341d9811d00da) (ReplayFast.packedGroup 6 0x91477d49538d22518446349518e1e50224a6d01f207e51224a4c1f322f6499a4a2c5710d420b6442c47bd8f7a53da0f7c6370c6607ba075c10501d51156083849f08621152472c04511c924e638491569173181445c43a5816a0e921dfc1fd077d24c638290488f5314ec3d447558e121d52450c04511410c7e221831e86d3179c7fa41f98c520da20dac1f903690f1e91a83c6826b084c09a40158d8e0052495c0af255d24961d7936c923f1aac8b749178d5648c2184c6ab0611232623788c88a6314c4a88490f8d76508a484c6ab1e39240e38293be91fb1c1ca3548298d4220a247ac709277923c609393b091db00d496248e980964a8a473c013043a42da00cc427264e1df40478005001a0062472c0bd18b523863b28fc105b6487c2e6836091bb004c354930d2232049492294ef20b9236e009925a91af1a9481948d38d4a1c9a468c38f24dd233e46784fd2165233e4c385071391233623784d10c552326026804909a21b2c25f48c3893e36e2460c04d009211dc98e48bd9d3210c474f48b9844e0e0c8808718916f0c54528430d8d560c32001c1091f520d2400191df0f9d22b6313851908d210442528549087122a600992e89147128c86948a187f609ba44fc0af1819221e2b091fa90670d448e647ef93de184c45047cd88de1b2c87547b78db203f425f459b8b3620cc21c47b580261a1c37c930b043e457a3a3c33323420cda315c6a9092116861fe84051ee9149e0188d20871b4c1c8a443318c3a206c400844322a10c7e206861d08710b3e36586a92a350a0e2fd8225056a092a137c033237104d619885a0823b11342218b2080cb004c03690a7043a1bea030c01301a6424485386fa80b318d4983937524c6476a02ac6090b7e478a01dc0130092437a01cc4b524d200ac1f94019806a109c1fe913a802f17642f48276802700ec009826f023a005c03290ff03da015402c89391152232416e839d00720cfc18f892527261bcc00c403980aa0474454801321fe232409a803b00720c1c1be90872215016609a826f127224ac707931080ab0154470403b80aa2384009803b00b245b448f4059802600e401d8059240e247a02cc887026a0e0c00990ff00aa1aac01c803b123e164c30485bb0f6a24aa00cc11d002e006482a87cd22b101568848012802b1d4c3a3401391ea23f43f78013002900de21b8f408027016400984431255004e030805908ba004c45c8245113d004e0308059023a019400982cf08ba388200ac01300b222dc4514013871a016400a88b713e20a0c22089d70c560e6c3db80130a4e140c4e1401380c2016422e838d002604740548037003200ec3f183ef00aa109c68d842f1a2d1ede1cd838d023a005c00c8065086610c4142852f0fc607bc1f78f1e8c5722dc45e428380b2018422e8013023a02a43db88b700b200544f88603115a1c14030845d117a0e6c1408283118218ac4338509243e140c4eb88f1184a270a460c059023a018403282d319a522f602c801513e2180c1c688ad26824f9447848b980b2018422e8037007200ec780842b1a9122de221806100b2117401d889f0856393244fc0371a5d1ede01b803b1b5a10ac68c46258bee108e1ce934080b301644564135802a24c202cc01512621edc47a86a904de227c3f7893900ca047400b81ed0fb21c1401d858f002a1d443638059222218342d6891f124a221c09a8571036618941128422914b48ac0d98fd71df1227e1c688958ea243d200ac895002a047403080650d4a22643908613059e22a4443892b056a225400a80370072092679c8d5304923bd244ac74b071900561ca80148f6b04744548887056a1ed2447c6d3076a4fd429a83350bce4a323e6c53707d91ed608e88a9124a2384464828784520a1a00ac38f071a1b1c3a586a5002a0ed41a145d78c3e45fa1a1c74500c7176438f4015871a1d2c36386a500ca018c1ac86fd2222005c00a82f10686175ca6685c48baf0e34363874b0d4a1c3408e8017003215e43199159227a40041f64393911e38da1c6c26f1271015602a8dad1b5e10bc6d542238c02088a137c11d00c200e403287ef0bae2294169892b0f9a09bc1d183a11192238487f838d110e0ad41c9426f8fde175c45287cd12560474030806505a618a43948037007209bc44382b507261ed487f88e111920ee4a1a8d4d1ddd0e4e48b8343123e24ac08e806100ca0b4c01c88ad036623d4230844d1de109be3f785d7114a1f3448b892b023a018403282d300720e4c137838d115a0df44708847211e2204a6f851911f91f361a1891f12560474030806505a6018c01d87cd0eb2240c47a83d51e7e0ad444a8886913b1a943ac8722908b10a479d45d78bae24c4422837d113121163ab889f0fde18a442288ad113a0e24470943521fe2322422c343123e227c01c81b31df621141c788e0908b182c3f7889f044a18a41d0922b116e1f7c35d87bf108a249245bc2db23a522d62a58e2291630e3c44c489f913e175c49888998c161a9444c489f8bae227c49848a58bae24c244fc397110d227630586ab11331d5c3904393823a0184032839305a609ba44ac39704dd223e17a8e428ecf0e0442445d791ea175c3b348498742223a2ebc5d700761f34354849508e2140c28489b68baf1f3401d894d0d52125423884fd1291107e35e884885fb)) (q (ReplayFast.packedGroup 6 0x1a740504c8d8d563ed2645c6052a09322611383830f811cbe35e85170e5d321e0238bae990b085412e82d48f131a0c34a848c821b042c0868dec87cf10c4958878907cd021603f80850559320e2c693132581320605e8429074a1e7c3d0878b217247849434c7f822e137a63ec70522f91ed635487b50c5521668ea863d0fe920261f288591012406247ac8f50fbd1dde16d87771f9d30ee0128c3a83e3069c0f84c799d9610ac6a14c759b2e3abc13f8eb698db110451945819ed23bf42c08f6498c7040c43f4c5ba02a177c97340e58632039258fc44d163d315e062806c989b02dc05d80b11a86057c68c4c4b989634bc05b8e20989702e405f8d26988f311c69780bd1a41311e05c80b51be93116024804b0665310e92e818102f6030c036423f835208fc61dc02305e130e6025821300d9035e16c80d6984b40d48184a7b83460742452c2db06fe229230cc61f0c3a186453d4c15a56651cc3e647dd86fe1f72549ca93088629e2597c20b021230541a54b1f888628c258ec6cb24052c6e08e8b1f165d047608e8b1d088e2c6a610c7f32991307e7678d4725c2366a1dfcf251ea63c1c1df8e9e861717842ec830a982f0a042c2493f8d9216eca5347dd85b6440c91585ad0fbe1f7438090e90f8e0cfc49f476397c21d8a015c02b005a0bc23d4c06b09bd1d8e3b187a9183d16de2c084010b6d0efe0cd83be86bf0d7c86043898d560b841c4930498271a741c09236981b1aac8b983070d120b8ca7886fa9753409c7fe890c95eb105c20c802e93e314b42b449e98d560d3c37d494d8a6a47fa49bc5df1253049c9734923882e27c248ec6971ff21232033c06706b1243616f834f061924062d791aa82630bbc098837491f738ec71583151c1923ce10c821f061923761d388dc91c316e4a0e48df93de4f8403648ad915a2d742818b36915b14042858b3a8487090c17a8a00914f00c405b907483130c5c0c490bd01d510762fc881b083a209a3fec57307ca1ff244dc38111c1225e2218a588eff53a4528839f14a9109e97684270efd047e06c811e91272d0c15a8a5691171d6489c48858aee1a9c34b478f8c22478a184c2df0611002e0fd878f0f0a0274004800b1909220e4da939890ff02b485f822a905b0e848de480d905a203484b83e5115920b6289887f0e62144c43f94df09fa20b431384fb175120b641694cd10fe144c441482da99a144c43f882d1731220e8318731103e220a030c6a50b7a404492993bb20a21be408c8060910751148108af48bab1b242de901120421754888482d8c4253fa3ddc7bb0a3e2e6a3ddc50d25aa1eec4168753170d20b628688828f7714343dd882d110718cc7d1482d8a222d4a3fcc20d27691eee288851316b118be03e80988bab087410790f28b0f0ad49bb442d8e1252aa127c4871246245431789071246093c49784fd281e2432127d4cd1252093c48e91390e9624dc216907f10fa1fdc47d894d11e510b628c88fa849f533449486a5006200cc01a85f50b0e20ac41687f90f76220ca5d87230c260df444288f3049e11342ea842c9107533449485870fda213c4118fb30b5e17d430c874b0c7e24dc29f907e8c5f2454317891d11e6142449794cd125216bca8c88fa8c5f2454317892f0c1e220c49b874b2975220ea66892911065322317c62f1229220e47d887d10022174479462f8a1223ca243c4870c5e140c47948438ea63f72403c5bf21191fbe066845c8fd734ec6b5849f1ac518be31794c5121919f610b83588c5f121c480850b11e5124e363862e890f248c497888311be00cc01a84930bbe184c305860f0fde222c44d869f09fe464c2d78897104620ac33e8fd51f661fac40388a7112641fc243884291bf220c3ac8901110a184c84d48838eb200c401994cd110624a448085fb20ca44e41be891d0b0e20b43dd824f044e0e3c46f4883a99a1d6435280310066220c49488f30bf613fc48691390e4624741be9193105a1eec4f4824f044e237a2c3c5f50b0d25360188035032b10342fc84430859064e0c9819500d91fd6431903f20711f0e3fa87c289430e8c4a64487893612842434587806600d42d7858697bb00cc01a86a10b111f6e17d87db049d2ee601683dc8f27041418b80eb0f263faa5dbcb0507022aaa1b1d00706c52b9e0fa802d07dd10e636083e50c46146c20884690ffe10e2009c01315cd2ebe00990a89643004c954412b802604aa580c0132a6d04ce009813295f3004ca8b49f580264f5a4f8c01327a927be009933893db004c84949e980264fc20e4c0130391279e009904693c7004ca1d49e180264e824efc013276d276e009937e93af004c82149d380264c324e7c0132765272e009936e81eb004c07a49c780264d3a4e1c013208926fe00993509377004c86449b780264c524dac013214d26ce0099168935f004c94e49ab802649e2274c01309d126a60099222934b004c8b149a1802645824cec01322552666009912c932b004c7d74991802644a24c6c013222d262e0098c12930b004c86b4981802642da41dc013107525f600990ca92f3004c7d54975802637ba4b8c01320f125a6009905c92cb004c81e4865802621924b0c0131fd9257e0098fe8805f004c017406d802601b24adc107187121164ad842b1089256e6a884251a9d25360ec894c91db041447649579aae) (ReplayFast.packedGroup 6 0x45e4247869508e64c648c883dc801f1c3c48b879501fd001e003800f0c7a38c407580d1011e1e4a086ca17056a2982075c0071c7218ec047818b07220e54003800f057248140a2863b021a1d7c6f68d2901d6150471a816702d61cfc6e58d7b1c5a040c08740eb80621aac4a9875f0e1e1b1c07182090902285c48c82451bfe0c0c8f687ab1c5e372c20092d102061db2047c08f001e18f40038e30811f06440038e39000e18ec00787ef021a03ac1ca853b0abe4884047410d817602dc69f408f9a5200c41048e331bda04342038c61248e1e840028933122242e4281808e81d703ac0a642b98d562a1437f42b781ba03fa075c6ab22e60c1c0a3869500f245e424a931909b2070c846931e800f03ac007863d056618ec3c5800705720adc1a593171cc20d14625434b85e60e541c8945d142e142450642b9800e1e2c3558953001e18f4240863b06960e540a0813d0f9e39846978de10ebe01cc36386ff119a0ae423984891c9a100421592cb0efa1f941eb83bd07da394215cc6c71bc2319c35582f3122e323434b8e0305ca09143bc8dd10b0a0ae439f8e5c8faf18ec98b47d18d0e1bea3e7c00701a21e2c3c9c63b08bd0d2e003878b01d6003c104863d0d560bcc31d917325121a2416f93171c7e39841a2814b1a5e091c3bc8dd1020a0d2c3e890b9011b023403881511afd0d1698b91730d2a1aac24a82df0d120c1c94482f3068a03246f087930ebe1de46e880d90fae161418c83b7244e38423c9d49f24de4cca003c78b01d6003c31e863b1bea001c055845e800f1aac31d878b01d6003c6fd863d1bea062c1ca875f0d8e1bfc1c8820905e612043c9869508ea12246f88401240a34840a2842b0f56370c08280068f572334355875f0d8e1bfc26d81670ef248649f194030fc64ffc5d44007806a0d2c3e887d50f56001c83a47938c761e2c075800f1bf618f46fa818b072a1d7c363839118a61aac4a9820905e6245c64686971bce0b9490287791a42370c12281050696517450b87d10a1250ba3c5c0eb001e18f417984810a761e2c2d1c5a31bee39942b28e5a8f17082420388148b47168c2b085631cc1168e6fa855f1bf516166f085851c8d0d1609d81dba40a37d2075c2f3001e02ec084818502120824075418ba40a0532042c5411cb9003e71b8085001e0bcc6fc80bb020a081c0758184821f01c4140882081d747943d14085801e0bcc6ea8df90176042408780851c2603ac6f2818b03b639220c5c1090f9e33c2075c0bb040e0bcc3c580ea821f1a5417282df0b4645e2042c00f1bf2042405d80850316081c179830d021e1e4c18983450f9f1f4c95f47939bca37e408480bb040e18ec913827b0f2637e40a2854d240a397a3c9c63b1232245459e889f248e112c6c1915d1cbd043e6fc80bb1baa081c179810f0f170c4c420854102ce399a087cdd501ba0e446fc8c6f05e63f8c8d6810f01fe152c0898e6283170bcc29d945f03161a541729179040e37546fc80bb10820c4c08980fe83171e2c0c5830c8f1714ec10382f31c2637546fc80bb0212210418a8e4902ca37940edc0bb02de076c6c1418b8a760e44179810f840e37546fc80bb021221040c583130f3e489c3c0827b021e05146f291c7113e360a087c13f02c634cc1158d82810b38dc00782f3010a043c3c5853b0c760bcc0a692051bf2397c2a6878b840e384c6fc83191a1d043e007810f028d1de637f85a389b6134407f41db84fe20c2087c08522e60b7c6ea80eb9c260acc0b281631c9209f465c4085801e45cc16f8689060e012c8078fe30b4605340a386950d5601e424a83c3136d003e71b82f3021e003c18982df22e604f40828207068a37943e780d90f1603aa007c10f001e02140a0813d05e61e4c69981db1bc90ae606c877883b7036402581db016e05843bc8e66810b003c025917325120c1c344869505c6403c1068fe3244e168c3d38085244e09ec0258695041a1e9c15182071c8634cc6c1824705710216159808502951e4e7248de50b0b03643c940858d56021424a83c3005d043e2c2810e8f4f30448bc458582b23752087c00f0096375472481571b060a0408781411a6616140edc2451c0a08344f7410f821e012c183820d031e01b2007ce371c2632f415981fd05e6003c7248319020a0bcc1a287cf0f1603ac06c81531bc9003e18c8105068a1f3c3d3827d03b6003c3c94cbd9c6e375465e8dd505be05648e64cbd9c260acc0ab8d8304fe32e40ac8e4899730e6c18a82a714a132de3bf8a6a996b1a9c7e54cb38a761d8a2eec70f0bca1774386875f0de2197a658c5110a322e0a657c043007e364a0fec1fd195e08240fd8f16995f07f478781ff1e6107f60fe820b040e3c4a193c3272865109e1fe8071084d015e01f843107ee015a656c20b279107b610781ec995704c40aa9181005d32a61ec802e99433e9c9a29145005a4982005c27f0015327e0818dea9933113450642439c6238fc70182431c41325e64b8429084a358264bcf7d085635a264ad513086610bc6d849578e961a9436389570685305e7a58d691b6e305c7b549578e961a94363871f0bb205843a142498492352c4ab4c93909e521a2c9c3d90b25323e34486830df6170403645d58baa48fa4f6c75113d9018636480609153045406888a8911b089c44640a19f8a0dfc43687c705b6))) (q (q (ReplayFast.packedGroup 6 0x48c213805b014a06864b481a10382067c15586352a59109e2d6863b187201b402480471146117c21345e58d221a1c3468635114625a403ec07d010e0512075c56f011a476431d88190722135c075912f19820432075c56f000e1b8404690e709ae1aac40c80eb092a04f408b863b031e4c3c2f282e31931331641a869921c1326661c90e719320584969829e99330acc153829f008e057c4e345e598720c344798c990b1a4b5c2f2918a81d720641c8856f011a03ac26b8a2c9987224ca344cc18a1232fe4498a0c9213048c0a24427a67e0acc06a8427049e242403681f71cc2114471c8dfb1bae385408483190edd326637088f323de22142e240eb9932001c2b7808d01d6051409390e70dc20d8e987829f8a721d8c73440eb8d5612544a98c9910320e44003856f011a476431d813f09b6439c370930f18e60d8c17282df01fe303407591c702f233043178cbf00d20f0c1ec83c5053e462a660c5e725ce14e265fc62f00fa32e602d89b69933135c2b74c8395ca50d458b4c0da38e05da40cc007060e08646068819231227bc536c6ab14d9319e45582b5111130360a680070ade0c1c10c88192312136c3558097152701b4536c02128cd2066003808d060e1aac40c8c0c945b18ec22c83f91cc1229e5e183b90efe392a213c2b318950ef67c08f8f1b7e3e646b683bd084d228e31a93ba8b172c7c516456f811a1aac9858490811b001c37980070de20232075c58b0c2902360468391072a001c2d68a6d060615bc075858d091d15be0468a6d0606229c38780070db615bc1c8863708de086431d848f0b1a3ff44514a6d861a1a548bc4909924e246c47c890b2a3223fa453c08d07220e5400385ad0c761d7ca2f9179091e1a5418688f30b1a3ff42e280eb0c6a228e8a2918a81d718ec0754897889a110c5a745859c6216146e848158c7629b45498a708edb02c46cb43f987f228342218a0e87f318ec15a889711250d8e479824799060c32075d12f12122052048cdf50176228a046c00722e61a543789178800f03ac00388a71cd6001e12383f90eda001c04680eb02960c1463780910dea18f46e8804104120acc6258de11a5e396c7018031080e041c1228362848f001c37a876d0c76001c12383f90c7a02340758c99028203248bc86951fca085c65e811512be11bc2408de11cb61e2c7288c67093e32e265ed49f24de026401281cc997339443af834f27d23f8c5b885991c21319e29d855d18ce397264cc63d01d637422b7c6ab23063fe434b43f98ade0fe43b68007011a052c1828c6f01221bd405f8d331baa3814731842900820804122810708063e82637c6f522f1024608a80908adf001c3b6808d07f2091c0a084811c8637542b786f51cc515be6f284030a92319c733855d02c239248c2856e98cf036494543f981d6397a123c6f5022a45e4048c47508de0fe2046c0eb18220244104863d0eda001c0a7813b027a03ac1598e3f1a5e091c37a813b1a5e00c46e88c4b1cb6101c898877d0119318664c8a1688a3112c2288b3c8123001c075876d027604f41598c4b1a66390c72f8247085202443be8811029e375437a84c9890245e42478e6308de041c20185490992127c629d1451cad1db6075876d182339ac453c63d1cc11f966e88e4d0082040c3f248a39ba2378472e88a3114d20c6488883092b71c3c90c873901bd245e06a806c8edb1db437a8006920f085c7f248a7922239423b6c907000e229c0a6830501d6120448b876d0c7a37d248bc0bb0eda18f41048d2f1cb61e4c6e880310a96101c02090ae920f229c8bc846f028a256c00348a7920e18f445380eb000e45e40a3847508de0c141a7835701fe37d472d854b122d241e45380eb000e12048bc814708ea11bc18293d106ae03fc3b6c76d1cbe37e46ea8e631c0a1e4c2018ba9008200cc10090ae914f04fc03c917908e611d43e788a70c7a45e42378a85091e45142d480eb000e256c48348a781d61db48bc846f091e4514003848112b6229c6fc4ba98a9a152c7c948a79cbe1534453495b82220d3c15b49179bea396c70187931ba202ec95b92f2920f384472d8dd11ca2127c2cc8b70914f397c6ea8e631c26395c20181fb093e241c42047cf80961f3a3b6c0bb017e3b6a075c63b01d603443b680eb01a218ec22f80eb150a1aac2b286f891430d5403645a3807e3622075c63b01d611621fcc34f01fd03ae26b891728be001c0758305090218ec247914508ba02ac066853b087a0fe4104878b0b4622842ac8dd71cca39644ad8e0691431e4c3c58209114201045d48d31114e4bca5d4c041175200c44208773093a3952450cdc51b9e22849794ba99a4634b468e895b8066210248bd45f000e03ac17f83050c76135c08880490d5645e4247847308ea11741ee80ff019a164419481450bc2048c0d58968922345141f683cb0929227e9f180a88b4714ec29385a31b8637cc420c04112b50fe66fc8dd51cc634cc72b8e0501761e4c020803107f2127c10087729063399c6f28dd51146395a40aca19056a298a3f2c03525e11f3e4db802f033e3f923c9c1030216374a3c5c40707f6394a1a2cd8300e234ca075c63b01d64c5c31d80eb068a1aac2b08a850df11db62b0846086974b3498c434581a2062e2b2845e81d718ec075818a821f007c03640eb89ae023e0a6814700f2) (ReplayFast.packedGroup 6 0x2363228247029a0e540a28199011e1aac4a980070c761bd43af88cd09b61b7438780e30f561ed43c0878b09b60354036804b09921cfc370900301191e063da863b011e091c0a2814d072a19140cc86f5119a136c35589530ebe1c3c36e80e30f560b3416a80ab0dc31aac000c0010a4e34846fa8dc31bda35cc323cdf925f2101402081050416401a000c27b119a174400086470a9a35fa323c54d068b34bc03888208147153472f40058a9a3742000c1870f3e1e843d187812172191c0028001068a244437081870f3e1e0443f80a31a5e10c469647b58c76191422c47ab856e0b7c3d547b19c42349c6f58e251b92320425189111c3d1e2e7108d271bd635e4712877388524b7a371cd3518c6375a370cd7b195a35fa323c09d1a264bac6bf45d18212040c6e542478c76001c0cc8645048e52d471442478d56254c1238395027e1d7c46684db0ba2191c9f646678a9a15047a346478e1e136c35580490f2a256c007806d01fe11cc0499027121a067c01742478dea091a322c4d7033117966ed8e211af2027c7124247828e01e412345c5815e36da2c6cdfb0a9a3982264ce011b2a369222ace210a9a37aa123c6ab060e45cc34a82e3092a07341ec8cb91329066604780070d5618ec8bc8a850d2a11d423786ff0df24f441aa835701fe06641ca8305048e1d7c2e2814508aa011c03f816b12d205a49f187af0fc607cc2f481aa88ab18ec003808f22f211d454286ab0dfe1be49e8835506ae11bc07f8199060a091c1ca875f0b8a12042648deb08aa389c7118d271b9237f43c98407006202d4020858c899318ec003808f22f211d454286ab0dfe1be49e8835506ae11bc07f8199060a091c1ca875f0b8a4d9c16a80ab099217946fa85491bed17962a5854d1cb513268bc846f08ea2a1435586ff06ae4f4407f848109923ffc2938dc31bce37e46fb8041020e1632264d17908de11d454286ab0dfe0d5c9e880ff22f211bc24791450991171609f85d127d913362a593ee88ab22d46f54247950a1aac37f835506ae0664182917908de11d49e880ff0df2123c24084cd048e05142e2853b01fe11548a2836288ab14ec07f85591b92327c22a4247891e120409f82468ba3011c060806c848f091c713458d840a42ba123c53b1bb645146e480d9048d133618282cd26ce0b54062882500b602ac0a2853b22f211bc34a848f024625a48a2938f090e12042648fff0b1913262408793030e1e843d190b9102213243c584cd1cb634c497c8d8089931e8c4088e5f099237521b1ce211a4e10a41b145c7842a086c18641c1920e45ca0ccd1790d2a123c0a681471fca070403c81988b8b011c0b58baf0acd16366fc8de71bee370c6f98205108111567138dfd1c4a388c6938dc91bd600cc1028407093a02d4020877286c7388c7108c4b1b9235e422a8e1e853f38946938d790ba2387a046ce091c2e386c04688b6848f388c3c587b11c3d070602d8994833311cc4b481c107b9023e00382470722023c0a681990dee1bc48c491730d2a29b44738e28811f0e443558097011e1bdc26d9189060e45cc10c86951525091e003863b048e1bcc10f858d048e1bcc003863b1c520b3412386f30dc64c3c31d82470dee001c3799221119a0a7c2b68cf31c51091e00385c70de2091c1b1863b0b1b534471442478b8e1bc4003824706c7087471442478b8e1bc4003863b051e171c2c686ab048e125434a830d1ffa18ec2e286e1119a18d448885aa848f171c31d86f1000e091c147c2cd1c51091e31d80070d56254c2e384db048e0b941b182e30d1e163437883950b8a18d42f283c3078a18548c585f1051e38a22c6c5c10b8e136c37886ab000e163424a869508e611d418681c10c761796323802f0bca01b22c6c5c709b61bc400383d90b1a0c342e0863b0c8a191e02d82d51c5119164db85e5191d171e8bc8695061a123c23992c086c71aac18391730d2a0b8c24a858d29e103ae32385c70c8901f6367863300fa00ba046ce09050a35e2003c00701d61bdc04681998722023e8bc848f0d2a11cc9608fe4811b023c07580070dee488404691d90c760d8c8978c670f6a066408684fd0ddd0d8e07580070dee233404792210dc602340c883628b3b0f1c213c50909fa2cea1e3cb3d0343140c5bc408f92121a5407580070dee123c0d080eb000e1bdc0479221011a476431d83c7225e3f7421343c781d6001c04786e3011a4c3a0d0c39123220f1a047c08d01d6023c00386f7121211bc910829e811f001c07586f7069e023431d856d011e0e441c388a7000e03ac10f83570dee242404685690ada023c1c3848f07220d2c0a2816b060a0df42399209087a11bc1a791d90b5a068408d850d056605b487282a70c2e07542ce8667148a28e452087f51469199e6418ba08b3b17dc31f884f109a212c8118fc10eca3ecc38c866720e6167458988b914850d2e066834a921303ac00386f722f1179604989088adf44bc213c10d0a12330a0d0c695271e1792075c08d23b2001c2b780eb0d2a11c447984d7034220644f741a18ade135c075869522e60e440468a2d01d61a54186856f08e202348ec8007056618ec21381451932016c04980c10341326626b84db11e601b440cc91b126a1a3627e8912884f02342b784d701d61a548b9868709b6001c479830d08de0acc179863b027e)) (q (ReplayFast.packedGroup 6 0x1e9214fc54d1569039612f8dc31bda37e46f38de9195e0414202826f0faa039212fc0b3017a35ca128c21504ba072c166839924c608d431b836f0561091e06594b5203a01b412a8637076e23a20e0c261059a52d41cc8637041e08dc1d682b08373113422389408333151c2a78f4c8193086403640b9817a171205ac0352591023e0238c56811b02ac172804700d9003e7138d271c2e003c70e40579e92100479d400f8212082c2008018800f37d47f88ded1b8634846fc8df1020a0322000c08d016a00040039179091e023c8469234800f02340c88007001e38a402b800f011a045c0478001211a0e4435584810c76033c169895f0172052c0a88155024e425446f802107ba125464b83bd08de2f844a540b98722097c05c405780020e440e18355060d003e0468117011e00048468391293e001c355863b0ebe1bd400786dd22e60c1c0a5814f0d2a070c24a819907ba008403680ab0186015c6934199819e0b4c4c082510c6e012c94a93e2811b023c000908d011a06368bc8119a46a123a046c0010722053404b808f211a001c007808d0172097c71440b98d563f94183869502322a4a046c0b91c51003e04b83910d561bd426d9173060e1a540e18a92800300040c8863b0002003c061845f011a000400780c3008e023c15c811511410236000800f0186011c08b806d0002064404640e586320d1a046c08d00020394007808f000e18ec0a8815f02ba055c0a58e29072a07dc3558953090206e42ee86f50ebe009c01280a70dba400c3f183ef03ea088418191ed108a37246258e171c3e23b470e40e58002003c061808f0c760b3416a80b9072a029c2c6400f8002003c05ac1910fad015e71080571af1003e000863b001e534405a808f01ca45e423a846f031a063c4af819927a203fa0ccc0070902388c710854906c503960038117031e349c0cc80e5009201b20ccc0071c51039604780070dea38846bc8c4b00af10a402b40c98416006202bc031007e4bdc3be8dc91c42389c70b81051959003e00081910c7647ec05a80010d56001c00781c10d2a015c24a40b9842a086c18340578296017c0aa8123136e0f0c1aa8307042a349c7108429053d003e007808f06aa0ae2007c0010322001c1238001027a0e540fb80b5011e001c31d875f0dea233436e8057001e37247108e271a4e35e46258e170082101497c8031020a401a02bc00103ee017c05a808f0d560bcc31d82cd041e171c13d93e30c6e056c94a8911047226dc1dd8057017203240728d6f05c63742072c0d903320b8c6bd80e51aed0b8e957878325f1066671880e51c21032606280ad1afd02e66978d131a4a34cc6968599080a0f9a02bcd1f1b8237846ee8d711bca377c6ec8031017204142cc8056818b114c2278449174902e605680b91b2102d600080c90282023405a8cbd01323f9400d86950f4d02d60468001019203140cb80b4818b18ec000808d29a2023c0038e2901921aac3af86c7018a1bfc08a80b4818b032408b80b5a59a0262046c0010192050400386ab03821a5424a9333038e0c1c10d8c6f1c51000604780070d5618ec0cc808d03ee03140a68145072a000403f81630b1a0b8c0b5864528be157c30a89111b9238947138d271c3e327c01880b523f21e8c1d24615800e3afa171c63b011e0234062814d072a00040a2807f0b1a066400382e31c52517c0a281630d5615543d843c5878a02d405e8d50878b34f405c8eb685c718ec047808d018a05341ca8001028a01fc2c68199000e38a40dcc3950b1a017c35589530ebe1bd42ee81b90d2a0b7c1718303136e12541108593078a0f0c30a93e903ea18dc8aa458d80be1aac4a982cd042a171c3478695136e12542c983c50c2a0a72000c0c5028a02340cc80070c7600042c686e30ee6157c71447738c7602340628145029a00042c686e301ba0e540358199011e001c71486f5119a1eaa371c0dd00d6171c16f91fb28be03fa2c6c0c503320004046858d09ae0534003863b001e38a22c6c0c5028a000406e808d011e086c2e3868905be1632322c63b23f50006046800100d24c92000c08d0332001c000824685cb0b943718644848f01ac034805f0d5638a42e3868900c900060cc808f000e0bcc37a80010992091a000c6ab018a18ec0cc86f5011e0b3462380008dc702e40598d148c8b350c0568d9685cb02d405e80af1a3103168e380c48373171c02f86ab0dea177436e830d0d2e06e44b440c5811a03140cc80070c760b9432287730dc638a23b9c0070c7638a426b800f872a01ac35589530ebe17744668795001e03fc4ad8695121a08344194645800e0b943228e288dc7157c90246458332135c04680c5027e0e5431d93ed0ebd0b96046819900d61aac034805f0b8e1a24032808d041e01a42e3809900f618ec166808f042a1aac34a8495266616442ec82b1018a0e5417283b70ebd138e7288de109c63972172c08f011a031410d85c70d120b9416f858d027e06642aa81788b1b1aac3bc40c580d22652046c199000e18ec04680c526c638a2062c047011e001c17986f509b6321c03680ab018a091e7138deb08aa2cbc70b408d848e001c04687b50c8a38a431d82cd1bf609ec2c686e31b0919163da808d048e1912370c6cd13d119160a281670c8a3b747738d472a12366a322c1671cd2361469a87731cc1) (q (ReplayFast.packedGroup 6 0x132206cce171c3207046fe40ab820603c40c2409187a2231c133826d04b6164496385f080fb0e644ca400f8e6a47b2006c0bf0ed9001600086a90de21bd4002807d001e039431d84d7012202ac00680d881cb0824100820703b63bda006c74b0dea135c378863b001a03941fe840108b2359c26b842b168a2cf427e8541167614d47cb40e58c76116407240b59abe18f46ad400d8c76062405a845904d20034742863d1d050036006842b11ed00362408109001909a669b863d1a71062631d8d2b03123a4c31e84591d21062601892c881cb393431e8e4e81b318ec26b807d0de2036422c8ff081b31bc426b86f5012201f4007863b0156001406c80e5031239d431e84591ce1062675e863b04d204140c484591d8109a62408041001b00d43b8877d08564b2c006913a81cb18ec6a2863d08b2350a06cc63b1d9a18f422c8eca815702ac05d80bf0691028e1e38b8a80af036402b400f8c76135c002809101ca01f437a86f1090237ac0078268810f076c051407d8122001436e86f509a2135c37886a90e1e18ec1e888c7028a47b4071808700fa0ae422c8e3080fb1d2c000814d028a0dc41cc863b040e01f41a2833b259d0d2605b84611a850d160a2814d06e21d2c000839900fa081c31d878f07ba00ac19dc31308b237d405d830782124b6a03ec20707a2231c3878001017e18f419d83d90f1e18440df92cf00fa0c4c7d68306867718f405f820707ba51cc01593e906260c1e6fc8451049e3ea402280411d35021e04384d7000a18ec134c4591c41039605584610789021e37886f5000a02440a2814d000237ac15c80bd0e961b7438783d1118e47b41b883990d52038c37a84d70de20424228830703464b3c134831301ca1e8c3e9834903ee07f48f381ef00960f64043802e860f028c3c783dd28e600ac9f48313049e403402280411d010b9653d81d1041715f434b4203956a113455541db83ee49b40fe40d987fa101479e40a38406082c7794091800a1bd426b86f10c76024405180d905ca18ec0ed80bb040e18ec90287e51cbd076e9028e2081b3028c26b863b03b5028e04880050dea135c37882b9087a023405e810901b2081c31e8e4f1baa00d41fe80410146491a06cce27087a0362048c0050e961b7437a84d109ae1bc4354870f0c760f4490288c723da024471882b99c2e18f471b41899d6618f4761409187a2231c31d92050e1e000404881a3031237d408482b9028e01e40718e211ba2397c10380bb00820c1c2a08e5d0e7e391c18b92da860f246c48a9247005e0fec1e18e50857304fc133839906d630320c4c63b240a023405e810901b2389c6ea80a3122a081c0208451248d036608480bd0c7a101410584551232245492340918c76481400080d91bea380c048813f1c7e0bd415e40919c4237846e880bb0a460c5c723873f010a024206cc63b240a000406c813f011a062415c839301462ad206cc08d01b20626702863d1bf9036615c8dd5021202f46f280a301b220c40c4873f1c910ae605e863d080a3724084833b08aa4bca046cdeb0c7a37e2002c74b09b6000431d8005011e023437a84d723ee38c2123c0cb000e1aa424a81470d2a01e4123805f05710b969028e30811f4cc410a808f029a09440a242bd955609e655e85091569070617a90d51579023613c80050e96136c26884d70de21aa431d81c1057a1254685847323ee380c17282411ba2080c0848041060e083c0468d2f1c9a10ac7d084011cbd0c1e1f68e5f188e3844728831929710b960a2814d000204941cc42bf85ca0d146bf42bd8dba1aa44a9870f038205140a6874b0dea1bc400091ed06e20e643c7825304c60a7e38792c707ba0a7c2f8802d041e07ba14fc70f258e0f742f8802b0e7a0cca0e0c74b09b61aa4000863b0196001c0e0814700f2091c02f829f092a1a5415cc969035608bc11a82cc853f1bc4065863b00021aa43a581c1053e136c12389530e1e4ccc963825504ca0af42f8873d0e764fea14fc78f1329070615f81c084f3001426b863b23ee37d212fc045008639e2072c0bd04f100668e78215281a073a003c04b041e01b2002c4db0dea134426b86f10002006404781f7042a083c9c980070336039415f85d1017a10f412f80051b8a371c0198043248d097e05e804104be010405e803320ed097e691854d0062491a072c14702d203920cdc3fd080a0fdc6298e4e81cb174405e829f01ca372c6ff854d0082306a072c5d1017a03941838dc481cb00cc17a8dcd11f601047d44007887a12046e18ded1bf2379c6f4825f0082041401983190336039462380070f6645146f940e59bce00cc6f682bf028e0b8c072876e84bf10f47f8840507ee451476940e58002114c55a40198d52254c3a584db0dba1bd426b86f10e1e0004240863b04be03940a6814504a20ae42e883a5075a0d8c01983bb1ade344c214804100323e846be824123da0dc41cc43bb807e1dc43d18278875b0eb471b82051bfd0eb6101820b1c090e962258405088a360c3cb8d3286c735d4691803f0062401c97c42b984be149c6b98dc31a42191c6f640e5800218ec99881c1028e091c0fb820f2726039417182b9080a0d1e1c98e048573174412f82b9060e371417a8dcc860f01042a6824f248d0b8e4178ded05ea379a072c29f01c90ae66bd8e371bfe15340c3803f04de) (ReplayFast.packedGroup 6 0xf442f28091038a15ba048cbcd010a02442c486990d42148a048cbcd10561fb43b4884f0c7e4aac2d7855116fa1eec5a9408f84e2090a044c63b04062c6c40a822905b6091c2fb869d07023e243b5886f10da1efc3e38089035a0bea044c22104e207541fc8289013e3cd2022c5e709e6185c2f485d900020df40a08399011209cc0d681c5036e2f3400283d1008a021415e86a10b121fb4427886d0c7e114c6014085971e2dbc5a8843916f501165e682470992331431e858a8073000415982150b222f3400c807b0b42190c291884d0eca16341718bb680332f34890837d015d000e37a8002800b00bc4b483ce8007000400280190966155404286a902261bc40b387370e76011439f81850072073c0fb863b0e96023c9c9870f02e214d415383f123f6113c048857724d643743ca85e101fe4d7c189833b078e03c42b7800286770e6419d8d95049e091c1fc90d51e5a3ea475a43c79d5e3b6c63a8ed10b3229920e8c247078e13f4a404091800207447dd86a9009202421d9c40107f63dc206ecfa91c6102163788001000a00640b387370e7601143a586a90966044c04280ff08ea1252042c6a9009223740b381130092000404280dd00da0ae60a28147012e0e6206ec049000208840f18091892a05140a38969012a0e62042c16702260124042806d01960512042c20f04d2449a03dc63b1636080c30c858b0702091a022c0490e1e0f4424588c7028a051c06f86f10e961de446e8091073100e601481a301fe1b4c19a40198de2134400280450226486400280dd08ea00a4000807b0c760114042818527261ce438783b5075e00e415c86a90f2a073c00c806908be2fba15cc74f028a051c1338398810b044c1e8848b118e13444ad40458de20212001c0571e923cbc7a08f11008a1664001419ba1da2d5a042c07b000a044c3878001010a061426886dd0f5e178c3ca80ff04d20cd2042c07b000a02141ec819b028a051c30a817c83370f44463848b0912012406e81230b8e00bc0d18950810b01ec0008085028a051c1338bb903a102161e888c70916122403d80050226000406e8125010a0adc9678950810b00140b1807b0002402426b87e30c760c4c36983b301fa0cd48a291e708b207dc10a819b011a391c7108d7f010a0a04530419b889e365404682b90336093c7d4461584ce471a2e3c11300921c3c15b81230da627848f6432d865a069c0fa45a18b4238fa2e2c14504c2051a2d1c0fd018110de76c8d97086e3b422d0ce3105ea380a22ac5f70bf651b2062c5f7249a114a03dc0050de21b743a5807b08aa0312057c58b0c86213442587650b1a114c619848f01b208a4057883e8b1b148c41a8ab68b172f341018815023a08a4123845310de206c32084c90a4f24c42d7906916f913265d38b84848f2d142268b8a818b1ebc08984d10d521c3c2f180df01fe012406288dd09a21f8c3d786370bc6185c2f485d9265e135c26282470991148e5618acb158e10e456244c9979a0004134814d028a214c19a837d0732046c0ea82730566190c427884d20463f043b283f708a6123ca0b8b1316564d54598448f94fa2a1c54c843915190fde55e8aab05c7140c55942478c7611643d7800100ee05f409f82472642090a062c4d10092044c354870f0f5e178c06f80ff11ba135c3d78637023a000410182db0bc61f8c997826910a60b8c0a6814506fa046c06242e38f5e18dc0008203265e2f3421e87e30c7601dc0be811b027e0b8c123932107f20fdc33392aa88ab01ec26886a9000a044c4ad8691092911461a4881480f71d2c36e84d109ae1bc4354800502261c3c00083d10912231c34b80df12b64f8c16b80ff0fc61ebc30c832d248a223c84085e923c601ec0a6814506fa0e6408d827305662f340628643109a3f043b282bd08a2114ca0a8b1688a71a74a7b445194ae06d6534850314bd03665898b2b164a10e459640c5979a18641018815023a08a41b3908f10e63e24619923b015f41a45c0407b86264f8c000863b240a01dc0be813f00f64c84121813f07f2036203dc7e32016113c31d9205000201ec80e824103ee03140da80af060e38c20dac2e31d5e3b6c7568ed10b3206d2062c63b203a07dc0628203102a0b8c12784511f52382c6bd82851c59113e0228043007e36721e2c5411ac90d1601a80311a55082e0e791e704150c8e19186970bda0d1205bc3c5016d112e7c283f51ef50fde101811d07ee0dfc1c0858a889301142d144459b8604146f643f78406047440a82db0c3e08a432094ad06cd0f9e02280411d290a7e0fb81f303f9003e1e888c70e1e4b1c14f800f0be1021e0728086816b02d46a743c581760f1205bc3c5017e02dc6a143bd806600c469143bb8a8236d21d6c54d0a823e5a1d2c4fb197d0e4e0d3832b05e10dc68298c3d14310d8e52b8b4515a62c142118aaa86930d242218ad516ae2ab43128b068693295c5a28ad3160a18945554345855a413219dc3f70b410c7633f8952862b0c547a78e8d06323c6a18ac31d1d060c5473d431d862e0c7478a42698d0622ca12fc0351c99070636987468313039c4b240c18af6443203bc0c100ee227a0c2d26328e2402203dd4b5059a4e24107863700f60ac205ec0bd030e1e8c3d2877111ca1682084c04104bd03c605d84c8815f02f40578d7e811b02346fa400d801a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7be14a82d283ab05340aa814a839f04cc5e041bf8082112205ac0bd0766491a018c035006202d20dbc19f03dd06b6127907681cb098c6ac4087810e039477682051e6100661ce8018830b06e44ea413188e24d34a3340d984aa09942f840a18ba21112047c33324c6023a04fc61b17e5000e37a8002811f3114686806c802f005c9f440458d66483201cc3851419007627d8b8080332b4c2268adc802f12bc3f1400f801e2ab455c8ab108722aca007c00f002e023a007c48f08a621c43b4800f1512140c538400f94ea1542001c00f0a6e1bc400193e90d522442001c0030ac6003c37885350e761cfc0c7863b0032255c22f801d007214dc4ab853502aa1314000809f2702011204fc1550002027c1ba94ef06ee40a42f081ad229629ec02f93cb07b232aa04fc4c500020112037c2e5259e2212022cde11c8e38fc86a835d01b100e600185630072003c0aa815f0e7e1cec29a86f10032255c00e806f030a00040229263054e11441ba94ef02620ddc8a58a7b0bc208f402f8ca921b9011600185630072003c0aa873f0e6e1cec29a86f10032255c00e806f030a1c3c000809f008a4e04050404583ea15f40d394ef23da4cbc02241858c76063c22f80010666417c93182430002028610180a101223862022c2030142011470c92ab21aa111c5f685af17e1028631e834680df000c2b18039001e1cfc39d85350a6e045c378801912ae007431d818f08be057c0aa84c50002001c16682d505620ccc9c082150bc2478c03783150b422a9c5508aa508722a8a037c3330ac60004037820311f643548e4406f840601bc2238ad480df2bf45688a0901422bfa00ec15f02aa063c08b800106fa0e64a77801d030a08dc03782ac830b18ec0c7845f00020b340fa8185036e06b631d82cd044227bc6338e20830b00040df81ad030906fe31d82cd013f08844f7807b91fe111c48d401d988a237200cc003022e158c00785370de214d439d87370e7e05540c780390e1e1314000863b293e4f94354845f037e00640a58095063a01ec0e7801d013e125422884730836075413592f483ab16840428a9d148e2aa41ce8580839f07041998337188a27841068593039e07542d0858483ab18f41a38202839f388410180450992091c2d78b7d0a062d0203dc63b08be0acc003933106661e3c03d85a1062a2a7200cc141003106fe0af9197045a01be0039294803314dc1f8863b031e117c354853527ca057c08b870f098a00041be831d0032465c0e78253003a07546268e311c8e081c03740af862a2b8456d8ad908722b52037c4c5010a527c5e6824f07e20f9c000809f06c637440578105062e01bc528401d8d5249ac3c781bf038a47b400e82f084a738848cb81d5a93e000422841cfa7ca527c29b853506260704199833703ee0834134878f077a0f440e781d507ce313471880851cbe16c48998dd083ab2f3431e8247198a13220e7c6190c76388458d88150452091c26485271c4d0066a4f8117098a0004159800704ba094c158878f0c320062048d0d5048d005e2fb8453268221c45878b0b161a1da42878550801f1b7426886f10d521c3c000800f0c664fa47d182d107da0f2c060400f8c76000c2b1818f08be003c36e93e312ae1ca400b8091039e04ec03b92d30ade17920e7c1cf02a6052a0e7c7490bd24d9431d818f08be4f8c000814b0c76046c0e78e3f21aa44bc71041cf88aa18ec1018b1b102a0b6c114824721aa1a743b54091802e000c2b1800f0dba1bc401c80910e7a02440a983b525a6052c18e80950d521c3c0e7826b04b217c49c1841b08e612520e7d3e50c76063c22f93e312ae134426280010f1e2f3422885a10a460b8c1b140918e9217642f4809104e9005e31d80030ac6063c22f800f0dba4f8c4ab86f10072045c000837d027a4b4c00b8399075e46c4a778c4303ea08840dbc1ad0ade38840c2c203102a091c34e94f710de1ee41418c60802f000c18e813d25a613441f88563031e255c36e86f10d5200e4387800127ca005c39e83b5030a49ac3c7861123da0f6412b85f11876106a0c2c001031e0fc409e92d327ca005c1da839b27c618ec22f92d3098a2f34228808506c602bc72f85af17322c4c9a08a64815f0b8c55e406f9cbe0ecc2d7900d1732108c58940178c76117c9f18181015201bc0e88dd109c60414718400f8dba4f8c001895709a21bc40c780390ac6045c262863b0566001c16682d3272608543c7800f27ca4f8c000801707360ed40a992d308a218645e6864310961fec426808506c615c40c28279113602bc534418596262c3c585885d160d02be9a0943116ad027e24480c107b9005e3a48017012304ec03b8180801f1b749f1863b00060b34378818f05a608543c78117000e4e4c4ab84d1001e000c09e92d327c60df415984c50c3202145e68643109a1d9441a808f96ae2dd45cc84391701003e001863b031e1b749f182cd27ca045c00389570072158c000800f04d2205419c8348801f1b749f186f10006063c31d82cd27ca094c13182d3042a1e3c01c8001001d022658985af162101167798f3705ea3cc201cc6f10006056c0ac87e302ae053c02485630e1e1ca435484d10dba255c3d789ef27c6178c3ca877911ba0fc431d88870c2e179c2f485d9030613142798039008a000431d8089011e06b4106833504d2) (ReplayFast.packedGroup 6 0x14dc13682830bba003c80090250af2178c7fc8ced253606bc947829f20ed003e06a800f034e012c178806d062607940fb824f001a02ac046430780be04840918013005e1a5c0d381a304410b4616883b8815702ac1838e7e823f32c408f430d8c760df414182bd07620bd608782e50a32515a172cb6909f22e0a15ec63b021a2f0c28986ee854318ec1be828305421504086411fa8ae2d6203ac075023d0a8631d810d0dde2f0c27c8b0906ca296a141d1670ebd09b61ca875e80330064136426b9b7e1e5c6b64265a2720f8212ec4050b65094e1508ff284a340c481a86588487471c0a44203840635742128d64840710a42158f78816717642f082a8815b3b9475d863d1db101960328c7880e302b4038822b0f064b2c97c8f78815b02cc0568d6483e73894733863d1cb9015e5e1893b00ae41da0eaca0d142e13ec50a41d195ea4b9a0e2c1c5255613ec5bd85af16f9071659f85af168107068d789a526bd06e61f3825f20ee0ecc72f4185838a1e3a0a9c78f038a099c48b410f971a285c587944f15b9037e90e8642812317d42fd8a18801f0ccc96782f10442043a002c0910226003c12180050e1e18ec363918f20f648640b285d90bce178ca5d84f301be1aa45e087ef231e05642b540c989e609d2022cc952a2a544a005c045001502461218005212a003c66c8243000a003c064809102a605e412c81270e4a0014121863b030a2f020a9c1b91fb1024600282430192463c83d81530bce02420dcc0cd0ad503263548005048641ec007863b212a463c26b92050bb20ebc96a871f0191061622e856a820b142c5a4409189e60242042cedd183e3b9a007c005048641ec2ec94bb010a003c057c12704e902460c8825c810b05140078079832231fa007c00100f2049c002824320f6176484d84d7231e054c0b49159212a0fc4262814d075e0df496a863b08b20e6c8ac800f1cc2225c64a854d174901e600080050486463c83d85d929764b4c26b839b212a456426292d5075e05140a5818306fa003e228800e80cb10a42128d40808b3a8479383191ea9001629792ef008a00143638085048605b429a874500ca1764376813f0e422f02032c08502ce001437b804502da14d43638243261e427c082863b09b61bb403281850e8a04fc2ec872100f2131404c8125000201a404881f3015d061626d86c7048602140b687450bb2427c00286f702ce04149878535008a1bb4262863b00ca52ec09f9321043206dc0e880ae823b28345088505142d007600e8b44820b427c3f082828123006404883f91e6501163638243010a05b43a285d90a6a52ec5e086c7048602140b687450bb252ec00285e902aa05ac37b8167213e4c3c26d8125008a08740e080c9800211447304019823a006440a40458a1a035400081d5073209cc06488e31cc21c2c02240bd80d20d62022c81503720614114894f12de1ff44d14005810a0114363824302da1d142ec909f07e214d413586c702da1d142ec94bb00f2179c2f4930f0a6a059c387863b0d52136c37d8065000204fc0e880bd04ca025c1388961042e404c00240bd80021764a5d86a90df602f488f80971032262a022c6c7048602140b687450bb214d413582430d8e1aa437d808502da1d142f485d902d64c3c29a810529760494000814d06fa090c042811b0c760e641298251008a2f347308815023a132410182290d420b6c3b5824684a7035440c89aa820b055404240bd8d52178c2ec92b504a502d605e9247016a112a078c4fd16b90036078800c80173d2c7938f551d4236dc05881050015021615e8085048614d429782b917810b8e4ae84fb13910b461c982f103520aaa15ec085057a05840a340658196407402f8064857b1b1c1218085236e4c3c29a814709b61aa426b90650c76063c0af82bd00ca017c16942bd8c7611640e88db71d563d847b58f4b06ba120a15cc6a50e450a260658064850721440e04279982238a213ac8ad16ce2d1427f8b8084db205410184c9023a225c2b888a50452211c51288f5144509961278f4a810b0994042852f048614d4363930f04da0ed47ec82430c76051413a86ed09be2f048b39139013249cc013802507da415213ac7a90d8e090c5e083950d4a4442136c2430d8e1d142ec826ba9762f02132c0850a5e14d412ec9571781093e31d824e84b7032c317408589ae1b1c121930f0a6a021431d82cd1c52093e08683a50ddd037666c8144810b000429a86c70d521c3c9f28265010a05841da8741028a0254136825b063a17c420d8473018102163638243261e136c35487450bb217a4042804719b20972042c243213e0fc436387450bc617a42ec83970002135c31d8459261e136c354870f098a09aca1c817700da019406f81f701fe0c4c1a886fb0b5a30e42e0844f10662f3434a849507a207446fa824f010a0fdc07880dd0d42160c41584090b3a066a135c24109b61aa426b814104ba18ec22c805f05a601ec60b4265872e4f94000818f0571098e44b8b35088e2cf212ec06d00ca26ac13982190df500161ac833d05d64b0c90889e107b2001212cc0790131095e3a58bc084ab3f8c0f8830c806f00dc6d241af8bda06ba129d0dd23c6452c8f641898d261a440c4424380061d4c3a58207840e2cf4a478b36840f081c5c5823d8a162d7a103c5050a122d9a0fac05d09bd)) (q (ReplayFast.packedGroup 6 0x10041fa8cfa836f26244e883d5129d06be61583d5178d06b62858b3c8353423c98141a78e963ba20c2c3ab0599060e16182c500d905ae16382c900d9058e1cf8ae281eb049c07a413d82fe0dbc0bc410f8e0e1aec89b907e80e301c4a66818481832de4050c4ff1679027e07e900281072e242848b4280e3503c268800b16ca002c5c4800b09f22dfa032cb150742299a018cfc3105900ae30088a4802f43a47de400b801605ac1318c64801f4a845c6400b89a20614005800f006218ec1cb82cd281e1d2c9fb82990dea0e3c0b5837d002e12cc199802b021e111c1728071160e513c507402b86660c54038810e802f0614005800f00621c74386863b072e0b3414e940f0de24fdca2583c901060a6436586a5072a0e3c260841b08f20302007c63b001606141cb80310e961bd47cf86f1059a0e3c159837d098a003c0c180cf027a3214003940f205a512c01584b302c20ccc00b402b8c760b34a25818305663f4400bc263013e024432188550ed2043c17a8550801f18ec0058185072e00c437a871d0e1a0b3413d816b002e12cc007813f04c637d405082be801f069c00740178016061431d839700621bc435286cb059a0e541c7870d002e12d425590db052a0a6c1d880c102c5005e0058185072e18ec38686cb00621c740d48123281e0b3400b817f0986059c23c841a802f18ec0058185072e00c43a582cd02d60e3c1ca870d0d961c740d4813f0d4a09ec25680fd0056098c1be8017040601942a0810e802f005c08783c507764bdc3c1822a835318ec166870d02fa069e0a2829b04b500c60b58030830b13440c241638b4a1fc203fc16300fe111c5d64185a81e2f020c0c1811dba15047cc41818a7e1534773416b8c7647dc005416785220a6c2f84163889a01fa0abcda904fa0a046d041538efe28fc65b41518c361ef20a7c20f03dd048638493de822f17f466240618c160182084c5fb0b0d03e62fb948681eb14c44fa40d58b820612061c20d036d02de0238b20816714d449240ad8c0e0bf2055c3b101e9023e311859a811b1aac4e740878daa278a03fcbeb08862f2a037c50713f9002e977800b0dea1bdc13c4019971a2d3c28f8b788017002c31d8019240a00c61318e608017134404384d10e96006402b800a805703041ed400b805600640a0800b0de21b2c018871b0e3a1c34a03800f02f203f425684b501f20e541cb838f07720304037923d07b616541be807f015a0c346f5407f821e07141d64031803200c402bc397238d00c6015801902821bc438d871d072a135425884a90032015c018826304be01fa02bc70d1ff20f8434b859100ae4aec8a5407f8966028425781bf001a023405a854d037101c656b84f915b500ae31d920500331344043807f00e244e4015800b280e0df426a86cb29761a9482885f30c2605140ae895702be055c0618c39072a0e3c05983330032388415e8e5c805700ac043c00b280e2f02015c00b280e01c40a286cb2976414430985e10bb2045c0c78c39055600aa03fc00b0c764c5c0a240718016501c12b807100fe030c0ab815d02be18ec98b81170de21ba4005837d0ebe09b4141871d11ae098c7109407049e023c17a81f280ff01c431d93170bba1bc4374800b280e01fc02480fd096e12b407c89910d2e095c3af826d0e3a235c96782f113de069c110407f80e2063c03f863b262e045c37886e90306002ca03837d030214dc3af826d05061c7446b84af0962143426282631c42093c153808f229a043c931809f0aa2164440e8091038a492a03fc00b280e01fc5e04085919e26244ee8501137101fe03889570e3a002c038863b262e0584a0388d70de21ba41318e21061a07ca038c00b0289015e85a932302a5003e0bb84b302f9002e09f812709a2002c0a8800f02d218ec8ae8bc10e4a135436594bb20a217642f0802b275a30e4154402b849e38a2005c4d1024e003c977800b02ce053c25a813f178209940428c97008a09ac2a08b4e801704f409f92ef01aa1b2c26a800f1782414461c82630015003e268800f02d200ac9278256805718ec007816302a201fc0b4816b008e046c090813f024e0494009915d0c761ba4141826d0ebe1c7438686dd09aa1bc4023837d00561a5423c84ab133a409402b82f50159015e05b80a100ae4eb411a914d00da07dc0f081ab021206ec1ef8345016a0eb4333863d076606b202bc63b05060df408782a10ccd00ae31d84c30d2e00ac4e582f1280a0ccc12985f1054a18e2015c0b7014200b417481a9034e068c1f783bd07b6484c04681fd0c76098c08780571cba32c4a2b400f827a049c26886cb0dd2003a00bcd431b2e10dc3cb400f827e4bbc37880d509aa003c2ee816501420dbc0b6800d0c76048c00b86950956456c046802b0672012c03681e3133900ae12b863b077209b413d802b0063076c043402b806206fc05a83ad0cce18f41dd83c5061a01c200bc16506de05b49be84c3002e004c0368697060e0fac01583b506560b7c3af8283044242d453d402b805609b464683b715ce088200bd37d098601b41e18306801f003c25884b702fd003e37484d50de24bbc090813f024a0354007804902ce12b4009806d035e1c3c9f1801712a202ac1968303044106be31d826d01561c345e040ab824a168c183400f89aa1bc486d800d0c761264050817f037e) (ReplayFast.packedGroup 6 0x1be432b821f0076039ca4a8051186e0fd40bb804309920c9421a43f587ea231a021c04f0086130226dc6931fca17b42ed82712395135647188af070224d2266c4b3098113260fd8c5886470c9419140439892010a260c8c7006a491c83a8c9d10261302261c5770afa49fc1c894f08983121486744bf918e0f4434887030ada1d642b384b78a5209d225ac3870256017c02e835886df1a14349812b06de3f82259d29918a10806a8f91fb1009010e64e810718ed0106021804118f507ee10081fb1949118602d8460896313e450844ad9976310450c43ff846a0b2a11bc713046e19442f840e58c9603921fac3f507fe33da255c6af22724502005c00b000904f6054813c851718a414544a9897e1256a39848c8867402c3db442f88de1252203c46f097d0dde3c9837688072cdc5ae850316cd0d161308825068a52d21fec5431d710dde1bb81071b850a6e1fe829b1f2610047bb43fd88060ff2202c433085e368a1fec3fd080a3dfa14dc3ff080e3dea08fc5bb1969006608f801880ff01fc14d437586ea098c5c444a39ec6127c745406780d2019a24ec6c10f59126e81185cb192501863ab862d00c1123e09c831889171aa48a941a9874206a4a3d448992f24f1a241c6ef16fd11e61d3906c88a3126c2518e8885fb11a417e44498892295a227c2b514b5112e225851f0a3a2d2a225d453169911265a383a315a5111636286c2886f1aa48ca442b8c062832214c635265909362fd82b5044a0932213c39f15a9043e2b9810e83d308d40f442b79606306461a417f82fe0adc0be44238222038220dc9850df110261cf8ada85930cfc16443f98d4e1be21fbcf5d1eb6127474343efa862212a1f3c69d0bee186c290866487b31a6c34c8b2686d31a2437e42e785ce274c1b486cd1fc10f3e286839b20d90f2e31a83318bf20cc2047c3e5011d0d263428348878f1a7463e411787a2045a0e0c9d3038108de11b9370878b18c41609358878704345c44031874200c442343bd8d3a4cea1ddc17d062205e21d9c5ef03550a5e2b8869f052d0d8e34a8362875b00b41f643a5961e2e341d08a60872f177c2f3865a87271a2437d43858d021f421bbc7931bed0dd61318b5508822d0a1b4c6a9248a0b9c1b1c9a506f50d7e27484f4869319fc3498691123902f68b880bd08c10d1e9b38cf3068b087437f433b96ea2c2c1c08ab085330a645b3428d851a262a19cc5df0bce197a19bc333132e0ccc282895c85431b3415043338a0e14244a1432d8bc217a432f426b84d62ddc28a8b588657289c58f8a3c862f39042428e3c84ff0c3418b854d0a92366413f8eb0863351e4973430d899a0c3475b431798ea13342a58f2304fe36ca186c5491d710c1e37386db0d2d0796238862a80ff01fc0f243038d920da2164c1eb06650a86355922e84bf2ea476d85491dc10966066825883d307a4155418d98022e2a044cb8516be0f5459e400f8112003c0c68b79014302845af418d84be022400782a124de3ec4a1b85f30c162db45bc8b8d170a285c59e8b890d7a1c242348571081e186c43b9113044a21e453090e3031a2b744a28ab4854349bc15088d3113217cc16442fd8c363f4c27242c996da2de45878b8d170a285c59e8b89081e15c41138876801f26cc044825f24de0b241508899001d0bd61a7919b1ffa449a007cb6d161e2e345c48b8516be2cf450b84650d7a186c34f83d505ca2ad417a90310e560e6c00783a10a1a409c53081e7138d0bd634f85710e1621f443d90e921823db416e85ad27a22b72172c5710e160b6c9bc8fbc85931abc08ec47109210226a58825f0112047458682c389f62c1208ec11d05850b1e5a384ff16d10b0e16182c589f614145ae42c396760afe27c8b36823b04745c182a589f62d1a08ecfb10c1650dc937818d023a080e5b584fb1671047610181d5044e0a9415f8ab3023a2aea15fc4fb18422dfa152c4fb16f5080e59f8a0d155630845a1411d881e080a044c089163204745a39221053b14145b4411d8542288455f837f023a08165b48505168d04767d8860b04090226150829d01122ce491082a481131ac43ab86ab0e4e17cc2ec926f0a2e04745828b15299221f440d922d01121b241988b06823b1ac43ab82050d561c9c2ef926f2442049c27a811d08c60afc2828b6516c22d2430d94c90ae250fa15fc4590d7a1c1c5a18b37167e532413184c70d3e15c443d835f1d4d0a962828b5a853b0a9446985df024e4b9c14e42a5854222644698205126e0a9415ecaaf0a0a2aaa152c37f0549081622c8204854b28442828a0c85431a94a83429f85be0d3c8cd86cd28490a76584850516090a6e03f8c30853328441c18b0885230d5c45042838d021a1c37c426da55e095e9288074841b192412b4205841a152c2a68f5e806700cc01f82050b6d09ae28c851716950996117802e84bf007412dc127028d08867ca8ee30a923b72051c0a30441095e3278253819a18ba0a4c125029108ae559838514290886773854b1f35083676485491d8d080e2b885f510ed028e29e85411dc5007600e80a283fb2e2c58783811569071632481c483e7177c2f3866083df07bc2838509176507be5e88505181507965e9844117e9078e463842b084a30fa0f0c87d21d2076ea308fbc838b193c2f841bb9f1e3e742cc8f2a803b109c00e41b9918e))) (q (q (ReplayFast.packedGroup 6 0xb6c34e838123763e2212cc6050e3104c6357813084a71af4889851d08d23efa11bc61d107d015e08d8056846708cc13240a982f205ec1db80a884272c341c18a14841b1814215420b88122c32100c6d7079507ee8ad888483ef14b442b86950db203f41d89447133a079c19e41ef95a653ec58240d78b5e035a0f4c5f90c0e28720f1c5ad1051073e1fb845109450396360808e8023004407241c5802208da0dcc011084506de00882a0835f004418340d9802203620d4c01104a5062e00881c48313004492f416d802208320b3c01102cd038600880e082ab0044a85414b80223f1a0a0c0110cd104fe00893468103004404040e38022038a09dc011235d04ce00892448257004490b40f78022214a073c0110be1036e008869681a717842f4865a819b297c1d18ada805b009c016841710c902fe4318a8a816f182432f40938d3a1a645604089972e299c9838b9080f31f3c9a540698d060da2032c2ad07620b4202bc51d05f9014631481a8809f0d7c43440438d420b92020c63503d100ee302888c806b1b04406401381a626d2008c5eb0d22176c0088041002600ec2b1803511a64bf440c403b806a176ca5d804f0076004c02080110d0a1a4418e814b18fe05549be403b802204ec18e899a806b010c009c0350d2219fc46383d1091a014401d804100b6117c3ab8012806b1a4433f88c707a2123402880410bb6004c01a872680a300ec020859f009a0124008868b0aba0d24028403b8082231c1e886910bb619fc24694bb00260044348867f118e0f4424680410b3e0134024803b0ab6014201dc8c707a20104348867f091a00ec4a184251a0d014633c80508083013c09980410bb6234c00e404f83220042020c041008701c4008831d00f1010600888c707a21a4433f8035008244942b2848d026611643ab8bc08083004401a80d10d0a19fc45486fd2a3e062a01ac68b069200d40f18b37007702dc463403582820042009c8c70aee0cdc0db4011863a010463880130022176c4698206802717ac34884d70069004618e804100e200440098fd90f5207d40e79165299a0b52009c013008201c42f586910ea61554277805701b5004e18e804100e2010c02080110076051418e88c70aee004c948890480771374342867f04c20a2400d93888023013c020801100e20c740fa803b0eae073a01dc04100e2004401d831d1fb22ffc027c04100e2004418e804383ea176ca5d81ce80770044020803b118e01c42bb831d03ea010c0f18089166e04cc27c8b3a808701c418e813f20fa2f043a580db0a72015a01dc5db0bc600ec32f8011297621ac18e81ef01ce301201dc011008201c42f185db0de2198493a831d09bd004602084d70bd61a4400880358eb2155401a4011808200442ed94bb09ae154c2f58691006b13bc13a40118ad614bc09586850cfe1bec05f8011027e013a008c0db1946231c2f185db0cc2010426b812b10d60f440a2816d0af215ec03883f30d0a19fc37d8c37017e15ac00894bb0a7600d42f686930076010c03481f706aa026405a83990046040c1bd8327189d010e0a280410ad61a1433f812b0df602fc26b85e30bb61984435816d0076471c2bc898d01264f3c0c480f7008605cc872806518bd00ee1c58b01012e00ec0b981711316220c066416d918e15dc4c9895907aa2792095c5e30bb61984a5d804109ae49ec099827480e3134c03840e7918e15dc0d74057889631aa027c5ed0bb609cc46383d10aee12b2020c04100ae2f6c100804e817b2c3c50b83831715015e020804f00ae02f4a668461002502fe46383d10d0a1a4434585770cfe085c182820a817b26f405e8337039d02f64de88c70aee06dc0e7405780ae31442a58c6880af013c0208147028a02fc2ed8bd90eae19fc8b391f30d0a0d1462c83c30d0a178c34885ed0d1619fc05e805706a20c8c15540bfa0fa26f45e0404fa4fa013a05bc48518d1013e02089bd118e15dc04440438bda1a4c1c3831106f500460088c9b017e3242020c0b717b612fc402821900be195c33f86850dfa1d6402185ed0d26176c479812b00820dcc17c814c808302dc5ed84bf100a084c0fb853b009e4a0c020837907ea133205bc043097e178c2f680e70eba05b4069821b05a606e40b2865d016e0ac20dcc0e7097e010c34888c707a21c0c2ac928306f219e4028801282db039c37987590966231c1e880430a7615dc2bc857d02da053412c81fb069e0e44182926506e243ec4d788c7006a013c9418379186e06e492341fb8bda176c68482f882db039c37984bf0ab21d6425980430a76231c01a85790afa0dcc027928306f230dc0dc867902da4a9c9328c55099631a20b6c043027e317409284da81cf17b425f86850cfe1be432b85db01ce05342618273043e15dc2bc913508ae00ec027949507ea30dc2b48bd90966010c29d85e304b20e641ab834f052230e4891852f02da130406d81fb0efe333a12cc36f0969039e25f86850cfe1be42bb8579226a115c32b85db008615a42f185ed04b204fc138927f254e0a44891852f0d26036c65394af019b1dfc62f4051918e15dc4a3898307aa269a021c4bf0cfe1a1402186fd0d2217ac2ac84f70eb2231c1e8870304e9010e0a2804306aa0d5c25f814707220d2a021c145097e010c3ae87ee808712fc0668d090d2214ec34286930cfe) (ReplayFast.packedGroup 6 0xfd419b89dc80a7102402988c91182261a029c40900a60f141fb91ff13710f165af83f5130d014e199853b11fe011c026804923fe27343b1899f064a40e435e887d10f6422c40583c5008e01340248325133e012c6dc86dd0de21bd42d483cb13820f5480f84a51ea211ac02944098a0e0fdc1fec50b129d0fde48983f5808e01240c8947c87bb140c4a0437192ce23044b541f583ea0dc21eac04b008e16646cf84311e490f2e02680471f1a36f42188f96877f1b244514383935a14c44e243718e9624f20fac75903ea527c47f8269123614643ab88891236007c02f81cb00ba016c025804700920b544968383088e319c15a82a7077e0ec41ac4269a93e007c010839529460dc413486b6878b127c2a48f8283eb23fc026804903ea131425d891b120a131c48543c3935a131c4c941f5808e013448d89050a3213e46dc8913118207d21c1c04d008e0d261a48f42822f133c08b435d809a012c31693348693369c2188f4686770b345e18e2884e31d3415742199e8e14f47a241fd8a8e0ff20d7c1251f91066e0008b0880eb07f429d819b08b201d41c181af129a2d9a0d7c3830a0a2d120cdc19b070614ec5a283f506fa472c09392e70bde06bca0c809708b506be1c191cb126a52340b5419ba99e01d61c194a1078614ec2708b570a320f54093819b0ebe3aac7cc835d0a663dac0b9817502c23a846db8edd069201d405c83b90f3a09ec3c392ae8337472c1c183c307ba0df438883f7035e431c0cd41af8bce17bc30683c5058209c432f82190b7e479c0d7419b87060f2ca0794a116ae1464313833b289221f4400924307c622440cd43f787ba51d21fac50516cd0f76238853b040d0f5622083cb87062d121e1c383162d0e8630e840d088610ea1c1cbb70a1207f60fe837d04b7064412d4379957a0c6c27e81fc86e71f7c43e867286e349bc1ee40fb8d5e0e3c7e493050d1205cc23784a8810f1b6484281eb1f4e18d4914823907d6021c4f080fb16450dbe8978e2886d318eca68434ba13e0fc21a4c313076a0d241a5435f82224b921a5c10323850d263c687990a72138403a434788962e0c28d8b76864b22f46c6431d87160c9218dc31b157a0c741a38aae831b063442143478a162aaa192c125241d0c76a628ab306362af42818aaa86371d6419284d7063a2afc383875b1576527c50085fb0d5e1c540c89065213644e42b4856d06fa0c6c2f08ab7155614342968aa90ae22ac455682270ffa46a455c839b07420e7c3648a47153a0d1c9b44325864a0d163ac90a4864b2abc55984ff15550c8e931939e863b1d3c7ee431b871e0e1c55e43078a5a134c3ae856885fb134c3ae82f9832227c217bc4d30d9614b425e42e58d8e41ba16bc12f03a10b4603894d2859318dc3a2421f892e13c2036c06d043e526a125c52b0ad1063626980048273181412c933d0495045e024910680c7018c5af85350181018e3a586a500c641ea050c1390911027e29682d117ce14cc29b850d06b6063416b8b4f17122e1404f875f171614045af84d10d520004167914303fa16b408b409f8ae210440508a1728ca0b2443e8ab5013e418a164c6a105b617d42b882270fe60dfca1a946503660b94831907f15ba1f2417b839b170e03f416442d78a5a50a20c6cb7905ae528c0c6409f8736027c94f418d971200040c642d797120be455a82d70143527c05042d797ce0d6c0fe875f05ae4a7c1d28b8b260e1a742fb94ed170d0b5e16d805129be173c43e887b10f2206c44d8be9152a0bf460382cf0b5a0b5a17ec4670d4624e408786bf185a4c1c57f42f9956a2f9c16d8b4f142e1044113837f0bf60b9417c84d108de1a9c8a187c115ba4c1c21942f996be016423386a3121e2e1a172c35b14c20e940188847211e19b216bcbc9185e0b4e2fc939c85a314b429b8b8c855b16e4879926324150a5e0be817901fa0ee20fbc4d3032207da0f1c477124640ea074cb3901d22b4ca668b430c36078c59b949f141a0a5c59f88d124de2c141be9434852f53345a180011556527c50686bd0e0e0a5c59e851720e621ec3f98445160a11a414fc2a116750a5ea668b4300022aaca4f8a0d113a1d6426b838f160a0e7c3ee41e395a61a9423281e3167a2274445916706fa0e3c59f8a0d052e2c120f1c46515a653345a186bd0e0e145c839887d10f6422c4059061026e0f8c0f18aab072a0a7c59f85710d3e430416b82dd06362c14820812527862f945a0920f0bd21b24a7985aa853f1c1c35e84650a2e53345a1907310f6202c09b83e303c6528c55541e395a61a8c3619187167e45245a040e99672419c07494cd168503a658286cd0d4a03a459b949f00022834555837f05b60a7c59e875909ae222ca6b86f9167e0cfc0f1429f80022aac16d949f141a0dfc113861b0d7a145c839803110fa21e43f98a571f822cfc1b3930702362d042b9946508164b9c8348b3a81d32c1436686bd0e0e119407483a114ae0a7c59e851720e6131c43d880b026e0f8c7d38b35093a2d0214fc6a5113a1d64445916706fa0e5459f8091141a2aac2b8869f0eed03a636686a501d22cf444e87591116459c1ca8b3f141a00ac55540e98d4a1af428b94df10f621e44058fc120c203a48b3829f141a0e54156429f8d4a459c9378a0d053e0ab69158aaa8543522c2f088d684cb1d4c297918e84c3)) (q (ReplayFast.packedGroup 6 0x8630d80de803f39f4790849f1e51006e2fa94848007006c010890b0a5a011c001801b003e013402484bb0ac205e2010c01b008a00844828529122613fc47c40458092007c0238179008a23fc290801b000615842b2804d00923e6c7518f8e806b4c640a240218036008447c89350a06531448940218036135c3ac8020803f00d400f80851269007e025801f0a1a011408d8269293e22bc4448053024a238a029c04d05b60dfc113836506ce22ac847888120fe42744938fa71195012e4828035123613e40938912803f00d448d801f120a141447c401f806a246c02b8935003e244c27d88f8803f007c134805f293e072c001805b213204c432a902c806b00d449a804b00a6244a025c3f5006a24d40258525022d012e01a89350a1a000c2ac855b0aa6012c02e892d0bee011430d88af0d3a242c35e8665024a135202ec045000610f402e804d00be0c1c44888ff11f2242c493850b081a1af404789050b5a25b4a5b87008097000c2a98035126a23e4281850b122648844824035806a000a022c93d008a1d4c3a8805b08be000a022c01b127a0b9405c403580b6533422e4021809a012c010805f29760abc83884ab0bb2462c141401b810a24d4001805b299a117a001c003003600d449a88f9009a011c281891311fe14a40224035808e361402694910e4a44e44579013111224840d98f051e1210c447f401b800600d4496801b010a44e449a401b9236006c02b89348037248402d801b003e017c39282d51112073403d88af072a0264124407b911206cc03d8f08817324b405c80051fb902e602680490a564caa01ec38f113900d647f8107006a000c01e830b297624d201ec04d000600d40238d85017200f414288aa820f00d400181071dd600f40238d85009a02e4142804502760644a1c8125115618c4185865b0b5a238c49e839f1216232c3fa835d124d04ee29c88ab024e077c9738260820f011c02680450a5a011c02680450a661a3448d40b99ed610c47b340358006013402380350a1a0114988897f017225bc289851706e102e6286931112fe0bf44b3851d07ea25aa01ac04d1122000c01a90f5076e23fc01e8927119607644554035806a24f201ec0471b0a01340258f2108623c9a01ac39b000601340258047112200d40228f8f1e563e6408389770b3221f40dd90e90b7e25cc01e897b0d3217f42c18425128100f615789411eda258a01ac04d11221ca41cd810710fa200409d8035299a257401e81f5132d00d609d94cd12f60bf409d804d112253344d8895d13d6121c1cd810710fa422ca878863203e10fc0ff85290a76000c0268047032244fc05c89c909fe265c26b803482770134448839b020e21ec4058003010a14a40c882fd009a22442b684c509ae0a3409d83dd12d504ee09d89830a162ce2146c9c10a06255209dc627093a0f941298986820f41fc8318976810b246c02bc50911f1000e02b8003020e021402687150ebe2244286891b124e24f483f887d100204ec29988ff1216217447c42618666246a09dc539022f232448985011209021600185350ea2000c39f810700ae017402f811702760c4c1ac808513b213f44e240858e2a0004042413b8006015c083873f0ea214dc08b86eb067e1cdc02d8049054e271446a9003051a04ec45d826111d50a9e36782a709fa2752153c90b0ae6016c02486c108d213f44ec88d90bee400c146813b117e0f1c4774117988a232c0258049062a23fc08b89b9088e2712083c10705c624b402b891b0e960c0c47f805b00be187449e8325066e0b5447c85f9081a222411382a718ce22aca378cd307dd0a9e0258047077e0a9c493839b1f6d0cde3529166864b23e447182a109f6244a181c05700f50b8e083805700062774181853505c50c0e02b875e83eb23244d889dd009613ec4e4812712f64b9c42e830313d5041e02b80030a1a01343ab89dd0ea222444fb89eb20fe21f4400803d132e23244d8895d10ba25ea01ec9f7009a22444f589dd0a1a00f44d884f90a66272201ed07f10f6202c263849d12f500d601e92470206042c01a405780061d6449a80530a52244a029c50311f100d6026804700923a746c584311d2d000e01a875311fe00d40fa804d0092000c02980570a2a041c25d899f129a0cda083c0530a2a4c44192838280af00d400181f500a6015c1e18447020e0c9600285311225041e0268f83008e36d40248325097636e4083849f133e520c0938ea8878701740268047138a14c44a684df078636e202bc7510069014e4dc89dd129a0ff45af40038006144448d4003806a1b3c0fa804d008e246c02980571b720f1422380031f0613e4378898f07aa0f2a1e2d311009a01244d689f30da24ae4280899280af07d401a8053009a012426284bb1215014e48d8047009a0124192849900a6111c00288c31f05014e48d84fd262227ca01ac1f500a600d402b811789fa246a02bc04d0092015c995890a80af014c47f893d0a3610440238049078900d647f8411008e01244fb8035022e0fdc4d8875d13e6064402b817887ef0134024932a822f265c27c89dc806b23fc4fb8117006a23244d8403593ba27dc28f8411009a40e42348879102e139408d925d07361d7c01a889113d5045e28f8411008e012408b89b1078b40e42348879102e0644a3184e480a707d402989c923fe) (ReplayFast.packedGroup 6 0x148452c410b81f603f452c851f238a297a07dd06314b1034e240848f00fd032e1ab891e81932b745c68a61170e2d3c2508b6c817307ac1ac8fa7046a08e417589ca815f0a845bc408f824a03ea040c6c9086d01f63a5913880f7119442e83e5098e1ffa009c14f052a524c0d29227002501a608a867c8027183413b4007800e135c354875d00260462022c10b2161004e542911c800f001c03e8b370026140c5ae889105fa0fb4215934c800f001c009c07d299a2d9a003c2fd00fa2cdc2818b5d0926001c009843d16d22d245ad8b63081a1484072401380fa2cdc2818b5d0eba01a4009800700fa2cdc2818b5d09261d741cb866300f60e1438084f509ba04bc0c1804480f71d740408662808b0ee40a98f6e802701f459b850316ba1d7403d808f072e198c0228012811f01ec03e8b370a062d743ae806880f701f459b850316ba1d7422b80df011e170c03d930b2751023e22b80df0eba004a034c5c3032614a42b5404586a6049c3ae84f5050601a414440078b5a1d740038663008a020610d839700fa2cdc2818b5d010213d4340868708fa0c541ed80cb192d0206281812716b901162d6875d00fa2cdc2818b5d00270e149d440078b5a01f459b850316ba1d7422b808109ba154c05c81ff00260e141c9804509de001c10a83b28027115c05c855300260c0a040c07d166e140c5ae85ad0eba0a0c9d4407da99a12043ae8425032201f42e1807b096e15aa03ec425090201f43ae86630aa65134a6680af019101f63ae842503220b9426e94cd18e60bf40b58183011e115c2a980130ca6193400383930352020406986cd0dc20cd41d3807c81a705fc1dc81250289023e21284dd030605ac3ae8191299a0bf42b580d3011e032c0e681ed0fb20fd20f6cfdf03da0eb444841cd8dc24d841cc814c811f109426e81830eba073400383930fb20fd43669126808b1d74331944d008901a63ae85570ac2023c183820f010a01a40ff80d303550a2627a86810d0e0a240a243f5a99a0bf429482e507ea2ce4211850127b22bac5378bbf09422e8a212c75d032210942b4442ba99a12da211c423167110962948481299a09d2211cbab17aa2bbc53984a1179d0fd624084ff0a160fd46078c29151a2f8c2508afa86071374181875d27ba51342778695070a085c4b081ab03fd0fe636383f886df0b341b7441b8732472c72244158c4e0f9412944138a9247520b1cb1502c62e7a207c65102cd0e4e341839288130d6c86241eb876207aa011c3910045101e02f886085eb1b3417a406980d21a0c34483070df5031e31d80c687fb112c5ac43f7a17220e21fac3f516ba142c61143f589fe140c604408f842a023a107c20f011d0fbe0008aaa87d7000459b43dd8c3618745ac43d5a286402c20343cf8a664922158c74b12ae0ae4005822083d718d40f58fa706b20ac41f580a705090e2681783cf0e55093e923810b0206129a11bc6cb2a5507a62698566835f1c242088236831f2da427c8b8c8263104c20a876081f70e3c03f405380a636cc2a68d9880ff01fc3058fb1077d01fe1df80fb071e4f1419b81af075e2f0c46882cd007a051c0b0818f182a116c03f87631e8d03ee1c793c520be03ec0988a6715c62d0c5bf88d1066e1afc20781e917220f7450e40fba78a0efc07d906514be295c3ac84fb14c103ee07d8131873606ba07dd05f278a0efc1c480fb0eb2419207dc6af260a1a2419b88d10262093c1ea80e909a203ec24a84b887ab0f545bc840f15ba024430d86bf20b221f4874881b0c8610941f78b851f7a285a1f7ca0315920f762b88fb887ab186ca3784fb10963ecca6f90590a322bc21e5c44d00410f1e31d82cd1c520f162278a10878717d42b88709081e4d6ca3743bf877e0b1459b43bf807a2d7a1c1c4470d76146490d40b78b7e02da1b3c3830e960d9a1c1cb170706142458743838ea60d9a08cc11909210dc627d84ff16bd0d9ea4e90950a6a2c3c27d8b0c827711942b986c11011009e576851915d1008e0138023012a04ea1b2c0e917950d8e0428142869b144c28f8ba486130d340e1830886c303a45a3435d8a6a420a0dec1bd2335041e35582e1020e2f92187c8910d9216f4355830f0df612bc3d48fd906ae257a1acc0fd275d071e2e081c723c50ae63a582b886833094a37433f8c525392199c37f0061021e16e83608007000c043406d800601b20fbc00303ed0b5e00182d68143000c05041e38006078a119c003046500b6001802c8027000c0094325800622a218ac00308350c2e0018362809f000c027429180060a42007c003001d060e001818282d7000c0b541d180060742144c0030511070600181c08327000c0c943078006239a181c00315f10b8e001892285ab000c4f742af80061ad2153c00313d9072600181c8851b000c4f3428580062782134c00313bd098600189da8493000c4eb408d80060232055c003015507fe00189c683fb000c4e141f5800626fa0efc0031375073600189b48377000c46d4199800626ca09dc003135104c600189a0822f000c4ce41078006266206fc003131502e60018984811f000c4c04085800620ea03dc00312f9017e001897880bb000c4ba405b800625c202bc00312d100be001802e80a7152c2a48d96809b06647a2404b83323d1a024ce770a9e3a82023cebb03fa3ada022c3850681)))) (q (q (q (ReplayFast.packedGroup 6 0x2c340938b0525a61414584408f866e0a841c79067024a4f144588b7f15b603342418b3b0c361afc1a0401b866e006c044808f013e0a848338a15033a2b6a04fc089066e282c586819d02322b32047c01b0112145c04782891619023e01e82a10031022601e80af161d006e01e801b01822c3a00dc01b058501fe07e8b1c803713841c7812500fd000e19b808f0112027c001801b14160a841c78125142a01fe27c807e8037023c04480030262419c00d94cd1629006e0478089000604c4833803d013e143408f8119161a186c0308b130036295411282b507862c1208cd0670c02503c09394cd16162c1c58a8277088e2c4c0109353023104c6286811f013e04c40ce8acd05422b6a0cec19d053e2c120cec6bf05b2180435087070d4a0674586940f299a2c2c58a850529920bfc584419d866e0a841c78125278a22c45bf8483079504c6286811f013e067409884fb160a50b452b419d89c22b341c7812500fe13fc56941318c5208940d986010ae21c1c16c86bf07461ccc27c887d10f62204874842d104e1f2c3618bdd23563ef41e0832108da10041eb87e70262075c0ce411f96220a841c7812516f601fc27f8b3e815b1fcca13401b817214e2001c08f0112027c286833700062864506801b299a287200dc5ff0ae20cdc22680ad143641fc81a801a815b186c38383370d9202b443e811f045227e431a8331141d047e19b8827081a283a056d4c9213a0cfc5098a05017227e2001c2db011e0224286822706fe000c59f94cd1722186ca27805115be298c0568b8f01722d44100950116dd02b6383857320fe21f49c38b5080070dfc16d808f0a1a1a840d9800324821f1417d40618d76240478c9072800718042b8837f044e0d6c0478707002e0d845a0940f00c21fcc59d8b35168641a408581af0c4e088c1cd884b03de000c449401783661a841bf822705b6005c30d8629023e06cc30090e90f7246ac7de911b17ae0f4c10482bb0f8616d200bc6010ae20dfc11382db0e0e02b441f81b30c021a8417d87db0f92108400b40ad836615c43838823015a3ef209bc1b30d4215c41bf82db0c4e50ac08fc7c905f5027e2868337007a285c5c280c1161e1fcc08f8b8700c2027c5c494c716d9047e01e833703ba285a060c03d05420e3c09280c100fd022609b940f01122344586811f160904de044860f011e143419b803d0a720a8409394cd161e2c545058b0b160e17eca6484470d7a21f443d80211036202c15a948714aa16b465a9145071a2c4c42c83e5081604dc9738b08823f00f446884fb161d022601e808909c214e4044811f007a0cdc50b816389f6283208fc08905b6023c19b82f306fe047c466850d007a01440b18b87040b13e45b1416380c2016404f84f914b5047e1bf86cb0a1a1a942cb85730c42047c26883d501fa0c5483f8ad5287e2b4a08fc22705b6183c28694bb0d7615cc3ab907f10f624e45b28b490bf60482044c089023e503c59d411f86c2022616d808f0a1a0cdc179803d299a022450b8a15143a1134a07926f1426283c1be950f00a2286c4fc8635127d0226179808f05b60dfc08f835b0afe143401e8b7f281e2dcc5aa837528a2543c028808902c5047e30382270c1e14343528337007a04ec102940f04c60abc08f803d060e2db4a878b86860f1034383830710fa4e9c2828b62860f532483f8b70855f00f45a782a58a0a2d22102c03d058a2de209dc2270c1e1a9419b831500a204ec56d8a5f055e2df42b9907f10fa23f45a6413b866e00f4a07812704c64b9c2f38419082e24fc09d8ad515b2543c570413b850a0552047c50d066e0bcc510808f02762344a668b19173e1c2c113818f1706503c0938b7716b24b9c5a387fd0bce0cd20c7c03d054a2e3209dcb6902762e0c01e818e82771a8c047860f007a2e3428686a5066e0bcc150940f16322ddc5ac870b05b6131c09d8b9b023f1b242dd811f228a40b4191904e811f00f45c6820509020c1c150808e860f00f4a668b9f066e28845ca8b19068a0c1c2378538860f0cdc51094cd173e2c641a28b83044e1c2c30085710d4a076c5ac83dd060d0d16113870b0c0215c4352812708e20f7497381db28810cd649f8b9a862b0e7c95e8fc3103d0c1e208877486071abc217836083b71fb40ed42ff8ae221ec42d81e08507282c08cc2b514a900f63ac803d0d8e52ec2ec852f0e85042e3138282807b222c352803d09ae046201ec03d05fe0b1c3ac810b01d10bfe17f803d09c2222c3ac82c706060efc5578b6116120cdca668a1116ca1fcca7d9427078e2b5c0fb8b5a860713fc01ec759214a2e0c01e875929220c6c1a28b0d169a0d1419b888b0eb22dec50a810b0fe640e45b542ff8eb2524217cc2cd090638a2010c6bd0a420082157c0b9194108065c7820116a10a5606e817c851b52648f94289a81e2c2a10ac2151be100de1a48405006d0a0e11384110e0e48ac33b908f10f221d213bd4dd255a2402139c057051908562428df6841f398c2428e4e83c71b2c0f141ed82464e420f5cb7f00022aca0e6c5e901863b7c13941a9a2f606aa0d2c3c516c9064e15784f283071b242d440db8d560bfc06d404b80963aea090c12110fa41fa0bfc44d18d9053e20c802e8217134c17c40fb94d603ec52886bf205e189c52c40fb81f6042c28c8a588217298407d810b14ba) (ReplayFast.packedGroup 6 0x153c3bd8d54817317bc2f08167052605da057c21b00ce1c44178818908fa08cc01782390595027e3ae809f00ce116a056c003033201d204fc6f52822037c068875d0ea21bd4007408f869e0e448d14089879a11fc0a7407d80062e2a031c003170101861308a5e80b30b6c382887b10f243043b285c880a3000c14c404b8006106a023c00316e900f6001820680632ce451189fb1452281c2508a2e802f000c3af836e8007011c0188017000600f4557949716c900f6a6688cd16e5005e0238031002e00f40258001009b2d741b88b368097000c55888cd155d011e023804b002e141459d404b802e00f45bc4047808e00f42408370808f00f427c8b3c8087011c0258545009900c600b803d00622de40478b3d072a22645c4800106e100c600180170062010c55984f9155d010e0188499002e52443a582c506c100c60018017006207aca548ab2806300c402880610085014600091d929521d2c5cf40318932027a00bd40f0006018c018801700a21ca4558800100b100c600b94cd281e2dca00bc063093203a403180510a2e1af4056907310fa206c4008089088e005c09383370a0a0c7c835922d2a1e0f8c2d680af0002006418c837d00fa0c5401840af878a10a45b140ad80a2022424c806301d2110431381270a2e533481c85052a1e21f45cb880124860f8c5b2847118b64b9c2f38417265a1bc48bb4017a99a138400b80630112189c09382a1066e1af40288517093241cc43e8801103603a4921885d0a0a41ac91683e3162616b436483310852179c97383c48113018c09382a1066e5334028808900320c64973837d08162c1c28b80ad14660c5457940ad8a2e109c1b985cf0c36519450740898932018c07482a500a101f6001833714010146a07833700c61ca401e94cd17ce01f4047828d23e602241b2850d0bb2177c94f94750e621a1c43e80ad147a28dc51880512a1e0cc451d40ad811e0a34286803d281e533403e80630e52022494f8be70e6221f41b294a30e0e089c5a78b89170a10348e8408f807a000c55a407d807a0a845874063807a01f4047894d00c5023e01e807d1719022619b8395051a528c16f82f480fb01f40218395281e049c1b08319053901f64a680030a6a0a3415e40718432152429f8f4c80c31d2c001803d299a524422c82b115750146195817f1446111c515404380062afa018c003153900ae34486e51ff5006e08980e08033055417582e903a1002e11287b9083a0932001c0030016006c00186c70e961a9400c8343073641941c7800b04e20cdc01e8459056228740158b148033000c005801b00321a943a586c7066e00f4a66834308b20e6c158802b1439006e352874b007a5334021945480330064001800b00a21d2c00d80311c51014601e82a1299a2c54021c459056100c619b8b0d034e22c4241401b866e006c58681a711620b3200dc33705425334582836705990066001874b00160064102909f00360ebc58240198e120064001874b00362cdc59f8b050d46119c1c781a7116246cc52b8b4301ae2b4a00dc4e10016023c27f83be803301f4001400b807a0cdc50b80030e961b1c35294cd057244e41a18b89071e002c5c2839b0fba2c3a00bcb7f05422c52001c003007a005c00c8b8d1706049c5a392d30539006600b801b00060cdc0188019142a049c50692d30a0a284200cc003003247fc001801b002e00c41bf80190086533416d82f316d632cc5bf94c90fe62dec09d80e880875334a07807f16fe513c56d4019802e010ca078b5d0d46006c001803d0032503c1bf8031299a2dfca278adb01fa17ec36582db0d4a014452f80b916fa2d340308383021e2dec2d68463227249bc16886f50979010e001801b002e00c4021805996b614141b040438d7a006c00180170062145c19982f3299a0164a2c804280b30cdc02c850501d101662b9857114b62d8402c8b6280875334001801b002e00c41b082a50a0a50ac5b2887d299100c616d870b066e00f450b8b79044e503c09394cd06ea116459e8b6d169e2f9c96984f10c0e1af4290840d16be118c68086a32471005e00d8003066e00f40c78089299a005c50b8b8906fe186c0188b8700862db403f943515b9010e01e8337142e53345c485fb044e14740908b4e806300f419b8a17299a2e24179803116da1af428e833314c218d449f80ad170900c601e8337142e53345c485fb06fe01fc94f810b169d005e19b8163031e144c04494cd0036000c1bf8071002e2e5c05794cd16e62d5420884130829005e038801b06fe063c2898089299a000c19b82f30b2e03045b986bd08d200c45338635127e2e4400b804307a20c0a060d4cd015f01fc18a8ae280e3006c1bf82270112063c38580030d4a17ec30d944f015e11bc03f807115aa15c420881db0ee902be27d8360813f13ec074407180fe01c456f4089866e00f404484b1142d022601e84e1003253340c7801b05b60d6c19b82f3044e0dfc044809f0d46119c0578b85169e2e2420885fb121e042c5c38059074902be19b803d09c2006427c809f844e2d845b28b490bf604840288b6300b2296a044c089007a0afc59e408989fe04dc5a44071a4de1a9403891748037006c58c82a1071e04945c180d3058d006e01e801b01122e144688b0e8113006c08f88d100060b0c044408f89f22c22044c089011e)) (q (ReplayFast.packedGroup 6 0x3c205fc0f9109e408c27e80be81d3047c06b812109f21044074848b01c9042636382c91dd6299a076c007003a04941d5804e81c7027c282807c81b72dcc1f28b54812f2e245bf84fb1685025604b809504e5034e2f7943c819f1b1433d4087844e021a05cc63b02b63e62057c52903264ea204ec191024a0e1c0a340798002012a036c129028d015e0cb84d9029a45e404a8056804718340e486ab02d6008c02b8079012e2a4c03681c3275501e60c8814c80af11cc23a807900ad02660e28ab2810f0e7ca09901a80df1d4c269806e80ef19d4338904a80171c1c112861f056a17ec7e2869d268621bc8a781390f721efc40d866f0d7606c4126828b0212190c00592f707ee097202fc39d0bae021a026c5b900bd005600a804d016612040bb404d824a0ea400a82e7009e0132037c191049501a627e8bb08027049c91092d325ce1b740094067824e0062032c8910d521344488405f8c5a1824359941d2982489c9c585a680a7033c900403f8dfe002437c4033976e04ea008c169051d003e37e83250df1003608580b909f602ba004c011001201a41c8814d012e0a42004c0110dea488403486f300de002409381ff004a13cc0a291f127120ce2004c01104c21bd436f801100d2019c03787510c760d3c38886f300ee05cc0ba83b906ee14cc09386ad04f6003c0b680db060a11f42738055081e0f7c006800916be085424b81870f4a083c14d8d0b037e017c1378dfc80130a6c685800d06ee0c3412f8053041200fc3b8907500ca1e143c88597255e02741f98033001203b46f1849f1bbd01de37586df002201a41a787110a66049c35681b9181901be033801102b61bac36f806906aa0d5c1a787110a6a07fc90881410372049c03b86ac80cf01a437a852903ea159c012806726321ab2033c01100d20d3c29486eb0dbe1c440fa940f03721d4c9a4934b21120ee4151947c8027139c1714011802600440c4869503760db41d38067022a058404c81fe80cf004c008818903760e9c03381270d2a4d741c5938508ee11fc193871108e21bd41b6839b08c602cc0a28497027a4b64279850d0a52056c448818b22f6074c069806f10ce3ecc07d406f81c63f1403789fe81c729242838a4a81a703a408f80e30232034c35182d9021d074e13f80c8827b1064273813c83130044388801303120dac0e8c127009d000e0018422839f000c11b4075800601d20e2c00306f106d600182b6817b000c05e41b38006100a0d7c00308110076001801c8353000c0da41a7800609d20cfc00308a906760018246831f000c5da417f800651120bbc003178105a6001912e82cf000c5ef4163800642ea0adc0030ebd05560018b9282a7000c497414f8006287a09dc003168904de00189328263000c572412180062a3208fc003153104760018a688233000c527410b800630ba080c003165903a60018a8281cf000c5cc40e38006294a06fc003162d03660018b5681af000c53e40d380062a6a068c003166503360018ba08183000c5ce40bb80062f8a05cc003184d02de0018398816b000c55e40af80062f42054c003152d027e0018b66810b000c59440118006004c09387110de60e6400881892752027c27a841708320a14033845b067202142e2409f80064ea4093875f0a6a13c2008c003002211f4009839908fe08cc34a812703fe01a40a28267035608441af83bb02f60a8c66c40698dea1bac08e819100790046001847d00260e6423f82330d2a1b7c38881270de614d429484e70ebe062c09f8011265218b40548145013e056c0b080690ff20cf2054c23304ce025c04a802f0356037c8bd40a785d207fa04fc0112835026633e92e30355017e05d820f041202d2027c05f29de013c1bd84170832016e177802e80271bcc02d8013013220f409381ff09e2087c27990830d2a4fa42f783b50351026629a801280ef01dc0bc40138006004c12d875e811306440a3405b824e004c02d853500061d7c2ae814680b71b7c379900509e213cc96980890bbe179c0cf85a51f4a016c04c915b1969026600180130ebe085c0cc80750dea0f8418b91eb00060e6c18881cf16ee2fec5fb88c517f1016e27984192106085c18883b500ce01a405440138026016c1a882d480b7004c37a94110ea21d740074013813e1d743a886f50de6004c02d812f0672101a019cd871cda00cc737406584121fa202dc06721ee192c10d81c5010a044405b805a8027027c38886df0dd61bcc00980e300ca02140a3406588fe0ce427a401380ce027c37980b90c62029c012801328ee0262009c013014e02e431880af0eba1d4438886f500ca43dc328808506c6044407380b789d613b49bd800e80cb4664318809f016e485415481d3042207c40604013814e009405c80670eba1d4438886df0dea0194328808502ce0b049c480130fb20f241e7800e80cb1d4405380af017218c404f86f306724ca405b81d301821a54032816902ea13da060c75d0ea21b7c37586f5028206ac9718115001d029e05780b90c621c44178818908fa022401780e70ca2029c24b82ab1122499205cc0030ea20ee403a81531c7502be033809f0de60cb410d80b9015e08bc1ff40b98006027c379832d21ee044408080850bde17a403a87510e221b7c37586f501c611fc0c480b90772054c11f8f571eb23a94762824101b2) (ReplayFast.packedGroup 6 0x17a411d814901fe53cc035850d0e6221f440d819f0c8619640c785ad26e6000c83584ff017501ae092819125b205e2021c02d01bd0106365810701bd00be06883ab010a005a016c0110736010c0388017076200b40ce80e51c521aac066861b005e281435f925705ba21f440d864301d617342f98091266e16b442f8591038e0df408d810b06d2050a017c61b0bf6190c4258fb324ae04c2016c35b002201c4072804300f201dc270812725de0674755802d238e05bc0ae81751ad23a8476e80b900e6040c3cd849902ce0332016c01100e20394021801706b601e403b812725de067475584e104f600b40ac8db71d4202c4136402d80e20044021801706b6039403c8077024e4bbc270827b005a05cc0ce8edd1b6e3a847558257125500b6038801100860d6c072807900ee049c0f1835b002201c4072804300f201dc0938179005a005c1d892ef0e220acc35580890d0e13bc09680d3005e03fc014813504f100be03580f302220954020802e811344540704077813e018c27f813a80e3010c0088071044e01dc08483b1019a04c430d943510be0df408d808880ef010c00880770199021605f816c80ef01c411385fb00861c2c1cd861b010a018c06c84110a3e5384396807710f20df440b819109ca046c0a340858bf6503c09d804701b2110c01040718086053a02fc191024e14a4121817880870044021800117f9010e1cd80010c3600ec508861b0076142c5064011876e0ed4021801102121d4c39f873d00fa000402f8101020a01c40424105888e0362080c0f5000902161db80c325de3d12038c3b7021213141db80c325de01c202fc00d0d8e00443a9807d029e017c08084f90109017e0848105023a017c098410580a213e4031405f844e17ec143805f01cd010e0218001031a01a460e4043800214d436383b701861aac0c6812701ea07f400293d3092e062402181051669010e977803702ba010c0d68b5e83130f14285947e81db2e0c5868c1315b502b61be80ac802f18ec00b404981da01220c3c89500910136026804880cb0194024402380460122008c63b00210616a678048800f001c024417f8c76073a0b8c30f009105b631d833a82d70ab4024416985fa01220b0c2e50091057e31d948882b74bfc0244157872e01220a6c1f30091050631d8184827f201c024413d8baa012209cc8e10091015602a8048825318ec7c84121a9d6012208fd277009104661538048822b04fc024410f83be0122085c63b2661042631d816881f7163c02440f99dd6012207bc7d9009103c62dc804881d316fc02440e58c76056a06dc5bd0091035e3ae8048819f18b402440cb8c1a0122062c6090091030e31d82cc81670014421406180c202cc08e406180c2001c53040b38a12295a030c06127b6018405981d114bd02ce0068a6b00920474523812500c23eec4fc8fc510ce3ecca138a5d08f6294435f94d914b1018600680490736047407d88790eca0184523845306fa06640d48a5680c304740008a5b0a02018202dc2ed00b50036059800d0ea60072060c07d00c613ec09d400d875e003202cc69d00b101ee28a807a802b064400a409980ea026202bc39100ad01b61c3806c817f1d4c06640a9870e032a04bc2dd019d0126024919d0181020e268922080932dfc02480c1298a020a024c04916c9014e09381e2809303042858b42802b14a400a401f82fe1cca00ac12702f9003600693f3231e09945b68535040500369f986c7231e143405f8015009200341a5801f07ca03947c585ad0b5e131c37c83f90d522d8200fc0bf01b2142459a400d80921b1c164909f001a252400a80bf01524fcc775834b003e2d541f28f8b1e42131c0ec8af6801b012400a80bf27e63bac132834b001a014c06d8f8a801b138427e800c80a700549f98eeb01b64fcc1a58049233e3d9c05f84c7009202a49f986c70e8a0b24775909f04ca0d2c04b8e2900a647dc76a854f1f0d025e363827d01ae3c8402581a505f240a407b40498d8e4bec9f980051dd6099404b4015a13e3bac9f98015000a2e5a00ac0bf0d8e0b24775826501e21aa437c801501f238a200ac0c501e2007c8cf86c70d521be4a6a80bf01520b243a2918f213e030c074827d0502012400a40c3865205c40ab40498186127c6c78e7d02be54e402480252635030e2ec8dbb1e52336406181cd0fd63c2c1228a1a802b1b1c1648745213e035c00a804a803f1b1ca6a86a9017e02a49f982c91dd6427c132870f129206e407481091c5209f400f41098d521be407cd27100a60882078c0bf213e039c2838b62817f099484f80bf170d035e2ec827d05023c846d88cd9039903169f9834a817f4fcc84f83f104ca2d3c1f28e5881534fcc08480050d8e099405482c9213e2a4453c80bf10c6463c28683e5106e425c18f8a70817f16b42d783f9151d02a69f98109000a1b1c3a28617231e1434164909f017e295406b80f1018a03942d685af07f21be405486a90a0e29fa062c447023e293428383811502122c06240f181ae1b1c16493f3021200148c7850d213e1aac37c85ad14ca039622380e50936218a06bc6c70592035c8c740e99d1e3d9a06bc0d709fa14d453b40bf82121b1c16481d1017e111c53b84fd01ad02fe0e893f302120014363918f0a1a0b2484f80e9017e13f453b40bf8a0e02fc2d686f90d52))) (q (q (ReplayFast.packedGroup 6 0x560668005802e01f40138015000a14d44a68029008e002c09480d88053011c263809e804f018c005801709f601f200bc0b3002b01bc005807d003a2534006c505013d002e09d80170016003441e801c801b002c01385f7002e2cf400a800d00662aac34e871910ce3f5c58282db14ae53d427e941507362cec08d835c804f005c0058023830a007200ac00b002a2ce407a8017003900560058023004e1a6400a40278016008c0c28b3b08d24f9c5828705023203e40c38b3f076e2b4c2b885fd14ae2cd43aa80968047000459b80170a0e2cf2005c00b168d005e0058039168d005608c8b3e8017005400580490276005c1d3802310f21d94013802900560664a05837d071620d401e80311f8a2aaa018c00b0e5228640268030805700a4130801480530074013c00b000d008e00a8017074e0e6c005804900c200a482c805f167205a40134017802a049400580490e52008c00b84490a1a11ec43480768047008c0158015001601249fe80608057005435f86bd00562b4a011c13b002a04948c288790eca015c00a8fbb230a008a014c015001601248d28060804704ec01a82591419005e09d8015024a3eec8c280350016012403086290e521124555820d08f61a749d28b3880170054005801b0e52039402c400b802a049409d80230052002c0388191002e0e6c0a8837d028d005e00a80710016049409d8023005217dc30d87291f76461401a80430cca1af459c847b0a5a0144224400b80e60054286819100a2002c00b838b295e07b459d803b0d06016c28e8b371672135c85187cc80170054092813b0e5201ac00583a7272d002e00a80610276008c0148729006a53dc4338fb320b2112454f800b140901460c88125236a0eac077817d02f602949e6805080531a6c1f5809280470054011839b0276186c85093db006a01e459b869b29ee219c7d9802908f62ce435e850107122cea014c07900da04ec011839b002a4f6c850803500f22cdc34d94f710ce3ecc00e802915a501e6011839b002a0494a7786b3061604cc03c808501de0b5c00e4085802a008c1cd81250616135c315407980461ca42244023802a008c59b86b300e2064403c838b01aa0c7404a814880f3000400d8b3b002a049409d803500f205442e9933b0a3e1ae40e08ae880f304ec34e831a80e3005439480e5003a0166092804f04d20eac0a0947f1c51015e34e8aaa808704ec01a81508047008c01dc50d02761a6c00a803b167611e492c837d26762b4a01dc501027500ae23d8b38804704ec34d80150a0205441be81991675005602c807100562c1409d87290322005459c80fd0a5a52fc59b869b02d207a417b861b0bee416c063839b052e00ec08d8123228e045c506831b072206f200ac015166e01c400d8078802b01c400d80150d7a01640158b0502762cec52b851d105a21e47e0880f0636322c506839100ae0c240878022802b0164582813b0bee01e459b80010086005203cc13b0a022cea03bcb390a3a2cea02cc05900e2006c59d4059966a00ac0388b05027607dc59c86bd08d2140481c8b37000e01641f74073869a2eec28c8ba280e300f401580670039019635486c901b6019401f402b95a62c1409d802b18262aaa015cad300e2001c015407180560004036c01b034d00ae5828071007a04ec015806d191100ae00082dd0d7e04ec38388cd167201cc59e8717003a283428b871103ca11c409f909d00562cfc43d82e30ae2045497390c114ae046c0fc4073800204ec72292370d32004c0ea813f178a13f45de4071872228345828ad3073e04ec1be8605044e19ac036c6271669017e28b851d15da006c57540238722008a01cc18d02c100d65558039027500a630d86bf071100962928002803714a4001c191281e006c001812701ba05e200dc1ff046a000c09393a902f605e434a82a30356049c0a2814704ce4e52001c711000607d409393a90d021a5434380250052159c01a801a805307d4014803501fe057c06b4035801223c2012c56900360ec405581e71065000e0938003052900564248a5680074ea43438711002a159c340801b049207d409384f30bde1a542b5832f035600940a380b70006035a012c14704ce051200ac1f5006a00940148113263603fc0538127002a13cc19785ef00bd00d60fa8569004a4c6c00a816509e617bc278869503ea1d4c0128035065e017e0d58145028e099c98c4035877207fc0128269025e00d2028d3250acd010e1c080988083011c07380d910ba04ea01bc34707f900be072804a805b0364221813a802f0e6c85040118a5a07a2001c011005a000c01780c300a201ac1dc8a55008601040cd848116321a6c1a785f707361aac03680370b5a094435e8289002d00de1be93d10aaa157c2808213024e017c10f8b0702de00da036c5f70736174ca7b86bd10de206c32c85ad02fe2c2a035c09d00a3030c0728e29021a141c00083c68087030c1418e2880830ad4505402f800600b400883ab005e039403c8b0f0a0e2c22017c3b10756000c0168011073601040008b19005e049c58280af07b2010c28580508087186c2fb914f26761af4567402f805a0eac01780028083503c1d5802f8002005e58685011611000e01680030756037a001c011005a00bc30d839b002e042400080410322010c17083a717ca0e1c054826100da) (ReplayFast.packedGroup 5 0xa600d807d171a2984587802b003629845878229171a00245c385730c5201f45a78029156a203c3ef8903001500a600d80110012049c04781e30191002600d80010022049c5308b8d00fa033c01483a5161e08a401680cb002a002c5a780090c0650041be80752512023402e402d803600a45878a61171a01f4015cc8b142d00a6000801104d2285c0148b850ae2006c03e860514c208940088127171a18a4382802b10de219c4138fb308160e2481d86bd16d900ae03e80111f8a098455a40298d9203dc01480552612489a014c6a702d5009600086b301e204e48a2815a804702f456e8b6d161e285c5a780871719008603e807b008d006e00081610045005606d81208023002c0d0807c800f0004003400583f603ea001c6890d2a0b8c27a4001800a00740c68005002a06cc0018025000a002c000850314290006000800300420014005801100520c6c7e288671f66140c00d4029800a0072008c00100520094008814b297e00ba008c001004200140058003003a140c18d852d15b600441de4029804a001400580030a0608aa012c021004a005400280030bee00a40158b5d15662c34076876714be08b400185f7243e219c7d9886f10361d9c52f861b27362df483f850d00fe00da015c0030a06002a014c015000a00040d940258042000c00a800b0a060494887838b27860184118935f000a002c5ae8adb20b2007443e84d703221fdc3c4814907a2022c0ca8b4c804300140058b830a06000a00dcb6b006e531a008c39b1706082c092819102fa031c00840158016142c0014005803600f400d940f0016000c002850916d90016002800b000614244a68b8c800b000405686bd0006002c2848ab507ce2d3a001c005019a0094023800300fa145ca64887d1036002c07180152459000e0108005019a0094023861b222621f440d84e10006036400581a7002a0b4a013c07d09f2009a012c02500c6002c27f8027919a027a012c005019a0094299807d01b2146401340038a1a147400180628043006c0314015802a036401084d7005201f407384472a1e002a010c6a901b216b4010803f0d92039c005802d2a1d00863948499004214e4013402180c600ac0c8802d0016036429d85f90d521af430e85ad000212040a981370e56543c010887d01ce082440086c901020c7c1d086ff07c6127c0588183008a0d7c73985591ce100ae29d800b0bf200b435e80d90c3a16b40a981370872039c040872b0042094c43e887b04120f8c1fd8801101610a41d0811d0136093c0c885751dad00a636480d909ae01f4a64887d003a11c400583310bce51d2013d2ef04c602e200bc5090015)) (q (ReplayFast.packedGroup 4 0x14011802700c5002600084710d5224a42ef85e7082e002407494668013000409040058002003404f800b000a02d4007800901b205c407386bb00a60082006c001000a02d4388800f0006020c2388047036e098400880d900ca01044019448800b00ac12082f3009600140508130800b0004097802b04820bcc005800d02aa031435380e9000a04f400a92e70bce048200ac31300350036001800b003e208c3fd800d025e233497385df0029007e000800f0d7e04bc015800323560fa42d6809f059e1aa4238802903c2013c024839b003d00ae000800f0006053c065800901b214cc3138047083e21f440080158002000c02080cf002900160008c7301d21a9c02a80c50d960b3c00286fb03460c0495a81ca8047008c004401182c600ac008401b813e03640738021003606d2015c01b035d00a600d826a8047006c29c401180360342007c01b0199002600491ff003900260bb80010006049ca0791fd09e61a043438009030205340ab821d05a9002600194cb001e028a001c01d0036000c55a8b8d00fa00040048049161e00446098adc8023002c03e80670479000e00180670079000e00d81270002078c00493c10e2200445af84710026488400180230256047a008c00b0a1601f2004c011281e006c0148009019100a601480a10021) (q (ReplayFast.packedGroup 2 0x60068127002a00640048003001a0044007887d1002000404f80650081006600080090006003402480610c52107c43e880104d2053c05a809f0d5211c40f0804102aa1b2401240158032027a007c72f0005003600585050005002600580030a12003a002c005001200f2002c005000601a44668022800b) (ReplayFast.packedGroup 1 0x3801d281e000c00080c08007005c00140018016000c2848047000200340028013013d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29603 : (runProg 6 (evenMask 217) (s29603,get4 s29603 0) p29603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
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
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h32 h46 h64 h74 h78 h79 h96 h100 h102 h103 h110 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R Z5075 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5766,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R (R Z7087 u10 10) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3886,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,Z5272,Z1137,Z1137⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨(R u121 Z2933 121),Z7231,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R (R Z4429 u32 32) u96 96),Z546,Z546⟩,⟨Z1316,Z5494,Z1316,Z1316⟩,⟨(R u46 Z2354 46),Z6661,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3103 124),Z7540,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z757 79),Z4554,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1507,(R (R Z5630 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2576,(R (R Z6896 u10 10) u74 74),Z2576,Z2576⟩,⟨Z3382,(R Z7816 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5126 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1931,Z5823,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R Z7112 u10 10) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,Z4173,Z304,Z304⟩,⟨Z1167,(R Z5316 u103 103),Z1167,Z1167⟩,⟨Z2200,Z6342,Z2200,Z2200⟩,⟨(R u57 Z2955 57),(R Z7282 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z4448 u32 32) u96 96),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1367,(R Z5535 u103 103),Z1367,Z1367⟩,⟨Z2418,(R (R Z6733 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3206,(R Z7617 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z843 65),Z4594,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R (R Z5652 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2648,(R Z6970 u64 64),Z2648,Z2648⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5185,Z1076,Z1076⟩,⟨Z2032,(R Z6026 u64 64),Z2032,Z2032⟩,⟨(R Z2881 u64 64),(R (R Z7132 u10 10) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1212,(R Z5357 u102 102),Z1212,Z1212⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨(R u57 Z3013 57),Z7438,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4472 u102 102) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1396,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1396,Z1396⟩,⟨(R u46 Z2458 46),Z6785,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3257,Z7667,Z3257,Z3257⟩⟩,⟨⟨Z899,Z4632,Z899,Z899⟩,⟨(R u1 Z1677 1),(R Z5685 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u124 Z2707 124),(R (R Z7037 u10 10) u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R Z5240 u32 32) u96 96),Z1116,Z1116⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6138 u10 10) u74 74),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2909,(R (R (R Z7162 u10 10) u64 64) u74 74),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4370 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨(R u124 Z3086 124),Z7481,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4514 u103 103),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1469,(R (R Z5611 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2498,(R Z6862 u64 64),Z2498,Z2498⟩,⟨Z3317,(R Z7758 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z944,Z4672,Z944,Z944⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5724 u103 103),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u117 Z2741 117),(R (R Z7062 u10 10) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5095,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1839,Z5781,Z1839,Z1839⟩,⟨(R u117 Z2780 117),(R (R Z7095 u10 10) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,(R (R Z4140 u32 32) u96 96),Z225,Z225⟩,⟨Z1152,Z5285,Z1152,Z1152⟩,⟨Z2164,Z6226,Z2164,Z2164⟩,⟨(R u121 Z2938 121),Z7252,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4434 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1336,(R (R Z5511 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u46 Z2362 46),Z6678,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7556 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4564,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1533,(R (R Z5634 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,⟨Z3390,Z7824,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5133 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1939 46),Z5837,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2821 53),(R (R (R Z7117 u10 10) u64 64) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4202 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1177,(R (R Z5327 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2216,Z6358,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7385,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4453 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨(R u79 Z2431 79),(R (R Z6737 u10 10) u74 74),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3211,(R Z7626 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),Z4602,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,(R (R Z5659 u102 102) u103 103),Z1592,Z1592⟩,⟨Z2663,(R Z7008 u64 64),Z2663,Z2663⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5198,Z1093,Z1093⟩,⟨Z2040,Z6062,Z2040,Z2040⟩,⟨Z2893,(R (R Z7143 u10 10) u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4318 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1224,Z5397,Z1224,Z1224⟩,⟨Z2264,Z6430,Z2264,Z2264⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7448,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4482 u102 102),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5598 u32 32) u96 96) u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u46 Z2465 46),Z6800,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3263,Z7676,Z3263,Z3263⟩⟩,⟨⟨Z908,Z4644,Z908,Z908⟩,⟨(R u65 Z1698 65),(R Z5691 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),(R (R Z7041 u10 10) u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R Z5245 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u57 Z2095 57),(R (R Z6150 u10 10) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R (R (R Z7171 u10 10) u64 64) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4386,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5443 u102 102) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z6578,Z2334,Z2334⟩,⟨(R u124 Z3090 124),Z7492,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4522 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1473,(R (R Z5616 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2503 u110 110),(R Z6873 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩,⟨⟨Z956,Z4694,Z956,Z956⟩,⟨Z1789,(R Z5736 u103 103),Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R (R Z7069 u10 10) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5117 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R (R Z7101 u10 10) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4150,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1157,Z5293,Z1157,Z1157⟩,⟨(R (R Z2185 u74 74) u110 110),Z6302,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z2942 121),Z7266,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4439 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1340 u74 74),(R (R Z5515 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2403,(R Z6710 u64 64),Z2403,Z2403⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7572,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4574,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u78 Z1543 78),(R (R Z5639 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2608,Z6926,Z2608,Z2608⟩,⟨Z3427,Z7834,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5141 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z5849,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R (R Z7122 u10 10) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4266 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z5343 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2221,Z6374,Z2221,Z2221⟩,⟨(R u121 Z2979 121),Z7418,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4462 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1387,Z5575,Z1387,Z1387⟩,⟨Z2439,(R (R Z6743 u10 10) u74 74),Z2439,Z2439⟩,⟨(R Z3235 u64 64),Z7641,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z875,Z4616,Z875,Z875⟩,⟨(R u79 Z1596 79),(R Z5664 u102 102),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2678,(R Z7021 u64 64),Z2678,Z2678⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z5209 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2047,(R (R Z6110 u10 10) u74 74),Z2047,Z2047⟩,⟨Z2900,(R (R Z7152 u10 10) u74 74),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z378 68),Z4334,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),Z5424,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u124 Z2271 124),Z6466,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 Z3037 121),Z7468,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4490 u102 102),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u124 Z1429 124),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2479 u64 64),Z6823,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u124 Z3295 124),Z7715,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z915,Z4652,Z915,Z915⟩,⟨Z1712,(R Z5703 u102 102),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R (R Z7047 u10 10) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R Z5251 u102 102),Z1124,Z1124⟩,⟨(R u121 Z2115 121),(R (R (R Z6166 u10 10) u64 64) u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2921 57),Z7196,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4406,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1282,(R Z5456 u103 103),Z1282,Z1282⟩,⟨(R Z2344 u110 110),Z6622,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3095 124),Z7506,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4530 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1479,(R (R Z5620 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6885 u10 10) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨Z967,Z4714,Z967,Z967⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5745 u103 103),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u117 Z2752 117),(R (R Z7074 u10 10) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R (R Z7108 u10 10) u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4158,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1163,Z5305,Z1163,Z1163⟩,⟨Z2189,Z6322,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z7275,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4443 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1349,(R (R Z5520 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2409,Z6725,Z2409,Z2409⟩,⟨(R Z3180 u64 64),Z7597,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4586,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1548 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2623,Z6941,Z2623,Z2623⟩,⟨Z3443,(R Z7841 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3794,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z5163,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,Z5903,Z1998,Z1998⟩,⟨(R Z2857 u103 103),(R (R (R Z7127 u10 10) u64 64) u74 74),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z347 4),Z4282,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5347 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,⟨Z2999,Z7429,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4466 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1391,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1391,Z1391⟩,⟨(R Z2448 u103 103),Z6762,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3244,(R Z7651 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z892,Z4624,Z892,Z892⟩,⟨(R Z1601 u96 96),(R Z5675 u102 102),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2693,Z7028,Z2693,Z2693⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3835,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1108,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1108,Z1108⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R Z6122 u10 10) u74 74),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2905,(R (R (R Z7157 u10 10) u64 64) u74 74),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z398 1),Z4344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2281,Z6486,Z2281,Z2281⟩,⟨(R u121 Z3041 121),Z7476,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4500 u102 102),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1441 u96 96),(R (R (R Z5607 u32 32) u96 96) u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2488,Z6848,Z2488,Z2488⟩,⟨(R u124 Z3302 124),Z7736,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z935,Z4660,Z935,Z935⟩,⟨Z1746,(R Z5716 u103 103),Z1746,Z1746⟩,⟨(R u117 Z2737 117),(R (R Z7055 u10 10) u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3882,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R Z5261 u103 103),Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z6178,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7220,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1311 u10 10),Z5476,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u46 Z2349 46),Z6642,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3099 124),(R Z7521 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4538 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1498,(R (R Z5625 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6889 u10 10) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,Z7805,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5060 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5756,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R (R Z7080 u10 10) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z984 4),Z5081,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z5767,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R (R Z7089 u10 10) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3922 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1143,Z5275,Z1143,Z1143⟩,⟨(R u46 Z2137 46),Z6210,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2934 121),Z7242,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4430 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,Z5508,Z1319,Z1319⟩,⟨(R u46 Z2356 46),Z6662,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3104 124),(R Z7545 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z758,Z4556,Z758,Z758⟩,⟨Z1509,(R (R Z5631 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2581,(R (R Z6899 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3384,Z7820,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5127 u102 102) u103 103),Z1023,Z1023⟩,⟨(R u46 Z1933 46),Z5830,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2818 53),(R (R Z7113 u10 10) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4174,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1172,Z5318,Z1172,Z1172⟩,⟨Z2207,(R Z6346 u64 64),Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z7291 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4449 u32 32) u96 96),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1369,(R Z5538 u103 103),Z1369,Z1369⟩,⟨(R Z2425 u15 15),(R (R Z6734 u10 10) u74 74),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R Z3207 u110 110),Z7618,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1571,(R (R Z5655 u102 102) u103 103),Z1571,Z1571⟩,⟨Z2660,Z6975,Z2660,Z2660⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3805,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5186,Z1087,Z1087⟩,⟨Z2033,(R (R Z6030 u10 10) u74 74),Z2033,Z2033⟩,⟨(R Z2883 u64 64),(R (R Z7135 u10 10) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4298,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1215,(R Z5371 u103 103),Z1215,Z1215⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u57 Z3014 57),Z7442,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4476 u102 102),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1397,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1397,Z1397⟩,⟨Z2459,Z6787,Z2459,Z2459⟩,⟨Z3258,Z7670,Z3258,Z3258⟩⟩,⟨⟨Z901,Z4634,Z901,Z901⟩,⟨(R u65 Z1689 65),(R Z5686 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2710 124),(R (R Z7038 u10 10) u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R (R Z5241 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2083,(R (R Z6142 u10 10) u74 74),Z2083,Z2083⟩,⟨Z2910,(R (R Z7165 u10 10) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4372 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2299 46),Z6510,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3087 124),(R Z7482 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4516 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1470,(R (R Z5612 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2499,(R Z6868 u64 64),Z2499,Z2499⟩,⟨Z3319,Z7760,Z3319,Z3319⟩⟩,⟨⟨Z945,Z4678,Z945,Z945⟩,⟨Z1765,(R Z5730 u103 103),Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R (R Z7063 u10 10) u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5102 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R (R Z7096 u10 10) u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,(R Z4141 u102 102),Z228,Z228⟩,⟨Z1153,Z5287,Z1153,Z1153⟩,⟨Z2176,Z6254,Z2176,Z2176⟩,⟨(R u121 Z2939 121),Z7254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4436 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1337 u74 74),(R (R Z5512 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u46 Z2365 46),Z6682,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7560 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4566,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1534 78),(R (R Z5636 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2598,Z6912,Z2598,Z2598⟩,⟨Z3422,(R Z7826 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z5134 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u46 Z1942 46),Z5839,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2822 53),(R (R Z7118 u10 10) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R (R Z4204 u32 32) u96 96),Z334,Z334⟩,⟨Z1178,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1178,Z1178⟩,⟨Z2217,Z6362,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7387 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4454 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1378,Z5557,Z1378,Z1378⟩,⟨Z2433,(R (R Z6740 u10 10) u74 74),Z2433,Z2433⟩,⟨(R Z3232 u64 64),(R Z7631 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z859,Z4606,Z859,Z859⟩,⟨(R u79 Z1593 79),(R (R Z5661 u102 102) u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2665,Z7009,Z2665,Z2665⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5201,Z1098,Z1098⟩,⟨Z2042,Z6078,Z2042,Z2042⟩,⟨Z2894,(R (R (R Z7144 u10 10) u64 64) u74 74),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4320 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),Z5410,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2267 u60 60),Z6442,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7462,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4484 u102 102),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5599 u32 32) u96 96) u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u46 Z2467 46),(R Z6805 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u124 Z3291 124),(R Z7677 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z911,Z4646,Z911,Z911⟩,⟨(R u65 Z1700 65),(R Z5692 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R (R Z7042 u10 10) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,(R (R Z5246 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R (R Z6158 u10 10) u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2918 57),(R (R (R Z7172 u10 10) u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4392,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1277 121),(R Z5446 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6602,Z2336,Z2336⟩,⟨(R u124 Z3091 124),(R Z7500 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4524 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1474,(R (R Z5617 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2504 u110 110),(R Z6877 u64 64),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3341,(R Z7786 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z961,Z4704,Z961,Z961⟩,⟨Z1805,(R Z5737 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R (R Z7070 u10 10) u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5800,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),(R (R Z7105 u10 10) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4153,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1158,Z5294,Z1158,Z1158⟩,⟨(R Z2186 u74 74),Z6310,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z2943 121),Z7270,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4440 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1341,(R (R Z5516 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2404,(R (R Z6713 u10 10) u74 74),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7576,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4576,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1544,(R (R Z5641 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2610,Z6933,Z2610,Z2610⟩,⟨Z3428,Z7835,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5144 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1986,Z5855,Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R (R Z7123 u10 10) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4270 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z5344 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨(R u121 Z2980 121),Z7423,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4463 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1388,Z5586,Z1388,Z1388⟩,⟨(R u79 Z2440 79),(R (R Z6746 u10 10) u74 74),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3237,Z7643,Z3237,Z3237⟩⟩,⟨⟨Z882,Z4618,Z882,Z882⟩,⟨Z1597,(R Z5668 u102 102),Z1597,Z1597⟩,⟨(R Z2690 u60 60),Z7022,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,Z5220,Z1104,Z1104⟩,⟨Z2050,(R (R Z6112 u10 10) u74 74),Z2050,Z2050⟩,⟨Z2901,(R (R Z7153 u10 10) u74 74),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z379 68),Z4338,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),(R (R (R Z5431 u32 32) u96 96) u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u124 Z2274 124),Z6469,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3038 121),Z7472,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4494 u102 102),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u124 Z1430 124),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2485,(R Z6828 u64 64),Z2485,Z2485⟩,⟨(R u124 Z3296 124),Z7720,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z916,Z4654,Z916,Z916⟩,⟨Z1724,(R Z5704 u102 102),Z1724,Z1724⟩,⟨(R u53 Z2732 53),(R (R Z7048 u10 10) u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R Z5256 u102 102),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R (R (R Z6168 u10 10) u64 64) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2922 57),Z7199,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z520 79),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1288,(R Z5460 u103 103),Z1288,Z1288⟩,⟨(R Z2345 u110 110),(R Z6626 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3096 124),Z7510,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4532 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1495,(R (R Z5621 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6886 u10 10) u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,Z7800,Z3355,Z3355⟩⟩,⟨⟨Z968,Z4716,Z968,Z968⟩,⟨(R Z1817 u103 103),(R Z5746 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R (R Z7075 u10 10) u74 74),Z2753,Z2753⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5810,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2808 53),(R (R Z7109 u10 10) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z291,Z4165,Z291,Z291⟩,⟨Z1164,Z5312,Z1164,Z1164⟩,⟨Z2194,Z6326,Z2194,Z2194⟩,⟨(R u57 Z2952 57),Z7276,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z599,(R (R Z4444 u32 32) u96 96),Z599,Z599⟩,⟨Z1355,(R (R Z5521 u102 102) u103 103),Z1355,Z1355⟩,⟨Z2412,Z6728,Z2412,Z2412⟩,⟨Z3197,Z7599,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z814 1),Z4588,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5646 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2634,(R Z6945 u64 64),Z2634,Z2634⟩,⟨Z3445,(R Z7847 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5173,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,(R (R Z5958 u10 10) u74 74),Z2001,Z2001⟩,⟨Z2859,(R (R Z7128 u10 10) u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),Z4284,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,(R Z6398 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3010 57),Z7431,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4467 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1392,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1392,Z1392⟩,⟨Z2454,(R Z6763 u64 64),Z2454,Z2454⟩,⟨Z3245,Z7661,Z3245,Z3245⟩⟩,⟨⟨Z894,Z4626,Z894,Z894⟩,⟨Z1659,(R Z5680 u102 102),Z1659,Z1659⟩,⟨(R u124 Z2694 124),(R Z7030 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z5237 u32 32) u96 96),Z1110,Z1110⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z6126 u10 10) u74 74),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2906,(R (R Z7158 u10 10) u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z405 1),Z4346,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2284 124),(R Z6490 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3083 124),Z7477,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4506 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1447,(R (R Z5608 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2489,Z6857,Z2489,Z2489⟩,⟨Z3304,Z7749,Z3304,Z3304⟩⟩,⟨⟨Z938,Z4666,Z938,Z938⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5717 u103 103),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u117 Z2738 117),(R (R Z7056 u10 10) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3883,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R Z5263 u103 103),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z7221,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z535,(R (R (R Z4425 u32 32) u96 96) u103 103),Z535,Z535⟩,⟨(R Z1313 u10 10),Z5486,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u46 Z2350 46),Z6646,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3100 124),(R Z7530 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4548 u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1499,(R (R Z5626 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6890 u10 10) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z976 4),(R Z5061 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5759,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R (R (R Z7081 u10 10) u64 64) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z5089 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5770,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R (R Z7093 u10 10) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4137 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,Z5277,Z1146,Z1146⟩,⟨(R u46 Z2147 46),Z6214,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2936 121),Z7246,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4432 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1325,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1325,Z1325⟩,⟨(R u46 Z2359 46),Z6666,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7551 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4558,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1518,(R (R Z5632 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2582,(R (R (R Z6900 u10 10) u64 64) u74 74),Z2582,Z2582⟩,⟨Z3385,Z7821,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z5130 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1935 46),Z5831,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2819 53),(R (R Z7115 u10 10) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4182,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1174,Z5319,Z1174,Z1174⟩,⟨Z2210,Z6350,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7353,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4450 u32 32) u96 96),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1372,(R Z5540 u103 103),Z1372,Z1372⟩,⟨Z2428,(R (R Z6735 u10 10) u74 74),Z2428,Z2428⟩,⟨(R Z3208 u110 110),Z7620,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z849 65),Z4598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R (R Z5656 u102 102) u103 103),Z1590,Z1590⟩,⟨Z2661,Z6976,Z2661,Z2661⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5192,Z1088,Z1088⟩,⟨Z2036,Z6034,Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R (R (R Z7136 u10 10) u64 64) u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1218,Z5388,Z1218,Z1218⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z7444,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4478 u102 102),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1415 u32 32),(R (R (R Z5596 u32 32) u96 96) u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2461,Z6791,Z2461,Z2461⟩,⟨Z3259,Z7673,Z3259,Z3259⟩⟩,⟨⟨Z903,Z4636,Z903,Z903⟩,⟨(R u65 Z1692 65),(R Z5687 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2715 u100 100),(R (R Z7039 u10 10) u74 74),(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5242 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R (R Z6146 u10 10) u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2911,(R (R (R Z7166 u10 10) u64 64) u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),(R Z4374 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z5441 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,Z6526,Z2321,Z2321⟩,⟨(R u124 Z3088 124),Z7486,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4518 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1471,(R (R Z5613 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2500,Z6871,Z2500,Z2500⟩,⟨Z3331,Z7770,Z3331,Z3331⟩⟩,⟨⟨Z948,Z4680,Z948,Z948⟩,⟨Z1782,(R Z5731 u103 103),Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R (R Z7066 u10 10) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5788,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),(R (R Z7097 u10 10) u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4142 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1155,Z5290,Z1155,Z1155⟩,⟨(R Z2183 u110 110),Z6294,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2940 121),Z7259,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4437 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1338 u74 74),(R (R Z5513 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7565 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4570,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1535,(R (R Z5637 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2602,Z6914,Z2602,Z2602⟩,⟨Z3424,Z7830,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z5136 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1947,Z5845,Z1947,Z1947⟩,⟨(R u117 Z2833 117),(R (R Z7119 u10 10) u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4262 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1179,Z1179⟩,⟨Z2219,Z6366,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z7405,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4456 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1381,Z5564,Z1381,Z1381⟩,⟨(R u79 Z2434 79),(R (R Z6741 u10 10) u74 74),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3233 u64 64),Z7633,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,Z4608,Z864,Z864⟩,⟨Z1594,(R (R Z5662 u102 102) u103 103),Z1594,Z1594⟩,⟨Z2666,Z7010,Z2666,Z2666⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5203,Z1100,Z1100⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨Z2895,(R (R Z7146 u10 10) u74 74),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z373 68),(R Z4322 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1230 u96 96),(R (R Z5418 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2268 u60 60),(R Z6446 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7466,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4486 u102 102),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1422,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1422,Z1422⟩,⟨(R u46 Z2469 46),Z6820,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3292,Z7679,Z3292,Z3292⟩⟩,⟨⟨Z913,Z4648,Z913,Z913⟩,⟨(R u65 Z1703 65),(R Z5696 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),(R (R Z7043 u10 10) u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3577⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3876,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1122,(R (R Z5247 u102 102) u103 103),Z1122,Z1122⟩,⟨(R u57 Z2102 57),(R (R Z6162 u10 10) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2919 57),Z7174,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4394,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5447 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z6606,Z2339,Z2339⟩,⟨(R u124 Z3092 124),Z7501,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4526 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1475,(R (R Z5618 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2506 u110 110),(R Z6882 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3351,(R Z7790 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z964,Z4708,Z964,Z964⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5741 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2748 117),(R (R Z7071 u10 10) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z5801,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2805 u102 102),(R (R (R Z7106 u10 10) u64 64) u74 74),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u78 Z262 78),Z4154,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1160,Z5296,Z1160,Z1160⟩,⟨(R (R Z2187 u74 74) u110 110),Z6314,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z2944 121),Z7272,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4441 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1346,(R (R Z5517 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2406,Z6716,Z2406,Z2406⟩,⟨Z3158,Z7582,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z793 79),Z4582,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u78 Z1545 78),(R (R Z5642 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2611,Z6934,Z2611,Z2611⟩,⟨Z3430,(R Z7836 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5146 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1990,Z5868,Z1990,Z1990⟩,⟨(R u117 Z2845 117),(R (R Z7125 u10 10) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4274,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,(R (R Z5345 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2224,Z6382,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7424,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4464 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1389,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z1389,Z1389⟩,⟨(R u79 Z2443 79),(R (R (R Z6747 u10 10) u64 64) u74 74),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3242,Z7649,Z3242,Z3242⟩⟩,⟨⟨Z885,Z4620,Z885,Z885⟩,⟨(R u79 Z1598 79),(R Z5670 u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2691 u60 60),Z7024,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3831,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z5222 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2052,(R (R Z6114 u10 10) u74 74),Z2052,Z2052⟩,⟨Z2902,(R (R Z7155 u10 10) u74 74),Z2902,Z2902⟩⟩,⟨⟨Z384,Z4340,Z384,Z384⟩,⟨(R Z1234 u96 96),(R (R (R Z5432 u32 32) u96 96) u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u124 Z2278 124),Z6470,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3039 121),(R Z7473 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4496 u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u124 Z1435 124),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2486,Z6839,Z2486,Z2486⟩,⟨Z3298,(R Z7722 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z917,Z4656,Z917,Z917⟩,⟨Z1729,(R Z5707 u102 102),Z1729,Z1729⟩,⟨(R u53 Z2735 53),(R (R Z7051 u10 10) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R Z5259 u103 103),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6170,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2926 57),Z7200,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1299,(R Z5462 u103 103),Z1299,Z1299⟩,⟨(R Z2346 u110 110),Z6630,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3097 124),(R Z7511 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4534 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1496,(R (R Z5623 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6887 u10 10) u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z7801,Z3357,Z3357⟩⟩,⟨⟨Z969,Z4730,Z969,Z969⟩,⟨(R u4 Z1822 4),(R Z5749 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),(R (R Z7076 u10 10) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨(R u53 Z2809 53),(R (R Z7110 u10 10) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4166,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1165,(R (R Z5314 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2196,Z6330,Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z7278,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R (R Z4445 u32 32) u96 96),Z619,Z619⟩,⟨Z1358,(R Z5525 u102 102),Z1358,Z1358⟩,⟨Z2413,(R (R Z6731 u10 10) u74 74),Z2413,Z2413⟩,⟨Z3199,(R Z7604 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z833,Z4590,Z833,Z833⟩,⟨Z1564,(R (R Z5648 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2635,Z6964,Z2635,Z2635⟩,⟨Z3446,(R Z7852 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u117 Z1069 117),Z5174,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨Z2878,(R (R Z7129 u10 10) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),Z4286,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1209,(R (R Z5350 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2238,Z6402,Z2238,Z2238⟩,⟨(R u57 Z3011 57),Z7432,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4468 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1393,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1393,Z1393⟩,⟨(R u46 Z2455 46),Z6781,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3246,Z7665,Z3246,Z3246⟩⟩,⟨⟨Z895,Z4628,Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z5681 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2697 124),Z7034,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z5238 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z6130 u10 10) u74 74),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2907,(R (R Z7160 u10 10) u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5436 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2287 124),Z6494,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3084 124),(R Z7478 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4508 u102 102),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1450,(R (R Z5609 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2490,Z6860,Z2490,Z2490⟩,⟨(R u124 Z3307 124),Z7751,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z940,Z4668,Z940,Z940⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5719 u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u117 Z2739 117),(R (R Z7057 u10 10) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3884,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R Z5266 u103 103),Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z6186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),(R Z7226 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1314 u10 10),Z5488,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u46 Z2351 46),(R Z6650 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3101 124),Z7533,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4550 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1500,(R (R Z5627 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6893 u10 10) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,(R Z7807 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z978 4),Z5063,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z5760,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R (R Z7083 u10 10) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z5090 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5772,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R (R (R Z7094 u10 10) u64 64) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4138 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,Z5283,Z1151,Z1151⟩,⟨(R Z2160 u10 10),Z6222,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u121 Z2937 121),Z7250,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4433 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1335 u74 74),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u46 Z2360 46),(R Z6670 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7554,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4560,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),(R (R Z5633 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2583,Z6901,Z2583,Z2583⟩,⟨Z3386,(R Z7822 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5131 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7116 u10 10) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4185,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1176,Z5322,Z1176,Z1176⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7383,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4452 u32 32) u96 96),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1373,Z5545,Z1373,Z1373⟩,⟨Z2430,(R (R Z6736 u10 10) u74 74),Z2430,Z2430⟩,⟨(R Z3209 u110 110),(R Z7622 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z851 65),Z4600,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1591 79),(R (R Z5657 u102 102) u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2662,Z6979,Z2662,Z2662⟩,Z3486⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5195 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2038,Z6042,Z2038,Z2038⟩,⟨(R Z2885 u64 64),(R (R Z7139 u10 10) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4312,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1221,Z5395,Z1221,Z1221⟩,⟨Z2243,Z6426,Z2243,Z2243⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7447,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4480 u102 102),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R Z1418 u60 60),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2463,(R Z6792 u64 64),Z2463,Z2463⟩,⟨Z3260,Z7675,Z3260,Z3260⟩⟩,⟨⟨Z905,Z4642,Z905,Z905⟩,⟨(R u65 Z1694 65),(R Z5689 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R (R Z7040 u10 10) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z5243 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R (R Z6148 u10 10) u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),(R (R Z7170 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4382,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1274 121),(R (R Z5442 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,Z6534,Z2332,Z2332⟩,⟨(R u124 Z3089 124),(R Z7487 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4520 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1472,(R (R Z5615 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2502 u110 110),Z6872,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3335,(R Z7781 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z954,Z4686,Z954,Z954⟩,⟨Z1788,(R Z5734 u103 103),Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R (R Z7068 u10 10) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5794,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R (R Z7098 u10 10) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4146 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1156,Z5292,Z1156,Z1156⟩,⟨(R (R Z2184 u74 74) u110 110),Z6298,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u121 Z2941 121),(R Z7264 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4438 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1339 u74 74),(R (R Z5514 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2402,(R Z6706 u64 64),Z2402,Z2402⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7567,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4572,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1536 78),(R (R Z5638 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,(R Z6916 u64 64),Z2607,Z2607⟩,⟨Z3425,(R Z7831 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5137 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1982,Z5848,Z1982,Z1982⟩,⟨(R u117 Z2834 117),(R (R Z7120 u10 10) u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4264 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R (R Z5342 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2220,Z6370,Z2220,Z2220⟩,⟨(R u121 Z2978 121),Z7417,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4461 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1384,Z5568,Z1384,Z1384⟩,⟨(R u79 Z2437 79),(R (R Z6742 u10 10) u74 74),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3234 u64 64),Z7637,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z873,Z4614,Z873,Z873⟩,⟨(R u79 Z1595 79),(R Z5663 u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2667,Z7013,Z2667,Z2667⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,Z5206,Z1101,Z1101⟩,⟨Z2046,(R (R Z6102 u10 10) u74 74),Z2046,Z2046⟩,⟨Z2899,(R (R Z7150 u10 10) u74 74),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z377 68),(R Z4326 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1231,Z5422,Z1231,Z1231⟩,⟨Z2269,Z6458,Z2269,Z2269⟩,⟨(R u121 Z3036 121),(R Z7467 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4488 u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u124 Z1424 124),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2472,Z6821,Z2472,Z2472⟩,⟨Z3293,Z7699,Z3293,Z3293⟩⟩,⟨⟨Z914,Z4650,Z914,Z914⟩,⟨Z1706,(R Z5700 u102 102),Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R (R Z7046 u10 10) u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3581⟩⟩,⟨⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1123,(R Z5250 u102 102),Z1123,Z1123⟩,⟨(R u121 Z2112 121),(R (R Z6164 u10 10) u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2920 57),Z7180,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,Z4396,Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5452 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u110 110),Z6618,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3094 124),Z7503,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4528 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1476,(R (R Z5619 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2507,(R (R Z6884 u10 10) u74 74),Z2507,Z2507⟩,⟨Z3352,(R Z7796 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z966,Z4713,Z966,Z966⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5743 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 Z2751 117),(R (R Z7072 u10 10) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z5120 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5802,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R (R Z7107 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z268 78),Z4157,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1161,Z5301,Z1161,Z1161⟩,⟨(R (R Z2188 u74 74) u110 110),Z6318,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z2945 121),Z7273,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4442 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1347,(R (R Z5519 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2407,Z6724,Z2407,Z2407⟩,⟨(R u46 Z3177 46),Z7586,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u78 Z797 78),Z4584,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1546 78),(R (R Z5643 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z3441,Z7840,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5158,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,Z5899,Z1995,Z1995⟩,⟨(R u117 Z2847 117),(R (R Z7126 u10 10) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4278,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1198,(R (R Z5346 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2225,Z6390,Z2225,Z2225⟩,⟨(R u121 Z2982 121),Z7428,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4465 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1390,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1390,Z1390⟩,⟨(R u79 Z2446 79),Z6758,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3243,Z7650,Z3243,Z3243⟩⟩,⟨⟨Z891,Z4622,Z891,Z891⟩,⟨(R u79 Z1599 79),(R Z5671 u102 102),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2692 u60 60),(R Z7026 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1107,(R (R (R Z5235 u32 32) u96 96) u102 102),Z1107,Z1107⟩,⟨Z2076,(R (R Z6118 u10 10) u74 74),Z2076,Z2076⟩,⟨Z2904,(R (R Z7156 u10 10) u74 74),Z2904,Z2904⟩⟩,⟨⟨Z387,Z4342,Z387,Z387⟩,⟨Z1235,(R (R Z5433 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u124 Z2280 124),Z6474,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u121 Z3040 121),Z7474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4498 u102 102),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u124 Z1436 124),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2487,(R Z6847 u64 64),Z2487,Z2487⟩,⟨(R u124 Z3301 124),Z7735,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z928,Z4658,Z928,Z928⟩,⟨Z1734,(R Z5715 u103 103),Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R (R (R Z7052 u10 10) u64 64) u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3881,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R Z5260 u103 103),Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6174,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),(R Z7201 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1310,Z5469,Z1310,Z1310⟩,⟨Z2347,Z6634,Z2347,Z2347⟩,⟨(R u124 Z3098 124),Z7520,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4536 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1497,(R (R Z5624 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6888 u10 10) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩,⟨⟨Z970,Z4732,Z970,Z970⟩,⟨(R u4 Z1825 4),Z5755,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),(R (R Z7077 u10 10) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1929 46),Z5822,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2810 53),(R (R Z7111 u10 10) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4170,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1166,(R Z5315 u102 102),Z1166,Z1166⟩,⟨Z2198,Z6338,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z7280,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4446 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1363,(R Z5528 u102 102),Z1363,Z1363⟩,⟨Z2415,(R (R Z6732 u10 10) u74 74),Z2415,Z2415⟩,⟨(R Z3205 u110 110),Z7615,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4592,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R (R Z5649 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2639,Z6968,Z2639,Z2639⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,Z5179,Z1070,Z1070⟩,⟨Z2031,Z6006,Z2031,Z2031⟩,⟨(R Z2880 u64 64),(R (R Z7131 u10 10) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4288,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1211,(R (R Z5351 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R u57 Z3012 57),(R Z7433 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4470 u102 102) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1394,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1394,Z1394⟩,⟨(R u46 Z2456 46),Z6782,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3247,(R Z7666 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z897,Z4630,Z897,Z897⟩,⟨(R u1 Z1668 1),(R Z5682 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u124 Z2703 124),(R Z7035 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5239 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z6134 u10 10) u74 74),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2908,(R (R Z7161 u10 10) u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4369 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2290 u100 100),Z6498,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3085 124),Z7480,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4510 u102 102),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1453,(R (R Z5610 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2497,Z6861,Z2497,Z2497⟩,⟨(R Z3314 u96 96),Z7754,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z941,Z4670,Z941,Z941⟩,⟨(R Z1762 u100 100),(R Z5723 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2740 117),(R (R Z7061 u10 10) u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3885,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,Z5271,Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z6194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z7227,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z543,(R (R (R Z4428 u32 32) u96 96) u103 103),Z543,Z543⟩,⟨Z1315,Z5492,Z1315,Z1315⟩,⟨(R u46 Z2353 46),Z6654,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3102 124),(R Z7538 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4552 u103 103),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1505,(R (R Z5628 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2560,(R (R Z6895 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3380,Z7810,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z980 4),Z5066,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5761,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R (R Z7084 u10 10) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29603 ok29603)
