import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s16589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144046262183395430) (lf 90117) (lf 90117)) (lf 59926403915789) (lf 12691760790363645214744) (lf 3490077)) (node (node (lf 13624254603) (lf 972855591146553358) (lf 13624254603) (lf 13624254603)) (lf 466983) (lf 62129454243941) (lf 3506547)) (node (node (lf 810731505810817156) (lf 108864268386374) (lf 810731505810817156) (lf 810731505810817156)) (lf 5973286981) (lf 17114718415) (lf 95669054701596)) (node (lf 87971601793166) (lf 1513271052884049936) (lf 16577798361) (lf 1144040760732860460))) (node (node (node (lf 1597579) (lf 15235055652) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 104576584825608357357895706) (lf 3195205)) (node (node (lf 1216014781417381894) (lf 936830092662407188) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 9224218816401005428890) (lf 893027) (lf 12483354652)) (node (node (lf 2214797335) (lf 120959567364166) (lf 2214797335) (lf 2214797335)) (lf 1663171) (lf 1085498367919587536) (lf 954876376337989660)) (node (lf 55528894341157) (lf 6107619411) (lf 2089211) (lf 139653278974052))) (node (node (node (lf 581639) (lf 15235334214) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 14832836769) (lf 3424599)) (node (node (lf 3288604689) (lf 12617728026) (lf 3288604689) (lf 3288604689)) (lf 13356277955) (lf 1859755) (lf 17047076869)) (node (lf 12416458905) (lf 15906611341) (lf 2056403) (lf 963864888861179948)) (node (lf 1035923583082487942) (lf 121510599237781) (lf 140204511772910) (lf 1135032462906196068))) (node (node (node (lf 1253509) (lf 846764700271378444) (lf 1253509) (lf 1253509)) (lf 1482805) (lf 107598678076773038304280644) (lf 3277151)) (node (node (lf 1812127763) (lf 11140841510) (lf 1812127763) (lf 1812127763)) (lf 118211393167559) (lf 1941733) (lf 139652339130454)) (node (lf 15944730714125) (lf 131405666967751) (lf 2007221) (lf 1135024764445753430)) (node (lf 15637815465) (lf 52232641372183) (lf 3260687) (lf 1144046260975435860)))) (node (node (node (node (lf 548883) (lf 1022401787203895308) (lf 548883) (lf 548883)) (lf 103915460059301) (lf 14564384981) (lf 3244321)) (node (node (lf 11476885643) (lf 693635712783958036) (lf 11476885643) (lf 11476885643)) (lf 319511) (lf 128108608659625) (lf 3187075)) (node (node (lf 954862087250813060) (lf 990910677894529112) (lf 954862087250813060) (lf 954862087250813060)) (lf 7047159881) (lf 1974385) (lf 113261375242268)) (node (lf 2214830105) (lf 16174948559) (lf 16443580601) (lf 113262181335118))) (node (node (node (lf 7158066364012550996100) (lf 11811971120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1071953480082866342) (lf 68725718605909) (lf 3227975)) (node (node (lf 113811198828687) (lf 96767089967126) (lf 113811198828687) (lf 113811198828687)) (lf 139100905971885) (lf 614443) (lf 17046741020)) (node (node (lf 3825410069) (lf 120960775323736) (lf 3825410069) (lf 3825410069)) (lf 14832771275) (lf 1085497268139327664) (lf 139652204494876)) (node (lf 125906229436579) (lf 14430134467) (lf 1711436586065756252) (lf 1144027567130001460))) (node (node (node (lf 1630343) (lf 15235481688) (lf 1630343) (lf 1630343)) (lf 8855234388183685070992) (lf 14765719712) (lf 3277145)) (node (node (lf 10805715087) (lf 101165807632416) (lf 10805715087) (lf 10805715087)) (lf 8338874188302428700867) (lf 9224444023323630321834) (lf 126456320548966)) (node (lf 10404368996933625331722) (lf 1062970472298791052) (lf 1728691) (lf 139649520746540)) (node (lf 3288670245) (lf 134705007206549) (lf 3178761) (lf 954876376740692046))) (node (node (node (lf 1384593) (lf 103363489021964) (lf 1384593) (lf 1384593)) (lf 11363716796102272647188) (lf 9003074083391570215076) (lf 3424613)) (node (node (lf 14161191059) (lf 108863462883376) (lf 14161191059) (lf 14161191059)) (lf 127008023044291) (lf 1941677) (lf 139653278638180)) (node (lf 51129505521685) (lf 131405532684431) (lf 16443547861) (lf 139653278842980)) (node (lf 3020251147) (lf 119311441748119) (lf 3227925) (lf 1144039664039788630)))) (node (node (node (node (lf 1335429) (lf 1022401787740766228) (lf 1335429) (lf 1335429)) (lf 103915728511117) (lf 14564384921) (lf 3457325)) (node (node (lf 24740957921293) (lf 87970862596116) (lf 24740957921293) (lf 24740957921293)) (lf 12416622761) (lf 15638257833) (lf 3416479)) (node (node (lf 118208171548823) (lf 1540190) (lf 118208171548823) (lf 118208171548823)) (lf 15638012103) (lf 111225344864161882050265136) (lf 125356003328028)) (node (lf 88521290481808) (lf 1974481) (lf 135256306679992) (lf 138550948774012))) (node (node (node (lf 565253) (lf 15235219512) (lf 565253) (lf 565253)) (lf 1071952929991475342) (lf 1567303803656110108) (lf 3178833)) (node (node (lf 7600842271574581174406) (lf 103364160110614) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 138551150149804) (lf 2056429) (lf 117658348478550)) (node (lf 5973155865) (lf 14832771269) (lf 2007267) (lf 17046388764)) (node (lf 8412490009117514285188) (lf 51133264076869) (lf 1139548161054703804) (lf 1144040761269731380))) (node (node (node (lf 598057) (lf 15571116136) (lf 598057) (lf 598057)) (lf 1466419) (lf 827491) (lf 3473755)) (node (node (lf 11879456909) (lf 118757993938976) (lf 11879456909) (lf 11879456909)) (lf 14295802051) (lf 7584194605) (lf 139651801792517)) (node (lf 102815008776331) (lf 52232238784583) (lf 8389566549) (lf 139650057617460)) (node (lf 11342766245) (lf 9002984002601856041108) (lf 3326217) (lf 1135020364117262414))) (node (node (node (lf 1646761) (lf 96766553096206) (lf 1646761) (lf 1646761)) (lf 103916265447573) (lf 131407277777095) (lf 3457387)) (node (node (lf 14161240211) (lf 11811930160) (lf 14161240211) (lf 14161240211)) (lf 8486466154191170060422) (lf 7449927759) (lf 1135039056553410672)) (node (lf 10478164982626875817996) (lf 1071971074416656526) (lf 974951) (lf 139654889455740)) (node (lf 11611234443) (lf 118211661586583) (lf 3211543) (lf 1144052858179518550)))) (node (node (node (node (lf 1335431) (lf 16845537300) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 1777817) (lf 3350935)) (node (node (lf 11611021453) (lf 990895282047385620) (lf 11611021453) (lf 11611021453)) (lf 103916399583387) (lf 16175145161) (lf 3539325)) (node (node (lf 963853893275631750) (lf 936856480941473860) (lf 963853893275631750) (lf 963853893275631750)) (lf 15638077641) (lf 132507192074417) (lf 17047076892)) (node (lf 12013854883) (lf 16174948497) (lf 2056315) (lf 116559910223956))) (node (node (node (lf 1613957) (lf 1540219) (lf 1613957) (lf 1613957)) (lf 97318524526737) (lf 52232909938767) (lf 3342673)) (node (node (lf 5435957263) (lf 720660609083113498) (lf 5435957263) (lf 5435957263)) (lf 3825606689) (lf 2056431) (lf 17046945927)) (node (lf 14563877015) (lf 14832771213) (lf 2023651) (lf 139654889177116)) (node (lf 127005338427555) (lf 102762974726248130400632900) (lf 140204511772910) (lf 1080980471284629588))) (node (node (node (lf 1253511) (lf 81373255860236) (lf 1253511) (lf 1253511)) (lf 12148170915) (lf 1859779) (lf 3244381)) (node (node (lf 14027202705) (lf 12617809956) (lf 14027202705) (lf 14027202705)) (lf 8412670170696942895236) (lf 16175177957) (lf 1026937272333533268)) (node (lf 102264984453258) (lf 100949364581849158054887438) (lf 7852433461) (lf 139651802447950)) (node (lf 11879653541) (lf 52232775721031) (lf 3260685) (lf 1144046260572782670))) (node (node (node (lf 1812062219) (lf 7674728318260832927758) (lf 1812062219) (lf 1812062219)) (lf 9002857885867424759956) (lf 9076870068535266394278) (lf 3482023)) (node (node (lf 83418980732527781374738436) (lf 972885284268736580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5436416071) (lf 16175194287) (lf 139654889177095)) (node (lf 88521357582479) (lf 62127843434569) (lf 2023639) (lf 1144027566593130540)) (node (lf 12550758563) (lf 1108004270019068054) (lf 3162395) (lf 139654889177178))))) (node (node (node (node (node (lf 90119) (lf 1144052859253260390) (lf 90119) (lf 90119)) (lf 11068532859376786292772) (lf 12691760790363645214744) (lf 3522845)) (node (node (lf 10403045515) (lf 120955809267726) (lf 10403045515) (lf 10403045515)) (lf 466967) (lf 62129454227497) (lf 3539315)) (node (node (lf 954846693886673028) (lf 13289095238) (lf 954846693886673028) (lf 954846693886673028)) (lf 7047028805) (lf 17114718383) (lf 139649519812636)) (node (lf 87971601760398) (lf 1712335) (lf 16577798329) (lf 1144046258291081260))) (node (node (node (lf 1335443) (lf 16845668388) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 104576584816600607743361050) (lf 3227973)) (node (node (lf 96217938927759) (lf 120956211920916) (lf 96217938927759) (lf 96217938927759)) (lf 1126002723126591642) (lf 909387) (lf 113258757996572)) (node (node (lf 3825410071) (lf 13288325190) (lf 3825410071) (lf 3825410071)) (lf 1663115) (lf 1085498367919587504) (lf 113255738097692)) (node (lf 88253503491431971867082756) (lf 14430150867) (lf 2056379) (lf 139653413191782))) (node (node (node (lf 1171591) (lf 16845946950) (lf 1171591) (lf 1171591)) (lf 132503030833297) (lf 14832771233) (lf 3178841)) (node (node (lf 5436088337) (lf 120956614574106) (lf 5436088337) (lf 5436088337)) (lf 14161584323) (lf 2056395) (lf 17047076997)) (node (lf 14563942553) (lf 1062970472298791108) (lf 2056371) (lf 1035922482899238956)) (node (lf 1384489) (lf 119311307415701) (lf 3162371) (lf 139653279072356))) (node (node (node (lf 1384581) (lf 720652912501719052) (lf 1384581) (lf 1384581)) (lf 31339638464533) (lf 107598678076773038304280612) (lf 3342687)) (node (node (lf 10134659219) (lf 101166881374256) (lf 10134659219) (lf 10134659219)) (lf 127007486189767) (lf 15906676909) (lf 131950455947354)) (node (lf 51129237069845) (lf 114912858267791) (lf 16980549861) (lf 139652339318870)) (node (lf 15637881001) (lf 65427317907479) (lf 3326223) (lf 1144052858045300820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1022405085738827788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 103915460059277) (lf 14564384981) (lf 3277089)) (node (node (lf 13624369291) (lf 84672327663636) (lf 13624369291) (lf 13624369291)) (lf 1515577) (lf 16175145191) (lf 3219847)) (node (node (lf 1237015) (lf 118759873036376) (lf 1237015) (lf 1237015)) (lf 13490512069) (lf 62129856913457) (lf 116559910174748)) (node (lf 1297054836503805968) (lf 132505178595473) (lf 16443449529) (lf 117660227846230))) (node (node (node (lf 106501) (lf 15235153968) (lf 106501) (lf 106501)) (lf 8781442908838841073806) (lf 51133398294557) (lf 3260743)) (node (node (lf 6420178585566483398790) (lf 846777895082197014) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1135011022429913260) (lf 109412288176133264657432618) (lf 17046757404)) (node (node (lf 5972893717) (lf 14496284760) (lf 5972893717) (lf 5972893717)) (lf 14027415693) (lf 111830139851395718072385586) (lf 117653784674332)) (node (lf 99517413531813) (lf 14430134419) (lf 1711436586065690716) (lf 1144031965176578100))) (node (node (node (lf 204817) (lf 16846094424) (lf 204817) (lf 204817)) (lf 1080961229026328720) (lf 14765654176) (lf 3342681)) (node (node (lf 11879456911) (lf 103364831199264) (lf 11879456911) (lf 11879456911)) (lf 1613893) (lf 1941613) (lf 17047175301)) (node (lf 1270064574820999186) (lf 1062970471896088716) (lf 9224480056518695862450) (lf 131953073569904)) (node (lf 3825541157) (lf 9003002018649834406084) (lf 3211529) (lf 9298113889528636407886))) (node (node (node (lf 1646737) (lf 12617613324) (lf 1646737) (lf 1646737)) (lf 101716973740181) (lf 57731273252903) (lf 3457381)) (node (node (lf 10403111059) (lf 114361021104176) (lf 10403111059) (lf 10403111059)) (lf 127008023109831) (lf 1957999) (lf 139653278654564)) (node (lf 51129505521677) (lf 1071971074416656582) (lf 16443547829) (lf 1080990365010231398)) (node (lf 11745468587) (lf 135804250415303) (lf 3277077) (lf 8855473100950141190230)))) (node (node (node (node (lf 1597573) (lf 1022405086275698708) (lf 1597573) (lf 1597573)) (lf 130304007577741) (lf 14564368585) (lf 3375413)) (node (node (lf 9887580933094851559428) (lf 96766955749396) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 12416622745) (lf 16175145189) (lf 3441021)) (node (node (lf 118208171532435) (lf 15570796648) (lf 118208171532435) (lf 118208171532435)) (lf 14564270277) (lf 13577312605488510795824) (lf 126455514972188)) (node (lf 2617548835) (lf 1712273) (lf 135256306548920) (lf 17047175342))) (node (node (node (lf 1155205) (lf 16845832248) (lf 1155205) (lf 1155205)) (lf 1450033) (lf 1810645) (lf 3211601)) (node (node (lf 1187857) (lf 12617695254) (lf 1187857) (lf 1187857)) (lf 466993) (lf 1941707) (lf 131951999639664)) (node (lf 10268893333) (lf 15906513093) (lf 2007251) (lf 139653278367772)) (node (lf 8412526037914533249156) (lf 51133264076821) (lf 1139548161054572732) (lf 1144046258827952180))) (node (node (node (lf 79791760605869320014184452) (lf 16846225512) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 434227) (lf 843875) (lf 3490139)) (node (node (lf 14026940557) (lf 120957017227296) (lf 14026940557) (lf 14026940557)) (lf 15369543875) (lf 8389501029) (lf 139651802243150)) (node (lf 86871821664394) (lf 44535523106831) (lf 8389566517) (lf 17047175326)) (node (lf 11879653543) (lf 9003002017000365523092) (lf 3178765) (lf 139651801890894))) (node (node (node (lf 7379454317793767374980) (lf 103363623239694) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 134702591025301) (lf 128108608413863) (lf 3285391)) (node (node (lf 1220629) (lf 127555160834096) (lf 1220629) (lf 1220629)) (lf 8486466157489772093574) (lf 16175194343) (lf 139654083960944)) (node (lf 10478164980977407000588) (lf 1071971074416623758) (lf 974935) (lf 95669055078444)) (node (lf 11745452195) (lf 135804116066455) (lf 3227927) (lf 139653278367834)))) (node (node (node (node (lf 1597575) (lf 16845553686) (lf 1597575) (lf 1597575)) (lf 8707655931444491223180) (lf 52233044189211) (lf 3408193)) (node (node (lf 774698310208405636) (lf 103364025892884) (lf 774698310208405636) (lf 774698310208405636)) (lf 1126003273486450858) (lf 16175145129) (lf 3383707)) (node (node (lf 963857191877664902) (lf 13154107460) (lf 963857191877664902) (lf 963857191877664902)) (lf 1663051) (lf 132507191877809) (lf 139650056749084)) (node (lf 8338730055520019054755) (lf 1728595) (lf 1024123) (lf 139652339449942))) (node (node (node (lf 122887) (lf 2056380) (lf 122887) (lf 122887)) (lf 132503030849709) (lf 1576312102422495310) (lf 3375445)) (node (node (lf 2214731789) (lf 87971265249306) (lf 2214731789) (lf 2214731789)) (lf 175925618933792) (lf 1958091) (lf 95669055447084)) (node (lf 10805780629) (lf 15906513037) (lf 2023635) (lf 95669055635500)) (node (lf 783718705347707014) (lf 102762974726248130400632852) (lf 140204511772910) (lf 139652205330516))) (node (node (node (lf 1384583) (lf 846761401736445964) (lf 1384583) (lf 1384583)) (lf 12148170899) (lf 1859747) (lf 3342685)) (node (node (lf 1204243) (lf 96768163708966) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 1974509) (lf 139652204896340)) (node (lf 18143888236565) (lf 100949364644900102929465358) (lf 2072821) (lf 139652205101140)) (node (lf 12416524453) (lf 52232775720983) (lf 3162383) (lf 1144052857642647630))) (node (node (node (lf 9597722763) (lf 882783598598979598) (lf 9597722763) (lf 9597722763)) (lf 9002839869819446395028) (lf 8781695141208057757862) (lf 3359091)) (node (node (lf 83418980840614172431630340) (lf 990899682778251332) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 5973286983) (lf 17114718439) (lf 139654889267324)) (node (lf 87421577519247) (lf 62127843434513) (lf 17114783975) (lf 1144031964639707180)) (node (lf 12550758539) (lf 9076770979996205891734) (lf 3195163) (lf 1144040764490956900))))) (node (node (node (node (node (lf 155659) (lf 1144052859924349040) (lf 155659) (lf 155659)) (lf 11068532859376786292748) (lf 1549287205854838808) (lf 3178785)) (node (node (lf 11476787339) (lf 9530228750) (lf 11476787339) (lf 11476787339)) (lf 3825524759) (lf 13282160193960214593576) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 114361826525264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5973352521) (lf 16040714415) (lf 98967723868188)) (node (lf 87421510402190) (lf 16174948559) (lf 16577667257) (lf 1144052855360946220))) (node (node (node (lf 1597587) (lf 15235072038) (lf 1597587) (lf 1597587)) (lf 131403519221903) (lf 104576584825607806998102042) (lf 3260741)) (node (node (lf 113810124972175) (lf 9932881940) (lf 113810124972175) (lf 113810124972175)) (lf 103916399665325) (lf 909355) (lf 116557292929052)) (node (node (lf 5972893719) (lf 972891875030270032) (lf 5972893719) (lf 5972893719)) (lf 13893198019) (lf 1085498367919390896) (lf 1135020364117164060)) (node (lf 88255274414894044227608580) (lf 14295916739) (lf 2072701) (lf 139654084280432))) (node (node (node (lf 1237127) (lf 15235416144) (lf 1237127) (lf 1237127)) (lf 797232803100295312) (lf 14564335777) (lf 3211609)) (node (node (lf 5436219409) (lf 10335535130) (lf 5436219409) (lf 5436219409)) (lf 13624729795) (lf 2056363) (lf 17047076871)) (node (lf 14564139161) (lf 990906280788394124) (lf 1859795) (lf 1080958479173025836)) (node (lf 2751782949) (lf 134704738771093) (lf 3514795) (lf 139654084378736))) (node (node (node (lf 1646725) (lf 87970325725196) (lf 1646725) (lf 1646725)) (lf 11363716797751741530148) (lf 9003074085041039229124) (lf 3514795)) (node (node (lf 10403094675) (lf 12617908272) (lf 10403094675) (lf 10403094675)) (lf 118211393151171) (lf 2072813) (lf 17046741082)) (node (lf 51129237069837) (lf 131405666967695) (lf 16980549845) (lf 131951999451226)) (node (lf 1400875) (lf 103367511432038939215151174) (lf 3178773) (lf 1135024762163773526)))) (node (node (node (node (lf 1138821) (lf 16845471756) (lf 1138821) (lf 1138821)) (lf 103915728511141) (lf 14564384969) (lf 3326241)) (node (node (lf 7453250302387237781643) (lf 846764700808249364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 466997) (lf 132506789404873) (lf 3375485)) (node (node (lf 10256777027746147745798) (lf 14497054808) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 14027399367) (lf 62129454063665) (lf 117659421818908)) (node (lf 10805829785) (lf 1712329) (lf 15638143161) (lf 12483674202))) (node (node (node (lf 172037) (lf 11812167728) (lf 172037) (lf 172037)) (lf 1071953480082866318) (lf 68725718605853) (lf 3342663)) (node (node (lf 7600770206283894702214) (lf 891816090379272214) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 138551150198964) (lf 1958125) (lf 11678236807)) (node (node (lf 3825475609) (lf 15570108510) (lf 3825475609) (lf 3825475609)) (lf 13624713357) (lf 2023669) (lf 1135024762163740700)) (node (lf 125905692598437) (lf 963886882651390098) (lf 14020088513050675347548) (lf 139650057060404))) (node (node (node (lf 598033) (lf 2056286) (lf 598033) (lf 598033)) (lf 1080961229026295952) (lf 14497218720) (lf 3359067)) (node (node (lf 14026940559) (lf 12617777184) (lf 14026940559) (lf 14026940559)) (lf 11953868501719538221060) (lf 7584194661) (lf 963883579015348302)) (node (lf 1270064574820999178) (lf 1062970472298741900) (lf 2007157) (lf 138550143336572)) (node (lf 7046766629) (lf 8117540287063797563540) (lf 3227913) (lf 1144030867409764430))) (node (node (node (lf 1384601) (lf 120955675049996) (lf 1384601) (lf 1384601)) (lf 103915996995749) (lf 108203214782563847118798918) (lf 3457383)) (node (node (lf 12013723795) (lf 118759067680816) (lf 12013723795) (lf 12013723795)) (lf 7896134315035445444742) (lf 7584211047) (lf 139653412855910)) (node (lf 51129237020685) (lf 936862535504150670) (lf 16443416757) (lf 139653413060710)) (node (lf 11611234467) (lf 119311441649815) (lf 3326229) (lf 1144040763551432790)))) (node (node (node (node (lf 1138823) (lf 1022424877485293588) (lf 1138823) (lf 1138823)) (lf 103915460010125) (lf 1777877) (lf 3424565)) (node (node (lf 9887652997286160605188) (lf 882808890990297108) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 101716906541208) (lf 15638241481) (lf 3473789)) (node (node (lf 711652314142883974) (lf 7674737355146901635140) (lf 711652314142883974) (lf 711652314142883974)) (lf 15638012101) (lf 13577312605488242360368) (lf 131953073192988)) (node (lf 11208532131) (lf 16174948497) (lf 135255501242552) (lf 1135020367472984142))) (node (node (node (lf 1220741) (lf 1540195) (lf 1220741) (lf 1220741)) (lf 7583703085) (lf 16980353237) (lf 3244369)) (node (node (lf 1140973581) (lf 120956346138646) (lf 1140973581) (lf 1140973581)) (lf 466977) (lf 1941675) (lf 138549069406332)) (node (lf 10805780631) (lf 14027366541) (lf 2007219) (lf 139653412601884)) (node (lf 1368103) (lf 48933972254741) (lf 1139548160517701820) (lf 1144052855897817140))) (node (node (node (lf 1106053) (lf 846758103201513484) (lf 1106053) (lf 1106053)) (lf 417811) (lf 1876195) (lf 3539291)) (node (node (lf 11879587985) (lf 10738188320) (lf 11879587985) (lf 11879587985)) (lf 15369576645) (lf 7315693613) (lf 139651801792519)) (node (lf 102265185853586) (lf 52232238784527) (lf 7852564565) (lf 113260301598798)) (node (lf 12416524455) (lf 9003002018649834291348) (lf 3195149) (lf 1144039663502917710))) (node (node (node (lf 1006739467) (lf 12617629710) (lf 1006739467) (lf 1006739467)) (lf 6936804533563976614036) (lf 135805189808295) (lf 3408241)) (node (node (lf 46732801187861) (lf 12617973816) (lf 46732801187861) (lf 46732801187861)) (lf 8486466157489704943750) (lf 17114734831) (lf 139654889177093)) (node (lf 88521357615255) (lf 1071970524325265550) (lf 2089207) (lf 139649655078956)) (node (lf 12550791339) (lf 1108004270019068102) (lf 3277079) (lf 139653412601946)))) (node (node (node (node (lf 1204363) (lf 1022405086678351898) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 104576584825608357357961290) (lf 3522881)) (node (node (lf 1171471) (lf 12617678868) (lf 1171471) (lf 1171471)) (lf 1126003273486450842) (lf 8855486620552901755048) (lf 11678031900)) (node (node (lf 1253401) (lf 114362497499206) (lf 1253401) (lf 1253401)) (lf 6107553867) (lf 132507057660081) (lf 117660227125276)) (node (lf 1351717) (lf 5839167571) (lf 1007707) (lf 131953073193050))) (node (node (node (lf 188423) (lf 15235317828) (lf 188423) (lf 188423)) (lf 132503030849705) (lf 192420910940238) (lf 3424597)) (node (node (lf 3288473613) (lf 96767358402586) (lf 3288473613) (lf 3288473613)) (lf 1597507) (lf 1958059) (lf 139649520541740)) (node (lf 12416393365) (lf 14832672909) (lf 2023603) (lf 927836091842150444)) (node (lf 8486285992611741450374) (lf 102762974726246480931749908) (lf 17114808566) (lf 139652339548246))) (node (node (node (lf 1646727) (lf 693631314737446924) (lf 1646727) (lf 1646727)) (lf 12550824099) (lf 1876069) (lf 3162463)) (node (node (lf 1543675923) (lf 846777896155938854) (lf 1543675923) (lf 1543675923)) (lf 56630687948871) (lf 16175177901) (lf 1080981567373705302)) (node (lf 18143888236557) (lf 100949364644899552838074382) (lf 2007269) (lf 117658348109910)) (node (lf 15637749925) (lf 48934106488855) (lf 3211535) (lf 1144031967324061780))) (node (node (node (lf 10403029131) (lf 108861181181966) (lf 10403029131) (lf 10403029131)) (lf 9002857884217955877012) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 117110136283283) (lf 13154877508) (lf 117110136283283) (lf 117110136283283)) (lf 7047028807) (lf 16040911055) (lf 10603937820)) (node (lf 720663361889681550) (lf 1513254010252492816) (lf 17114783959) (lf 139649520189484)) (node (lf 1417261) (lf 1108004270018969750) (lf 3244315) (lf 1144046262049177700))))) (node (node (node (node (node (lf 548875) (lf 1022398488668962828) (lf 548875) (lf 548875)) (lf 97318390292621) (lf 1549287205720621080) (lf 3211553)) (node (node (lf 13624270987) (lf 846761402273316884) (lf 13624270987) (lf 13624270987)) (lf 3422871575) (lf 15638257893) (lf 3449251)) (node (node (lf 954862087049461892) (lf 13960183888) (lf 954862087049461892) (lf 954862087049461892)) (lf 7047094345) (lf 9372026984762097385646) (lf 12483674140)) (node (lf 1318945) (lf 14027448465) (lf 16443580633) (lf 139650057748532))) (node (node (node (lf 1597603) (lf 16845684774) (lf 1597603) (lf 1597603)) (lf 792729753094504590) (lf 1810525) (lf 3162439)) (node (node (lf 96217938911371) (lf 846767999477399574) (lf 96217938911371) (lf 96217938911371)) (lf 139100906021045) (lf 811083) (lf 126452897726492)) (node (node (lf 2214797333) (lf 13959413840) (lf 2214797333) (lf 2214797333)) (lf 13893197963) (lf 1085498367650955440) (lf 139651801792540)) (node (lf 125905692565667) (lf 14295916691) (lf 1711436586065756268) (lf 139654889586812))) (node (node (node (lf 1368199) (lf 16846028880) (lf 1368199) (lf 1368199)) (lf 1080961229026328744) (lf 14765719760) (lf 3227993)) (node (node (lf 9731956877) (lf 96767761055776) (lf 9731956877) (lf 9731956877)) (lf 14161600707) (lf 1663147) (lf 139650057412660)) (node (lf 1269787) (lf 1062963874826322060) (lf 1859763) (lf 1135001674701570092)) (node (lf 3288670247) (lf 121510330671253) (lf 3547567) (lf 139654889685116))) (node (node (node (lf 1253521) (lf 96766418878476) (lf 1253521) (lf 1253521)) (lf 11363716797751741530132) (lf 9003074085041039229092) (lf 3375461)) (node (node (lf 12013707411) (lf 107763951239216) (lf 12013707411) (lf 12013707411)) (lf 127007486173379) (lf 16980484269) (lf 17046757466)) (node (lf 18143888187405) (lf 113813078204559) (lf 16980549813) (lf 17046945882)) (node (lf 3020251171) (lf 103367511405016791359471638) (lf 3195157) (lf 139652338761814)))) (node (node (node (node (lf 1204357) (lf 16845488142) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 1777879) (lf 3195173)) (node (node (lf 1155085) (lf 720657310548230164) (lf 1155085) (lf 1155085)) (lf 3825639465) (lf 15638257865) (lf 3391869)) (node (node (lf 118207768879251) (lf 14765490268) (lf 118207768879251) (lf 118207768879251)) (lf 14564270279) (lf 13577312605488510992432) (lf 11677679644)) (node (lf 10805829777) (lf 16174948553) (lf 135256306680024) (lf 131953879007344))) (node (node (node (lf 303109) (lf 16845766704) (lf 303109) (lf 303109)) (lf 1071953480082833550) (lf 68725718556701) (lf 3457359)) (node (node (lf 7600842263877932630150) (lf 972880883672088598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 138551150198956) (lf 1941731) (lf 113260301967438)) (node (lf 5972959257) (lf 14832722061) (lf 2056437) (lf 139652338728988)) (node (lf 6641602578041397330052) (lf 1744981) (lf 1139548161054703836) (lf 1144039661758087220))) (node (node (node (lf 598041) (lf 15570108515) (lf 598041) (lf 598041)) (lf 1080961228892078224) (lf 120960776274080) (lf 3440987)) (node (node (lf 10805715085) (lf 107762877497376) (lf 10805715085) (lf 10805715085)) (lf 11953940559313576148996) (lf 8389533805) (lf 1026933973798649934)) (node (lf 102815008776339) (lf 1695823) (lf 8389566565) (lf 17047077022)) (node (lf 7046832169) (lf 9003002018649834406036) (lf 3260681) (lf 1144031966921408590))) (node (node (node (lf 1646745) (lf 666610816484802574) (lf 1646745) (lf 1646745)) (lf 103916265447589) (lf 108203214782563297027211302) (lf 3211625)) (node (node (lf 14161207443) (lf 120958090969136) (lf 14161207443) (lf 14161207443)) (lf 8486430125394151096454) (lf 7584211023) (lf 139653412872294)) (node (lf 10478164982626875818004) (lf 8781587041621250719886) (lf 7986798679) (lf 139654084149360)) (node (lf 12550774955) (lf 135804250415255) (lf 3162391) (lf 1144046261109653590)))) (node (node (node (node (lf 1204359) (lf 15234924564) (lf 1204359) (lf 1204359)) (lf 130304812884133) (lf 1777865) (lf 3522869)) (node (node (lf 11610988683) (lf 972880883537870868) (lf 11610988683) (lf 11610988683)) (lf 103916399648923) (lf 15638241449) (lf 3506557)) (node (node (lf 7895918115861830975622) (lf 891820484667686980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14564335817) (lf 13577312604388730732592) (lf 138550143057948)) (node (lf 11476983971) (lf 16174948553) (lf 134155989614776) (lf 139651802579022))) (node (node (node (lf 1351813) (lf 1859772) (lf 1351813) (lf 1351813)) (lf 97318524526761) (lf 2072797) (lf 3260753)) (node (node (lf 2214731791) (lf 846764701210902554) (lf 2214731791) (lf 2214731791)) (lf 401441) (lf 1958115) (lf 17046945925)) (node (lf 12416393367) (lf 15906611409) (lf 2056439) (lf 139654083772444)) (node (lf 127005338443943) (lf 51132995510293) (lf 9335178535360133824700) (lf 139651802677326))) (node (node (node (lf 1187975) (lf 666609716973174796) (lf 1187975) (lf 1187975)) (lf 12550840499) (lf 1892579) (lf 3178845)) (node (node (lf 14027071633) (lf 96768029491236) (lf 14027071633) (lf 14027071633)) (lf 15369674949) (lf 8389500973) (lf 139651802259534)) (node (lf 102265185853578) (lf 52232104501263) (lf 7852564533) (lf 1080977170870698062)) (node (lf 15637749927) (lf 1761367) (lf 3244301) (lf 1144040763014561870))) (node (node (node (lf 1812045835) (lf 7305793436785970806798) (lf 1812045835) (lf 1812045835)) (lf 9002857885867424759972) (lf 9076870068535266394310) (lf 3457393)) (node (node (lf 83417800140907063963435012) (lf 12348801080) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1646665) (lf 16175194319) (lf 139654889250940)) (node (lf 88521357615247) (lf 1712209) (lf 2023655) (lf 1144013272941756460)) (node (lf 11745452171) (lf 972895731106496662) (lf 3326231) (lf 139654083772506)))) (node (node (node (node (lf 1335435) (lf 16845635616) (lf 1335435) (lf 1335435)) (lf 97318524510375) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 9961593089371192508422) (lf 891794096388620308) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1126003273486385306) (lf 909421) (lf 11678048284)) (node (node (lf 1677910037) (lf 972886377472131142) (lf 1677910037) (lf 1677910037)) (lf 1695947) (lf 132506789224625) (lf 17047175196)) (node (lf 55528357437477) (lf 6107603027) (lf 2072827) (lf 17047076954))) (node (node (node (lf 319495) (lf 16845930564) (lf 319495) (lf 319495)) (lf 132503030849681) (lf 14832836817) (lf 3490133)) (node (node (lf 5435957261) (lf 103364428546074) (lf 5435957261) (lf 5435957261)) (lf 4765294659) (lf 1859787) (lf 117659422220374)) (node (lf 14563877013) (lf 15906414733) (lf 2056419) (lf 954857689606422572)) (node (lf 1035920284480454790) (lf 119311307530389) (lf 17114808558) (lf 17047175258))) (node (node (node (lf 1187973) (lf 84671790792716) (lf 1187973) (lf 1187973)) (lf 12550824083) (lf 57731139018789) (lf 3244383)) (node (node (lf 1812111379) (lf 12617826342) (lf 1812111379) (lf 1812111379)) (lf 98530627489893313900199942) (lf 16980484325) (lf 139652339114070)) (node (lf 51129505521691) (lf 114912858300559) (lf 2007253) (lf 1080981568917209174)) (node (lf 12416589993) (lf 52232641470487) (lf 3244303) (lf 139652204544084))) (node (node (node (lf 11476770955) (lf 114358739402766) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424645268) (lf 1908841) (lf 3424627)) (node (node (lf 117110136316053) (lf 972886383780364358) (lf 117110136316053) (lf 117110136316053)) (lf 5436416069) (lf 16040911023) (lf 17046945820)) (node (lf 87971601793174) (lf 12396716465226540187664) (lf 16577781975) (lf 1144039661221216300)) (node (lf 24741897609229) (lf 1777753) (lf 3277083) (lf 1144052859119042660))))))
set_option maxRecDepth 524288 in
private def p16589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x149240cc48b09e6148a317c6790c5d1b3e367886102c222da367c15b02ce216a322c3b50c891b360198037047607ac10d466b897a1492334c83d08be214230dc4f308f118360d283a50ded14de27b83890a41130e2bc840f0b1d11961c88520860711542ae849308c906960d283910605121620583f4873319e4335437f882a0f42155c6390316186430641a58d9a14bc29b861b034a126c25c83990a4a130c262848b0a12207c1bf858d0909068e02982ab0345191e33486870d250dfe423852f0a6e131440f80c30b26212c182812f06fe18d43428647080e10141d783d70d9e0bc401282c1107e0ed440c813d02051b3e42183d910991b3629785370c36069424d84b90732149426184c5091614241a78847103e030c367859310960c14097894105e61b3442180cb008201cc4b381371032209c40d4941908e212c18283d7106726a4202480f826e01ca367c8470d9e104403980cb101e0d5442646cf869e0bcc36680cb0d211a3e3678404898b1a3c2628592904f03741ee8405021a1afe32185ef8d1217ba348c41900e5172e4cb8650898b05042e544c38972130c021804906de209c2c684c50d9a1afa33ec6910cfa14aa366c84710860d4c40746bf8a820114024853707f61b3442583dd10851316022881a8733069430d83990a6e14bc41985930a3e126c41784c500e6050415b881e8c13062c30485f2898b212c2a08537098a12e40228043008e012440d822b10860fec1ee86be8c8b250407c86450bcf1a2c2f349418602101a419c51f0b1a251406b8833128220ba4a2c58d0a3e126c419882f104e01cc0a189418572207a413c047008a20cc40d8285104d214e06e810c8bab04e408a414b82961752411c419073201ca406c5570cff1a1c33f852a8f831a1432346d98c0a176e34485da8d9f191c304c6850c111b2634585d48d1f050c2e5c0d500e506960d2861b0972148c29085cb006e00e4429882308be20fa2e5c0d90a5e14dc2c881df0b9601cc4ae84b90a7e14dc23c80490b461b24429882708d6210a30dc537097214bc24c8521062e163a307c0d700e506960d2883a8b9714dc297858f028a16420d2c5370a5e06942c985cb0c1e050c40f460f8b9614bc29b81a50b22126424d8593133e207c22284c309721494423830301aa01cc4a9804310860dbc40783530d9d17362ea868b0be1172e0d28485856a20ca155c9450b9506960d2848b0932267c2d184850b9a20bc28f83030c1e0aac11d820d104607144a088268c1f0a4c1378823038a209c4ae823f128117360e381c9104e208c137827e890b12e4242859987221492242c5a31342267c0d2851f060616344258847060a08cc24c81e305161f042cc84c30a12203401580bf090a0d2421386d9075e154416c85a905821a3c42186910082186c15d812f00a60e0430785cc8db326ac40f80d5028201cc21986d893570c14097840713530e04337c6470c1f1a1431a448589860d1a181c4c305fb00e40198346834b14dc25c852f0a12148c290858f03be036418b814510a626a40fe8211041a2034411802b039a0bf4242866f0d16183c0d2826105290bf617e8303108620fc024803900e526a62d182ae934f010c11849a58dd21bac039499f8a7e12e42d1852f0926267c2918467041a0aaa4d1c14500e51f062d187c082af150429b89a282ab055c00e81549347103c1fc49a184220aba4cfc53f0a6e1584249859104de119a1eac23b09f208b21e6c3cd0a660f524cec2c705820f2a4cdc4d70b55266612f825d130516ee2d085030b7519063438640932f19e4336499585ba2102237c45308dd11b616e846c93270e141b74991862a01ca2fcc6890bf1173e2e780528b7f10242df498f89b61482338c4f90a4912ae33884aa931b13d42dc498b8afa16e24c4c1f50991261e0548370930b0b5c1a145bf87460fe21fec5350a920f3a1fbc69b0c990e9627a85be84970e941d38028848f092c0348246864f0ff429d83f6864b0c9c19280288ca70c7c4af45c58b8a194a4c1c323064200a24c0c02502a525fe11a850e92fb116422d80288b6b10dc27285b492f71a3c348867492bf13a44af4979846a144a4bbc0a903ea08b2237c2dd08dd25d625586510cf219c24b9c64d0d361a324b8c047037613fc4a145cf8ce6173a4b7c2c105dd09fe01b81d1032a06ca13ac2750a6a09fa04dc0330422026a0a6c5e702971a2c30340e9829a00140a540e781d2039c2a5496d84ae0a6a4b5c4f90136136c04081f7099125a601a855f0ac204224b3c035027a01ca4abc4730622255a4b2c1950361258e02482c5063e0bb24b0c30b061a0d0a4afc5a303de1322000c00700020edc1664957808e255a4aec04703aa01ca4adc0e502012566072813d0201255e0df802705e125560a0819092a70124188807292a30844127494f88ae16842bd854a929b08544a3494b89d208624a4c0cf0321251e019809a928b1a2c3074011808e00424a1c1d1008e06540df4011837e00440394941808e074c0e04003800e000c000805305be1724313c6890c4d24fe2cf84df0ac616c249ec31900e524ee071810686eb14141ba42e585ca00a213ec25704f9187622a84648b8f171c30e493985a600a249bc45505ae11a249ac5db0d1218c2499c59d073e10a420e493185820c2c2ae855f05b124be033806d049d) (ReplayFast.packedGroup 6 0x1564146825313f303d413349f784a6276a4d0c551134117662ec85ea849b019c12644038b9e100a078c0f1075a00840a944038c92100a2adc55b0b1d27d6075811693e712f415142eb89fa15fc17584768aaf06842ab846293e315442d449ef8ace16c24f6c55b0b2527ae0f5822c93d307ac264441f873e107a4f3c575082a163a14bc2970a95274e2de85b90a7a274a450c383063e13f445049e58aa626824f1c5750b7927862a985ac93bf094c2a989da8fd715c42b987ea93bb04cc08a49db88a615c433f49d98aa616a24ebc5d10d19275609c811a8a57185c29549d3897a0a6a10bc2170991274609a8114939f141426449cd84ae152a4e5c4d30a9e16b24e4c1ef12c907ee0fc81fb0495271e03f8946938b050403948a185d60daa2bdc487114113ee2bd84fb0b810f9626b805485b7163c23b83ff05b60f9231fc4ff08ed0ef607a83bd0b5a18fc34b49c385820bb24e0c417091e163a4dfc3a3079526f609e82948b5f0ed445245638322113226fc4df0ac616ba16ac4e105aa18724ddc1f5046126e604180aa936f10cc22349b5826e04524d9c02505dd26c60f1849c935f077c14a49ad87ca190432749ab83ea0a6a450c4e11141211e42388f0935310cc22749a189ae16b24c2c383063e13842198984933f020c056499b888216524c6c383063e0daa4c5c4150b2925c61ff859492d7140c4b8495189c215a4450c2d70c39214e4b985ac90470334058469b8c5e1942345c31d08391a2607581148d0f14042e046858a0216e21b6c4bb06d91a0e16082f08d03156c272c4e50d01002e00585c88d0310dc2d740878086021a33cc23911410e5e1cb88228cef00cc4b5446d8ade11b22d3c53b0b4d19ce01e88528ccb166c4cd4637826e0a52230c0d112a10b3e228846081ef00b407b42cd80620b3a086c0310599024e0158092812b00ac04a40fb807a043204fc02d01f500ee01d809e814300ec05040f9805a03e216fc04105bd174634d85d08c4b19cc31245d98ce617622f0c6730bc118ae33986368c5319cc31546238d0a188a2f9c6850be517a634285e88c3f1a1431446178c3e185a301c61f0c0518fe332863e8c03199430044ab8cf212aa331c6790ced185634386148c7b1a1c31e46198c32198a32dc6190cb5192e30c864a8c73186431c462d8c3218b2310c68b0c4117ee34585fa80171a24005465d8d121972295c6830a5519ee340852a8ba319ec29540538ba2014a2e4c5c900a516b62cd85ac8b57166c2d544218b3a1082212c59d084910762ce841c883f167420f44238b3a108a231c45108c5227e024889e90c3010c430438b89ba0e2a2eac0450ba919a61c286689037136c40d41a58b3e06921eac1eb07a90e962d083a492ef16844c649718b42262a0e8c1d112e1026e068809a92df01244b7496d8a0a25da2dac59f0b6925962d1896c92b707444b24959806a25624abc1d712ad24ee01a895a8377011c0dd41bd808e06f20dfc047037d0bc602482f085eb012417a42ef80920bba176c04905d90bce02482f28b7b16842de45c18b4217020e0c047038106c601b81b08547168c15145b38b3e16ca0cdc45b03350b2622c82c8820f00d40834103806a040a080c035020102be02180ae88fb115c23e4931806a24ea08bc045022d046602281188237011408d40b1808602c2055c043015502b602180ac820b00d40824115808a0452084c0350211119e22a846688f7115c23d447988ae11e223bc45708ed06be01b81ae836700dc0d942d980720b6214dc5a305350a762d1829c853f168c14f42a18b460a82234c45508d116de2cf85b68b63167c2d845af8b3e16ba181c4d90605170e01c89308017170c00545b98b4215d42dc40878156021404384c892cf0bc422c82c70a95251626081fb03f2152c4a0c3a9075600a245bc4c1116d191609580310c8922de25f808d12f90ae646688f505722392450c1eb019a034c11589430435227e16282ee90df14c429c858e90c3021c05645978b2e216e02483268717090c1c5484791ee0ae446a4827917a057443346ed8af20fe429985928dbf15e42af840b0b25165e2bc832707f20b1c177437f8abe0dfa2cac5950a5a165a348c4170d211b362c78591028a0a52336c419089919a627b831f06e11936450886f06a6227a30dc015002e054a1c5c4f707161492306c0350072211a2d3c53307d2164a1acc54f09a601562cd85a68027115c30d4011802206941d286ca80231b34413860d034a21340fa84f90b3600e4181806100be00d401b806300ca1b1c374856104ae09ec269854f0d52004c29d85390aee15e42c185850992004437686df0a420f4418d823106ee1b6c04e835f085e1b4c2d684f105ba1a543178358802707d412b82a3001e00340a981f504ae0a8c0a386a90a9e134c01b8561006a09ec2cd806100be0154009806300ca1b9421685ad0d2a1a3433c869b0cda193442d845700221bb4118857101521b4c177882108ae1bb42788039107a1514228866908be163423683f50dbd216e264854b06360e6c211484d8aea16ea308c6790c211b36413806104c2018c14a86cd056200d401b884b91b2227413188f4908f10541e64843863a24ca40ec161103920fe01a80370ac209f2413c1a5074a1b0a2d4c59b0b51186e24585770c35207e448886502c222ea40dc4f70712)) (q (ReplayFast.packedGroup 6 0x29421f9c3f3080111ce23981be8e1f1c3c0c54a9f82c22a6254ec31505b1289e0678946887b02e41aa841b0076289c21e4a9b817e024a54cc07701252a5e17c82de8c13048430480fa952b078c03945dd816a0d542ee49f582ea27d2549c075016a00ea548c30f05d92a3e0758118950305ec5404a8d87c20b7a35cc1dd12a518c61be86350c62188c2ed810d000e00ea35bc6b90d6e01ca545c2ff06f92a260728a20802b003c00b8072801b003400a8072950f039c0814a8585f20d441be4005800a024a4b4c10112d2039a139c5790aee0bc2082c10504d609cc2a5408184e2256203fc07f01021322541c355007528ce0bc8a508acb03945194435886a15942d94a81827227d253fc0c7128d0d9601980cf00e50d7e1af836509910da626c8536844b0d9c1b484c88443088411284c894fb0f7407d4a7b81be058c53cc12b07661c4638880f8944304fc51043d18746102c2af83d094ef281c07c4085810a08840574a7582d205360c5814d01f124f606c893c94e700c418085ce942f02dc50b4a718782068a04ac0bf0129068e09980e30205064e0c981a2902b00b4018881494df01ec0574a6d8bea03ea533c51f1361296e09d810894af04941ed86bf81f61afc200471382661c4a0a5c14b031506ce22a845b036528c61b182ee941b048407d49e78a7215141fc40a5814a0dc24edc83d076a21224dec45508ae017402d849c929f126429041b383b606ca499c23b0a4524ae0f182949237115422b806f00da127238bc3c1141508b625684b504591c5609c8a308e27038c08047118bda192c200462585820b621f9c6250c910fc61f883f30a951c3e30385e701ed1c360718133023111d623984750b1d1c2e06889468e1309740fc829a8d3f04ec080469d88d2077430e451d89c20b4c234451b8a3a146c2644687808a010c0c241fb83f61c622ffc3a1084907ee0fd83a50e291536279848b0a4114a62f085fe8a4f0a9c4f745018a5212b4293446d89b614da232c4db08c91076229846c83f71c3c34381fb083a15241cd87190a9a12f42808709063a10e438683a30d021c2c151871714ce051c26785ad12e6108a343c41d0a76170438c41fb883a14ec38c86870e221a341fb86810e2e10742a4839b0d3a1a7c18e84251266051c38581fb05451c463408717099e153402a47058b5a25cc345470187ca25ec4bf441d8e1e1c642ba841d063a1a1e343870889db094c2b985d0883b1c642ba87010d021c5c3878a570e1a0e84388841d09da1c1438985c5129e1a5c2b08a5a89db1c3c52b870d07421a0438b87190aea1c0420e87050ca2133c2ce845309da12ac0f2829a8e0b168c2128933028e1c2c150855f141910763408717099e1c3c52b870d0742167438c854d0a6a09442b984fb0e26114c4ed85d10c9e199c20e8933084e1c2c20a892b07951c063408717099e153402a868d07ee1c3c52b870d0742168c38887010ac2157c38282b10e1607bc2748a67123629b42b787128e03295c386870f0e221a0438b84cf0a9a015438c8575074214242d18573137a095c152854b0e02091c11a882a937b15d43828a6d084e10a4385841513ce164c1e781e3137929b634683f70d2616742a6841d094e094c33f4a578e3215f62be85bc940b04dc08d492b9256120452b492b859615341678a569237115c345841d0e120c6c50245af923616bc49549378ad224da535c48109da25fa534c1d90489299e21486810e2d298630a8a18840708d4101497f89a225fa388c4390e321a14384454d8a9a2984388854f09ca1c5a530c54d0d3a1a7c2708a670e2e15442a9870b0e0a105421982d7079611a41e683a703522982533c54d09c9299623f82330a1d0c0e16b830294c711fc4a84a5f84ae297a530c0ff1306125252fc27d04ee04f40814a5d899e16aa24ac4e106860d2c30e80d3092e12540394a5b94761c1252cc481059d295e16b871094ab126c0088072945b03b407785871459043e011801d021e283a2c5c2f105da258c5024585826e162c2c2811914a703bc076854a94a301ec0638947143a02ac4f4c31f0a0a27a2316c009000a0d4c01d82df0c5a178a527c4ff0451293606e809e949712b425d8346869b0d34259834494930d0419784c88557030c155837c948f04ec0814a4588e20da41774a438046007c0ac4373887e14921b6c36d06e5290618c831700e201bc14a85610b1d0936036824c947f12b425d834893d313a44f445d581d6175251eca0b020615840734a3b899e154c02a41238966131c10c402f839600bc01e81230b9d28e61b180ae946f0e0c1764a3581ba03e2519c3c3020528c61f68118945f15742334a2d8b02152a515c0e5020528a620781188bb3176407c4a278bc21982512c2c10d06121c16c45dd80ea00ec04986c90bb9288e07b8a0701f528861e081028bfb03840a480fb0be617f250fc1490ba717e42e94a1d80f6031c05642e59282283c1fa811305c9286e0ed81b09433094c1468264942f048450a80e10bbe17cc07d4991807226422b6c56d04960f42323c647059d285603c803a94270ecc07c4a118c3217da507c94107f10ef62a983bc8d070c2c3414a0d8982152a505c13f0211282609a811a816303240584a078bce17c2502c4fd0991280e03e81529403020c0a949ff8ace0a9c12b85b1096a0a824fec61513f7) (ReplayFast.packedGroup 6 0xc74584869b06b9263e18f8af888df15bc23744cd88a2133202ac4cf00a907760ee81b083f309740fc82a291f30c8456b446f89e211ba134c55901ea09a21c3c17f0106060a01ac561006e00d413d40a5870e029244bc897076e23e21b5c31f06d5252e0f782a5129513d6214842f0e55064e01f8192875713d44c742238196088c1d54abf82ee2afa58fc39f08521c1258ec48108392b5e26d8ad69637124c2804b19861e0bc2127c0d5049d2a5618c8a94962f10b4584467d84a6156433e4b15881e113210fc2e106d907160e98197043e06ea0c9c1c50325294e08d81150af2294a468c8ed11260ed447348cf919e23441da8890927704ec49d4b138bd6027a046c1f50119275e4f281a113ae1a4a4e7c1f5139d2c261d084390d152c06578870a8b33136c2cc4ad78b462c22169c4e105a529fe05c8a7e958f02e456b462d85f218b2087c059021d155e26d8b0089ab13542ab47e58aa62b1a396cb0b0196060a057c01d015d0e161c88349069a28fc1908a9d08c90dae1c2836a8c731f94215872c8acf18e439c44e58ace1392588c0790bf9288e06e8a229267137427c89328d7f049435f4b0f89760d2a2d9c5670b650f4e18983d289cf102422342a989ce0aa2586c3f90afe256a57dc3910a01021e27b808693af18541324965899e16b2293c45113ae272a0f9c1f315f512ae09b811884030a9c4b284b50a4d07060eb81c083ff07fc10084aa8cd30e14334435b86ee0d6a541c6930c7a0eea2d4c69713b1133626684aa84db09b42a5413382662a0a053c42f0b510236053808c9617060c0bf8083015d2c2627c8988960f243447e83b51139168618883268757074c1224087810e206a0fbc3f9064e15042a283ab075201240fb45038b42140c4c44b0591a6228c0b3886c95ff2bfc1514b03853213220fbc1f709912c061c2831f068d1c3e0ad870e8c2f185c34c45e98bd218d257fc1ef05612bf62a8859b073a2bb2421c43910852bee0dc8a64853f0a8c14f82570561107e214841e945310645144acf88522b3a57cc50506e12bde183837c95c70e0c5714af5885210bc3984af3851a099a23ec047009211f20a5c077017605740a5470f81be049c387450f89de143a576c45315d907de0fb81f300510b3e26a83990c220b3c10282cb011e0d32167c4d5059d0b4e01382d308d12bc600e810295df0fdc2114aed8ade19fa575c39f08560c742114ae983e606e40cd49c983be091209ec13d14550a860f78257054a0a8230ec2a5139115ae2b5861c95cf15e41fc4ae58ba2199a571c31f130d2b8625684bb06852b4618982d88b6f16dc15044798aee11e24c0c021130118e621587f880a7014c31c837c85d32b443ba425b80920ba4014422984b608a411881d90d392b7e2408802822f04e408b4add925e2b6e06a819095a308d43d24acf873e108a52fc0450086060a50dc0d9049d24e63fa87ed08721f5a34ec0cb049d1876270861d145e06a449c446988d21a740d7466989b613dc18f866906d6270c3128346930f14144c3427d83ea0a8a13cc25714be039413e8a1b04f1297e12b8a5f036201b40ed810304f12b3626e852494cb13fc1148a6508f12b260fa89649507038c08b4023803e008c0a94a558932295224ac55d092929d60938a7487e70c041f9414d824e0532082c13d020928de1868a368b0b115c2c249458b4625124b3c04912cd29fe1828ad094fb0bec5674a6f899e2b22304c0e10c1110f603c843c8adb04842b6462d817218b2087c061021d277607189dc948b0c24566460f808a183a512c0b9150527060928a7c923f0c5451243618aee2702191c31106c103f6191891e801f03f40074565827e1592239c1d708e528761888a44883b13c420e49ef885e26822bdc55d0af519ce08f867288c3077c230470783f61c1a055c0c70155270e03d8a7e937304ec515408581960212312c30b0c4925be0638a6e89630c2c4e141a5896206920e8c19503a1256e185896e84b700dc4ad425984b60962388c12b0e210aa615489ee9347077c4d1447b89fe11ea233c46705b102ae03d8a1d0a0a02aa4cfc17b133e14144dc499f82f6267a56cc07100d6091427c824e95af0d540504ad589660dc2569c40f064d284e06f812b02c6284a568c35506f92b3e1ec8404959b04c4203492581a22492565c93506f929d61db8a74927b12b425e821888e30334057408b83c224f2044c08b011213221b0c47106c20bba12cc2590051183e09a860e87e70fcc08649cd8b462732043c4db063e19a411080cb010d2b2611a83e512f725ec2894ac793c2094c4eb4ac58a6614ec2c945a7864e15e42d383f495871d8c3ac84390ecd08be09d8190844f08bc25e82268b6f12d42db4abb95760d0a1a2c345069213843124ac188b2115416c4a59899a296255fc0c9133d2af6067892580fa251a48fc09703e20232440c881124a0d4c48f4abb89d2251c1a64ab9829217e42f24ab785fe0afc1a88a8c946b047c51a4ab586da1a0c4b184fd06e12ace0b6807580ea2aca49bc4e1126d2ace05a809288cf13842334a97857e2a5a558c41b08752abe01882ff0b9d052e0a58092955b0c3c0394aab861a0d8c17644778aee11da554c0fb0bee192c2024aa78b9e2a96305818a8adb056c0c5400f803a005c00780230ad92a8e2c1854a86cb050c1b24aa182ee))) (q (q (ReplayFast.packedGroup 6 0xb0e18a82c305b10f2e22a855d0a950d2e2718a2e85b715dc16d432186420b220d3c1a706960f2a0edc1db05290e2e26e838b104214da415c4f9047616620c6c18d031e01ca1b4c49306d1209621685ab12e62c220c9ca610d2500ce0198192904300cc484481d806622620fbc03303ed096e019825a8ad700cc2b5460f8066183a12cc03304b1206601989a2811700cc045449580661252172c03305c9205e0198a0e902b00cc4a0480f80662512406c033116d1a460198690872f00cc1cb47fd80662662192c03306491f960198982849700cc12547a18066257238ac03312a500a6019802880e700cc03947058a7a164a336c18d0cd91bde1aa837d126a2a4a1d3c041074d1bbe09f8a3c85fb02ec17e435d88720d72374c55313ad159e2a88b1e8a832bd42b345278a9e149a1dfc541077d1b962d189ce814b0c7c052408d82a2023207bc11f01ed02b606680ac88470c3c211445988b223e236dc561139909de2b0827684f3158413c46d38b361f921c2c4db0709149e2cd852684071344101453f858228da1dec42f0779146e51286d90315115e0ba89dc81ef037407b43c9841e24921d3c0c30a7d0b7e08f80dd07c20b7c536438f919a0ad447a434b80660b5c1d3824b1306025c1a540ab870626341b680ab147d09ee2b0827a838b15841e4893080c7136c031801308ae069440c854d071e07144b1851a8d9700cc54a46c787c2182216fc5e10c5200ec00382de8d8703744e040ad86c602b2201c125080512161d1857909091af6019853b0b1e2b140f189c48d5300cc045851f125d1a3e0548505137514e605d8538877f04fc1df8a3c8cf30e8421c842d0e09102e2bc855f0815150e01985431332262231cc89d02ce21aa31bc021004a0562306c2b7056623222fec0cd147107c627481f1012e086a2e0c1370c6e158452944f3824a03ea272c03300e6268c0f0859089b313642498a2e891b00cc022880e88470fb438a802505e10f962a8842910a62b3a1c7c4db09e60e3c2468520823704e41f6871505da0d8c08d80eb030100ce01989e30d850f561d0842286a70d4c43c887b06a221da0fec16111790196347818a80c713cc1ea405f84a6017a030c5770916163a02fc451101900ce01984330c1900ce4268032807315442678b1e80671a0435480330db61bdc21786c713e200d64fe8692806700cc27286f68067098436d806100be00cc01c806300ca15442e081fd07ca1b2c346825707ee00d435486e50d6e09f40a38acf15d60c6c369898712da155c17b45c18d7a170436545cf90aa22340ae88868b830a9441f44c7808e010c26384bb046116c60a7825f04f9167e2cf85a305590d4e2d8891906a6245a2d8c35706aa24522a2c04b009a03ec2fa862905bd14fe17c85ce8a73057454c4531860a0df4337840089eb13d431c452981c21afa291c36312b5131608f8a228983106c1f085fc897f0f1c4dc44b7959602e450a44af826a27d2230c61d02b1117e29c84b70b82004222dc52902910fee0928aa886df0c14202434795e2251a17ec16b0242062a138c141135d09be061818a845708544e141b38086011c118401180220a0415988251056115c22d81d3037d064e0c98047096e13044d381938a8e064a01ac0350d8d01ae26784d30ff90046418806b002206cc20a886e80e301bc03882948367264c43741b1869e256a008c01100d612bc0d984b70a4606c429080d903be14e4520845510de051413889a480230044035886e802306cc03584b7095e004418b85208023051417e81b300d612dc257845708b6116429885210a4616c40ef80d9037e0054006801100522264377882508d621020c9c19304f906ce11581b304de20da17ec06b10a10bde0ef8a1a84e3214441e845f104108ae115845708b6077c0df806b0a72151c29f84550a6221bc20b840f12ce214441e8821104a2104235845f0ff508ae0358539096e130422a84af08ae1164428883d104220ac22f86e90ffa1fec286823510de21143bf87a1028a290433c895d104a08ac2358a311081064e0a7815112f901ae41b81e305fa246c22a845713620c644de806b1322064c230834683270bf44de806b03c6246c4c8829504e209bc130845508ae26c418c82f70b1a116c0df882106de21144158815018a21244128817025608d40c9436f85fa26f403581e3123626442c6854506fe20743f042fd8b1a299c4fc82fd0a7212dc25f854508ae011402180490dde0dbc1fd86d7132a1b8217ec1e314ce27e424c858d0a7212fc2578531089a0bf42624a67896e16624fcc45508ae0c6453349db801a251a409c8131023059c0ae8810868f12fc2578346903b276c40b41bd83ae06f2409c81d1025189e31382de939304d40c8449d95be1ffa035c45508ae01ac034849c93270c4c56041b188aa116c10681d903610d6e27c835a8ab7103c2ad4865932622ec0b288649327057c0b5885e924f249c448816b10b1249e0b4892681ab03544e4492782da219214ecaff053924762568ad48817102c2c749098932126c039488587060db243fc87f06ae247235cc92712460d4c442461789ee0124021831f13250f56245847686b7137411d83d50a4a02741ad4037806e1ae2176c30f0e2a0fb401282ec814f154c4fc8617014d23ee09285fc91330124556469b91f622641da890886bb) (ReplayFast.packedGroup 6 0x198c26b84330dce105411684470fee0ddc277897884cf105424841f38722136c1a440a7836a1eb43e987e704a60a343cf85b103ea1eb405387df0866154c3738011045a10543fb84ef099e28ec34a8693132e198c30a87c504ce1fd407981f307fa0ac414d409d88721674278809c89231b9c1ac85ab0fe6109c49b82d703520f3400780ff0929069e2af8415086624dc16b81a688f30a341298a1904ce0674079843303e624dc1e687ed0fd20b2c52c41f38aee13fc0f9865888df10b41d084cf0a4e19e43ea43e78cda228a1cbc451034214aa0dac68103690d86466886b02ba2302171c5050aee11f4171435d8ac20d72171c50505c606dc0c6434d947e0d34341898c836f06dc2488478836b06d43428360814b13dc05284db071222ec3368a5508d90d860da8ae30f250d76148859286070e0c42841e5882a26da0dac3e7074a0f9c3c983030f8d027616e845307421a2c1ae88b50ca202740f28997036a08c2181c4f90f7e1ef43db842d162e171434b89cb0f8608f62498464845b105427c84db072216642db894f047a0632051c7d506061f32030c013036e0d8403084190d220e5c45b80a304590f9e2ab83e7109a1e421f3c55707ce21343c543e78aae21343c784cf0f1220943c64287873a0b742b786950d26265c3208afd083a11bc143847f12e20f9a3e2cb1d083a298c3f945a9920223fc1ed88ac8aaf1ef43e387b70f8a133c41287be80170624005436b8aae1a0c1b544e1874210e42d4868a88d3138423448b989fa11e22d4c5c50b51129e2a985ad0da61a342538aee916b0c744ba8b088ad3114c369446985ae15a423444b7817212da44cc90d11660f6c48841b5836a11ba28ac3770a2908ee27c823b1599225e44e88c91199209e41388c6912b06dc527416b90d605ac487483d907a2312447c58d108d222624188c690c7034410789da90bb230446688c902be22741e0890e90af22640c044bb87c2240a259c4b309761482338c53d0b2108b6116867089930d042644315862a075a056c0ad00422aaa2c4c58915451b6615b88e48d37121c2b5463f81ba1afa1cac3950d35123e36c8a1485c7123c2bb82e30c7d05ae0b588cc872b225c1d883b311290a4e49488b507ba24820cbc1d5032d0a461498290812f025c164416781320e54292416182ce223c43181611171059e0b3888902ba215a0b3c16702b62172235c923125a11ac470452589b6149245dc04300920db245bc23d047e01ca451c241048601ca292ca4b0a490a46148807290c32184110488b899e25ec52e41fd83fa224a28dc0790a3521fe15b88b68907228c44942cd89060b32002c6050c0e17bc364800501f521b60708a0c908302dc0c5451b8186146a0a7c14f1081191e26986468a77047c526436b89ee0daa1dfc53b077d156e2bc855a8697125c1a54403807a100a432c29702a9132603f84c890bf060c52f80eb00511f262d58551150506161b683ed03091c8631b82ee8c1b183445d42978b460a5a264c4c9128d10ae390842b085e10b43e4484991ee0acc47842398e5e1cc421c8726846f08e411b8072869706b41a547d190ca234c436815d11851f2e19288c68d73212443f86b88e4b243c44e8169119910ae39087cb08561f42390c7210e4a10a439140c58172031443848518866112a40fc92716090ae615782b8817b02f405f88ea8c7318e446645bd903e214442f888a8b7316f42dc853d13e506fe1a881be9157133c4bd80549147059c433484182a2097401441bb91562104451815f1115065e0cb81ba9193056c46044c989d2082c2644813902623ca45dc8c7116f0ad447148ab9082056c0b488c29083210445d48a582c221aa443c4e90439217e0b3885e9027236c23588e883db13a40f6821a895b12b458744e581a21392408c8ef11260edc47347e5853e0aba192c89302b622f2168c153064a221a0ccc943033209ea164c7e505a20b22091c12306e1202e09f8a2a9013133c41248079026202c408880702b62022109c2070426132210bc30f05e50826104821691332a3c0c1489191560a2446e42c98052092c164488d82722a3a443c08306e121f6061803d02422abc552487b81be053243cc2c10b1521de02381d300e514e645e853910cd09d60ec81df04e90dd619283748863106c21848598086031c039451783b2077c13d45158a2e127c28a4773846a1dca323c3590a9e191a42ac049061601ca429c0e114ad04de09b8a8e8d7708d435d44958fca1252367c673140e28d2283c5070991173e36785ce90a305740ad885885bf0be41a882de90931ae41aa835110f907f60fe886685a30b4401448458e0e095c29e85bb0e3d21064698163112120fe1d089ad161119663f2895e8caf112422385478282035c36545438a8e150a20fc429083e25cc4d0426d8ac209b2311c0e51405000617f80bf06fa18d431986230d920004049410d8862196432b86230bf204340038148837f0be45464199833206fa1e7c06f02020f3a203c305080d075e02381d700e520f6452815b11a914ae29582688f5f15542ac87ae88c71554231483790d2226c0b388ca906315e42df477f87b60fea2d0c5790b42163a0d9c4b5095a06ca006c00d002a05622dbc391135114de2b08257054e16da043c45f010d138e4f1877e88ab019c14a43d3890213521e7c3d3079d)) (q (ReplayFast.packedGroup 6 0x77c0b883270092113406c830d00e611240c485790b1e0fe428f83a9049a0cdc194832303ed020e2248437011a112422680610af207e4088808302f6067c0ab89e701521c2408482b082230234224844d00c2022c05381f90b9e201c2cf82ad056207bc084811112560a8c29a84c28213010c2bc8189064e0fe426183a902460ca450e8208811b112421b8449089a018404580a70af207e40c0818302260444034892b03b604242be84c310de14bc299853507ea02340a88391066e057414c863883cf20c40f3840a83f3113419c844883cf044449541e1860a20ca046c2ad0c7101ae156883b011a01aa048c4f9116e0dca045c08b00c215e420789ec8117018404881e7008a044420785a70b2a07840458311031a2c520f8c5350e09079e0f38060812301843068579081e079c2c981750a6a0a74156809083db243c435816d113907a6460889d02c6243a0dcc3390c7102a631b8a5f070e060c19380a906c60c340dc41699126231c0b488ee83cf103c37641d3896a19aa0e8c26311c506f644882830502229a0dcc57f05dd069e2d18b02833f0c9c0248816831314b429983f882fb0d5450a40a78e2615e4053417182220a520aeca5f044e066c42f82e504b60b14283414f93d60744113412383e207b440a410f927a048a053c5bf014d042603887a0820f0c141be866f06dd02a6521881702260562053c109020e282c08740a58e12290a051c90b07ba22c204bc5b9036901ae03588c0812323d415988e480d301a422a408d827625a2035c8a5113900ce10b803280c70f641f088ae80c31a04005c0110d0a002a008c00b014a06d4005801100c6187403087a680c7004400580a5036a018c0da806b0f3e10b412382e90ac20d3c47781890d32171c3d2879b0d821b143ba8091028e023446382bb08820a0414585930b2a07e446d8577037902360a38187064a05743868867138605f2035c61d03690186054896d00c21a3a031c0a912da1a3c30e8061925e074c1278856802300440058ae30f4d004e20b88188023002c571800b00220294009842d0b3601843d987ef1002154c4ec83a100d50186031879a80272b8c3cf4011801606d427e857708fa0184005801107121534009848b09ba247411185008023002c27e8011036a194c158824705d22392035c69304a62bb2031c42d0742133c2b987a30ad21e1a030c5b101521a3c17181b900c2060202fc57300bd01860a8885f05ce0dd2005c9e3001500ce4ce82f4801706d4053806100d600cc2d887f10fb60e8418e8439011a095c13e814702a210943288997001613e4232847f083a018c401400b8fe20e843ed8439063a109432a86030c9e19442ce8997100a025c27f861d04ae1bec0fa869b0aee002c11486db0a822ba412587e2812f1bec401841d08fe15ac24e400b8ae618743c28805046a134427786410cc60e6412b85610df61be437a81f509fe0b6c34d857708fe1ffc11486db0a2211442668ae906f20dec0f381e9049600a43f182bd0aaa118c33f81ff033e09540058170811b1ed43f887db08720c741d086fb03ea167404682b1053e26ac0a38535029e10942b982d30c9e017c3ff408d8fe21ed41d086fb0b3a13a42b9808d0c9e185402f89fb0ffe069c3f1408d89d21fc43ed8439063a0e8437d85b1161210942138541028e1f8c13e81f90a6a15243fe8543079e13fc1798097011a0b2204ec415088d01ae3d38061814e06d414b806b00c210b412b827d0f9e18743bd809d0fde051c18e84d707ca1f74370822c813b051c18e84d707ca1f742778a5d046a1a3444583f706ee10841aa8433110605dc225406184ae09f40a3861d0ac200cc21680a3162e171434b89cb040613e410284e30dd6135c030809d0ff5081627c823c840710b430e818994ba19943c140a3885a1b4436a877901221f640c485c50d2e272c4f780a283130f5418d8ad68123135c21682350cca1a5434686970d32184433183f70c02171c1ea84a90946080c102897f0a260734048830700a606240b78129057501ae0da829703ea029c216806b053e0ac40a389ab0e12094414387ab0f9e1dec18e84d7051a0f9437487dd08d21fa2143c9ab04a210b42ce83a105362c5c2e2869705aa15cc143429b874210b43d4877909ae15cc253406b836a029c14b806b0f9e1eac14d882b0fdd0a6e2a986e10b6200cc27784cf14761a5434983990cc618544fd87dd082a11e2035c2c7162e171434b86510c5e10e418e842d00d60d6c499849f09e2122c4f087b080d72c5c2e286970c9e1854216829b13c2132c267806b0de6069c4fd87e0858f1ea42a986d7058e1f6451d86930c2a13a42b9825313f611bc0d387cc85ab19943bb4297814e0a5c16a879b0f2e2c5c2e28697085a19943ba42d5836a1e5c152879b0872244214bc0a70f360a5c3c342c789ba0e8421682c7072215343eb84530ade1b4a163c6d709a61f541c884931636157416a83e6853720243d94297885a13843cb42878d2e154c4f084a10cf5029e05387f884cf15641cb40a7836a029c3cf861d0efa099c3ef89ef0d2a198c12b827d02a22b242d887e70fa600442d182970fee13e422c806308ca0eb43fa8589050d0a5e37387d300221584277897f08fe15ac3f98a6b0fea13fc2bb8477052e163c1638a9084cf18743be84d704ce18743be87d30d2a) (ReplayFast.packedGroup 6 0x1f3200dc01309261a041c88091074a026c00d80590c2e09b454e8525008e004456d404784da005c024804304721a9402386a281370e442264063874a13e42cc823f0122004c1c8844d00c6044413681351041018e0098493105619a40488391089a13e42cc823f0932126c0fb84db0d02069428482f30136002c56181af15b62554504811d0276018c15782b103ea066411840639216018c434890510e602d40f0409b8d56063437f40918026124c1c28499072207dc26d8681034a103c20c85810b0e1104140897706d6026c38386ab0121026e0058297158603c40b0404786a619341da8880802702bc57d83910966011c0f980d109b60d0c29084f9013a026c517801301aa090434882710b29035656c8295082a0b640108a2681370344091401387222bec26d852109f212cc02381f301a202742b080130a7a0d0c06a809b0422008456c8295082a119a009c58f0026164206ac09d07222bec259804703e6034413b81df0d22111a04ecafb072212cc02381f309b60d0c02e801b01aa28bc04e82d881ab016402d805d10c502be57d83910966011c0f984db0686113c20c8415082e02bc02d801b15a2218c26c40af95f60e44023844f0832105c45184b303e6136c1a1841501a21a440ec8a2f05b200843854047808e16540578059028200e2057c0470b2a2bec05784c30ac226ba057cafb008e0e4406a824309b6148427c83ab0d021c1c0088562808f110420b8419081e10cc1c884db0a4213e457d846d075607dc340804701a221dc10b870700222b0c35a88a3124a0d1c0ed80ae842f11042078217010a005c15980111586186c41e4047888211b41c881f7081e085c20b843309b6148427c8afb07561a0452582a3010a016c00d804700ae005c16c824509b2083414b82b38d4e08e423542a387220eac207868109b6148427c870700221d3214bc011158620da06acafb09b6148427c844d01aa266a14ac59501aa113a10ec3b30801025e04b821c84f300e42244113822619ca136c04510b501562a78054843b004410dc06b0a6e06d2107c38309f60d320fcc43307060c7c0558371123a258425c84bd052a2b820f3c12501ba19cc1d98a7683a7223c280416789ee0dc2042c0850072105420789e302ce169400584270e621cbc394855103f21a341fb88430e4e2b8c3834167810a00e4207816713c6074c20a843f07fe133c21386ff0ece1d8c3ad839f0f92209407980f50eb21d4430e8749046a1d3c12b85a303ea263c282820f03ce22220b3c0850072103c2d2816713c6002c39b4167881e0ffc213876f0d0a13ec3f5875f0eca1d5c0b3876a83a700e420785a50196002c0b8c08b0e3d032e4f18752815f055415788bf1136232c0ad86fe810b00e420c8417082a032c451808506d219a2042c0390832105c06588a3116e02bc20785a502e2215c3968085151e0a7a0b8c3a50e9d059e16e8170819700e420c8415087e169458d80cb087e1404207858d074a059c561884681e303c414b4167801608e442340af8072106420a80af06d2032e1c58668815f00e41d28419082e1054207843f0b4a136c04881670ea6215c39680cb015e28a20b3c4db034a14040e98b1b0b1a160441082b90132059c10e821b058609b415642338872159a0ffc7730f3900e621b8038814724fc13c89fe8117213438340638b52018c051403993c600e4226808b0e620e4c1c680a700d61d9a045c0390e6200443b3403981161ce42268391011611341bb8427007210cc1c18393071a0cdc19c87290e6e1c9c2a884cf09de07e453786950d261c0c33186150a2608cc38c81eb0436067450c80a70e3502a620586df03c602a201cc08b089a10cc1c182390e521cdc01c8726811711341c68393011607fc3b8429b88be1322109c45f04250a5e22f8864852b117c43c426d88be09b2146c45f0b810a2e22f8aa0850f117c372428388be0efa140c45f0ddd022622f808884b7117c281425588be27a2127c45f0db501fe22f807e849b117c1af422188be0882125c45f146508f622f8a86844b117c112410588be0412116c45f07e108a622f8a50844f117c2c5422388be28b2107c45f1491039e22f80e68413117c33b420588be257a101c45f0a95022e2268391071a0e4c1c18433011607fc3a9408b811607fe0358011014f15e41ae408b88be0ce4198837703fe15e41ae80a70b7a18e404584eb0eb61dbc2a888cf056e22aa0ffcac30eb61d6401c876e83f3259439b41098ac2095c08441f789b615320f3c5170d39008e01182d083b712f414f41b78b7607ea0d7c45f01962182054c0a90dbd059e1218166834f13fc0db4065825e01920cfc3db0805060605f86f682e310e441f400182da000206cc0d9062e20620aec17913b9055e0a0892a8247083c5344017802e01640814113940e14ea045c3370652069a00fc01f035d020e4b082ee80d701840458083028201ac495855a80d701842bc808b01060504091840f031e0444022811302ea05e4495880d098614d414e806a8247018404581e7014e15e40418141019e103c0888175135e24ac2be84c30a6614d42ae83f5053a18941568123072a1eea091c4430a0223944838913160e14343dc41118af20c9c0c483f90092168435e4109901e0a8a054c83108161214188848c8107020c046c40f00c1020e030808b0106)))) (q (q (q (ReplayFast.packedGroup 6 0x3840048027076623b4478841b0166219c067814301e620441d78163105e207419f802b07ae0354339402b8582189418982f10962089c2e1848704e6164445c81a7032d009e477811f000222f4070816301f217b432d801f886223c2000c00911d60004473802710e2031404488ef003e00ac449808711e2111c16f88e90962102421584df0c4900ae044800111ce0024015401f8112002400088e7003e224c015c565088d007e1a7808911de00244758027018a21c4015800111ce00f4417802d023e037401b8867019e2af400f832d067e0dc44428447097a0c2c1608855044e070c1eb840900a6044c3128307035a23cc46b801b03a10226015800111ce00244758441097e23c4476889307b60c1431f402780560024475882f019205dc1458abf10ce0d3c11780bd1126047c06e802711d20be404e808911dd02760b6837d0bd203e2044c00911d6009c47482f902ee0324117889301ba00ac22088f111da0f8435f402782ee03241178893001220bc1458abf06ce009c433843311de139c0b6820f0dfd009e00088e7061600240138344805700044738009105e0ebc4dc8893004e23bc1d988ed062600ac0bb828b157e0c7c1a280aa80570ebc4dc889311e200244758871018a0b7c474800111ce0ebc4dc8893004e23bc1d988ed06260024160802b07ae2ad4548402b875e009c00088e70c4a01244dc889311de0ecc47688f110e200244758355018a0c4c33985f10bea1b243158ab315ee219c479849706c9009e4dc8893001223ac22088f111da0f6c01388710ce617d43158a7e804f23c44dc889311d620bc1458abf10ce0d3c05e83db023e041a000c2cb005600044688441102100060158893023e0024475882f010e02241458867017a0004477844111e2009c4764089801223ac04382ff10e203143184087869e2afc438835511e100de0b685d9156500ae47889b9075e002447582ff024621c406283550c610026222844311e223b4477812507b600ac47383b106021afc00483f2805723c422288ed07b6110c477802b11260cd4433816d03cd00ae04e82c1088a23b4478844301ae042c09d88550056048c2918aab117a02c42bf88530b7e0c24312848911e500ae478844511da0f6c092844311de21c401588bd08362c440b280868057027406b813b10aa070c16080490886111447688f1105e26e4072893b075e0cd4433802b016a067c18488f30cae0ccc01b8315064602240148259033609dc14c8158813b23c422288ed07b6049422188ef11d20bec04e8893026e26e409183af10e21afc20083570012189c321413791e21114476844311de23a417d810b064e0f6c45e841b0a521d74395821b09e9048e0728177140102761ed809c81e3231c225809101e104561608aaa81e323bc45e88f10836231c040810b01e20e0c0bf89e3158503c61eb886d01ab17c42fd80e8816702f40b28077143e024a058c3af11de0f5c47683b111ce068c45488f10892111c4dc8335117a219c057c41b02ca01dc47d409d876618fa04dc8bd012321fc04d80911126105409e4091830e026c22588f1013a024445480eb14510276093809b062e21fc04e8081015e04dc45484c501ee0f842f388e90c0e01240c580b3052102be2b0882f07ae131445483e907de2114101406591da02040bd8871016e019204ec26110fe024445480eb0136103c255409b830e1122048c87f12b2224c04080dd012219cc1eb828900d201c446d87a1028a23b4361864511d2239c2e184750d0502464498127010223bc2f885ef0bce181451a826f102223ac17e8087866a219a040c18702d223bc0af88bd11ca020443f407f905e27741148482805f048409388a913ba224a00fc14111c604d4454814311da04ec449806d019e00bc475844311de23c41d983db022619cc13185f111ae179c00f402f80da04d40a1813b0282047406788ed112600bc1d988d1067a23ba017c305018a238c454802f11ae01fc00fc53b04c223944a68215003d01fe2f6864b080d00be06e802f04c62c4a031c0e5008f01f42308abc804f0f6c298401b83c61c52009c3910026126c24c80270036103c58a826d0319006e01383a50036004c24c849b0d02002c02384190b02161c35584e50b3213e4383404787221aac0c6844c804f004c1c880270b0211340d2801b00260e9401385790b02018c2c1839103ee1a04023406389b60c7c27b881b00fe084c38540479412033c1c88447065e011c55e809c808f2b0c0318848804f009c1c8844d0122009c009849909360e440fb81a5010e011a048c027074a006c0098391034a0244197822902ce113456180cf01362af430d806310420504424409b804e0e441d281a5089a282400d80cf002612640fb8681129201640a0835d0136027610489c70fca07040de409b847602743c940918722009c22340638a32084a013c01b0026126c24c84190b0e103c1d28391004e0d94272881b1586074a013c3a50036004c24d8499083221641c886170dae012435c401b8722079400984990936124c1c881f70d0206940488063074a026c00d818d010e011c013813b148e2b6c0128a9d0a49011e2cb828d026a04544d985a6804f12642498047153a0b0c01389810f26027412782570542160c0ee827a813b0a740ab81f0808f069404381f705e602c456186b90b5e) (ReplayFast.packedGroup 6 0x7c0278009105e04b4093802f00ca238c449802b8812009e1f783e90209008e00088a9001212bc04888c6803f002401188c70136009c1c18023118e0024040801f11da00ac01f803b10e101fe20d86fc807f02dc247884080570d3c00f88ed005600ee20780011152007c4768023004e23c408d80cd062e04e40228119003a11c4426860d0d961e84409847b127100ae1a7801f11da23c400088a910e20d5c17688e8804f00242258023803e23b400488ef000222a422288eb11e2009c20483ed11d20d44011817502f206140d188bd1126106c0b187228047007c476844511d623c400088a9004e0fb4474835105f20104206800911de0114015841b117a115c0118893157e00b443880c506fa014c31981c30d920d945598866804703ac022836d0192267c011402b803e23b422288eb11e20004454802707da23a41a8800901561d52013c01f11da23c422288eb000222a400488ef095e22f420d802b1126058c06f802702f221c4062807906aa116c01d402b80021c34454401f800222a400f88930e1a00ac00483ff088e035c00088a9003e224c01bc0a90345007e1ff80090892007c00488ef07fe0004454804511e2195c4798309006e0f5c53d88bd01d605d44da4037801223bc00088a9095e22f40b18a1301be106c2f285f9140a05e40a4807910e1007e00488ef003e284c45e802b00020054454402b80120ffc224401f87fe002422488e3006e219c00488ef076617b43258a4511e617ac00088a9026a033c00f802b0632183c0eb81c311b600fc539833511cd007e00088a9001223bc1d985ed0c96196c026821d07ae12bc45e81630012007c4774037801223bc1d985ed0c96179c303865b000222a40158037009a02ec05a821d118e21c41eb8179015a23c41ec88e8806f0024477816d000222a40c588c7002a23c421888bc80570ffc2238009800222a400488ed088210fc53888c711d6224c01b87cb00fe21c4207802a80ff05ec03f4037801223b422088c7000222a45388893024e10fc47580c311e2062c305862b006e0fb454288e8806f00244768441087e23ac00088a914e2224c015887115021f2c46380c3024e062c305862b11e2021c01b834f047221344b74087800222a400488ed088210fc4758a71112600ac4388a810f96231c06181270316181c3648538806f0cf454588e68057231c4788001115204e40158a8f117900c60da8011040201aa015c12702b6146a013c001141222a2004c001115201141ff8039026a002400bc1750d1100260048001115201141ff80390886005c43388eb11e2000445481350bba21c406481790321005e00088a9008a0ffc01c844311d60c14417824b10e222f4478800b86aa12da004c001115201141ff8039088623ac18288f1105e002c125887106aa0024075807d02ea054a005c001115201141ff8039026a002c0bc89dd0d1207f2005c001115201141ff803910e2002c0fe801581d605d44e8400b800222a402283ff007223c422188eb06aa0c1422b8009896e22f2000c10b000203c400488eb087e23c447683db0072010c13681830d61002600a88ed060a002c4388009000203c401c8049002e23a41d783dd0c5a1afa00ac00b10e2002400088c701e220bc54483c111e222f41aa8a1707c223a45108281061e0094139400b8012000446380c301e220bc021800b138608a406380390e2e0cf4544813f0542239c47888bd002a06d443e86c7038620744744015800203c40058009067a239c018804300721c5c2b0882f1442039c06d813f018e231c09083d7081a0fac07d801511d217d40e183a68017010c004800101e2219c013800b104d009e02180090002231c06181210316181c3648093000203c403b88bd00172a2401c40098002231c06180f1084e048441688291126037400488670906062c0a686050c0e182c2f786c90bce18843158a0d01ee0e742b982530cfa15642e886750c7601d4438804300720ffc1dc82ff10fa2a6c04a82ab0702001c26882cd0a1d002644980dd0002231c06180f1084e20b4414802711da23c4005856d0e1e056c30286090d8e05342ed83df07c623a41298559061e174431d83b910fa070c14788e3028a2164004400b800203c447888c7105e22f401583d707c223a401b8229018e0cf421b88e7056a238c0a2881d0386002c43e4037800223c445e88c7018604844388037031618142ed8ac6806f000407888f100560f84474830f07ae042c41788e5006e060c14c83411302089a01bc1b502a900ae00080f111e2231c0618121021620bc33985f50bde18ac2f086050316239454288e9061e00ac56388708057270c11480c7045613a4105806b065e0a6c4a58225161613fc390402780020ddc1ff844c801305f44384001804e11044768001117a038447883db001223ac18283fa804f00242238027112604ec4778001117a038400488eb105e23c420d80b310ce033c04388e9061e2074044803707ae00ac47788bd00f710f4438402b861e258c40e807b13862aec27483c30055022606788eb069e0d54438807b138625bc0f5889512b6227c55d403781c22ac432f86610be618ac07d804f006d021e07082f906a20f84558865f0cc217cc31580fb006f012c1be402791de000445e800911d623c401388e906a20f845588a110ce5009e4778001117a)) (q (ReplayFast.packedGroup 6 0x1a0c2e1891f08ea22e203fc2290c71010605d80ad10d500de03c800b119a00dc483844d01860fb4481804105f201fc44e802d024e014c0058037089a103409c81c30032002c466807f113a049c01b844d07da240c48380a10c72034436c40a185f201e400582ab119901fe01b800b089a10241f7883b050100de00580850016233401b8139081210fc48780b301421754487891100fe2302050c00b027202cc1eb801f014102ce46680ab0111007e09c800b119a20ec096812711ea007c44e4037870600da050c07900162334488818b0c0a176c32e843b083623040bd80a110e901e600588cd12220d3c03c889d024e02cc0638089006e00541f6843f019e240c05b8357031621d4302817b0bf20332067c0790016031c04480b3069e24441f6890306ae21d4411896b0dfd02ce1a7800b122202cc0428117019e00944838a9106a2240a067c0790016022401d80b3801601e41a78911016605ec43a835506ae241c4818089061a0bcc27d82388167002c4668079113a049c1a788c1112e037c06380370316053430285f90166033644e88c101be002c44b8911121e0edc20d88fd029201dc19a886a818f002c1a78911120e11341a880cc816f01e444e834f0016233448883ed01aa240c43a835102f6241c4608897006e21ea03cc1a3002a102438640379076030405d80b711ca21ac43a896f06560cec1104015810a002e4888037120e0054005835502ba21d2005c01513ba20ec00a84571182038c06c890d006e241c182891100160f5c0bc8875017228542ef85e30c3e1f0430c8ab1121e291c0e2869f078e0ebc47e8401152e04c448188f504d608b200ac0d9121a00dc48383051222005443a8355018e05d425b88c0802b005444e883b049601e2063c015113a04d40c880cf00f32294063401581b2002c1eb890d006e241c182889d002a230406f8711160e111c03c833d10d501e601b8907002a230405f8a9901b2002c1eb890d006e241c182889d025602642eb4037818e110c06b800b028e01e401b81e880f3110c005890f1222106c2be87308017282425780d9122205e4386890d118221d403c80e70886002a073c8c1113a037c48781e91426106c55c400b9182243443a8907060a002a06cc911088a1104483890f081e12bc46080d902f210f443a40d9881e275206ac911069e0d5c066c2ed1205031e00a88c0818b0ecc01c890e817b072c47a40b590ba068c44b40b3887e00e2058c89d0886243c0f68a78815b20ec06180c1016e241c4728875138613a41958207049a08844b740ab82be28ac46040a983c6244c18380a7888a241a008c0110471028e1e189b881331f04202405980b207ac2748887043202640d580188137106c0b180df00ee02fc0a485d3153d0256070877e806b00d4399408f84722b8c37f404f888600e201ac731002600d402781fb00d61d3a01ac681006a013e38f806b0ea500d6051809b073e11743d780950152134c21480a7011e051c01a825309d209f4027852709fe15c439a40358852134c01a89e0811f10a41cf80ab0e4e03d44f083bd0d261a5c1f282cb0c7a180418d83bb02e605bc10283ff011e061c01c84ac81570c741f240a78146026c05480a708ba1ebc21481a109a6064c2d640a98e7201ac3b840958b46028c04d839f08ba1ebc228859d04aa0254402878504a602a440183d30ae22b92054c5a304aa1e141cf84510b3a02a423f84d50cce13b445087f08153094c2d182550f0a0e7c2ce82eb0fe215cc1338738812b028c04d839f08ba1ebc2ce8429012a06844f2869313ee1854129805f04d21cd4450872e812b10a404a84cb0b4609541cf845d0f5e16744f0869300be27dc3bd88a10f01029e3a4806b0e05028e3a8806b0e35026e04d875a813b07e4561409b80d61ca204ac31f050d024e0f1848c812302443cc402b83fe00aa048c84d0fbd00ee4f186fe801b003401d4085801a09e201cc00d00710206006808480f7003406c4073801a029a032c00d02110176006835c80b700342a34059801a08da02bc00d0929013e0068542809300343544045801a15aa021c00d103100a60068028803301cc006c043009200341b680450d5e013c03580570552019400c81b5054e10d4051405780ca013c02c805700b601744f180110d6d0116006804900861ae2006c681001a016402d805700ba1adc006884d0d5900360408013009e016402b8049008a016c02e806b14be1a1c2228327001a004430e807b04921aec000408180261acc02786f10092011452f844508860c9c37186dd085a0202044c1b90e49021e46f828511e902060248045052501ee26381b304b5013e02786aa80cb01240228ad2809f1a842ba81b68077158412c8202805f0c9c0c483a3161a26fa015c2470001009e1aa88748047057c304401f81c6009c08c4017832a11ca004c26100d5000600088a9003e047400b88ed0256224c07181190046002400b80011152011400f88ed0262238c32b840a80470004454801f002e23b409581a31125005e00f8001115220bc00b88c7025a049c471889301c600ac00f8017118e000445481271126038c08e8118802f005c45e800911de0004454844511d623c4011817900f5008e00f80011152103c0998a05112604a44714017803e047400088a90046005c463402380460f5c00088a901d6) (ReplayFast.packedGroup 6 0x2600588b3000a1b3c44e40078006002c44c4003801622cc002889d01ba047c41c8835000623340208007001205340c586050c0e17bc2f3867301ee0e742ac8253051e13b447a86130b1a09940e68912801300340048902801b000c00289110112241c0038051119a010400588b3113a037408f835107c203ec2fa862b06f900260028003112e18e4003830f00120f240688043017a2362004c0070002071c0e781c911be244c00b88d8800f000c4668041001622cc002889d023e00b401e800710ea00340448907001224441aa8052801b000c4668041001622cc002889d01ba047c016803d03162a9c30280090bde241c339843f07ae244448783e114ea240c29f88fc800f000c4668041001622cc002889d01ba047c0038009120e10fc0448911121e062c53a860511fa17bc33983d707c20454481400980062334020800b1166001444e811f05f20c1c17f8903122623f4004818b0c0a17bc33983d70019002600180050c720cf4392400780062334020800b1166001444e811f005a00f455385c90c7200442f789c300d619cc30e83d70369000e2208445120e000c003803b122217942fc890f0012230420d80e8801317942ed8177158e21d2003c00b1166001444e80030bca17bc33983d7004a0052001c00b1166001444e80dd023e001c0048007031e11044878911088a241c0a18005113a0edc47e83130032000c21781e903da01ac0bb8abd0b6609d443a80590356043c1aa87948007050c003818f000a2274220890f076e23f4189801903860ebc4888445120e002c459811f005a00f407b800302ee21d405c83550bba0b7c4358903157a18940d680530152212a001c143031e001444e8441121e0edc47e83130032070c4888445120e002c45980dd023e230404d886b0006240c16085b5067e0cb400e808309f6150200ec6850a81001e00a803a80070be4260835107c2001c2a28002802b11040a18005129207b2008c005107601fa004c0f90012027a002c005002a241c00e88c1137224ec008800b088a013c21a8899121e00840118025836a274c01840238e3a2b24383402180761d84216875c803b002c45980e1000a0054483801d088a002c459890d113213ca00ec01d121a001400a80a6803b001400a8907003a007e221890e803b17c42fd801d11fa0c041d8800b1166214c488401d801622cc0708015120e0cd44358077003a243c0b281490836244200ec015120e110c0024015800a007c220801510ea0074460890f087a244200ac01f000a11044878911003a230420d800b11660384008883b002a0ebc1e188fd05fe04340b28097045221aa00ac90f0022001400588b31076291c52d8281012200942d98015097613d200fc90d060a002c459801d11820254488401d803a0ddc2238005003e188c435891113720f0c47e82ff0302048c43a401f803a24440728005137224ec1bb8177088e21d41e188fd05fe0604023886a803b001421989b88023001400588b307ae004400e890d024a007c49d89b90ac20ebc4df802110d6110c48380bf024614c401389108043018c49d401f802223f400e890d0602002c459812507ae23040708aa8803b102441d8281000a110448789b91182004447e83d7001622cc1f589111206111415f8907037e0d4430f865f156100461eb8005001622cc00880a311820384220890f088a241c488801d07d6240c1a88ab10cbe19842f9862b01f6012c542401d802220ec1e1828080230044435833d066a111a008c00b03120c9c488890d07ae001409d88b3107600441d789b91182038427985f50c5602bc4878443120e08f418280bf06fa15fc0d840118016244448683d711660044198890f003a02bc460401d800a002c008833113720e0c017401192222434002800b1166241c2238305097e214c4604005810a04fc00588b3119a244441d8041000a0f5c204810310160a0406d88c107d628340118609120617d448783610c5210fc19e890711fa0d4454b4005919a0104042800b11662444090801d0782112c0028011004a03945558a911182217443a834f007d00464888085119a010400e800507820f14209813f020200441818a908023112c487800b11662334488812100420044435816b05fa181c0a586c9118201d40ac8875159217f2008c021089610d406989470606016401985fd09f6004404e4005810a0f0448783c3050623340208911001622cc48183e10046230407280050642007a002c90f001622cc466812110d605ac00282fc803f01f40528028803b04fc00588b3119a20ec081880b0502009406d88c1002a240c36383e101560d84506890f067217d419e89070c522adc47e40158aee2c62006c00b116616344ab80868017005400680370016233409c80ad0e1a046444e80db029a030c060890711ca01ec1c7400d8142243400588cd0082007c09c80370016233441d870d111a04641768423113a2304012801d01da03bc111857711721c3c1e58585001a09fc425401f80162334050890d015a0ebc03c89030166241c17c801f055502ce00588cd0082028448683af087e007c050890d015a00dc00588cd031618142fc870d111a0332056c0370016223405a40a18016233409783ff075e00dc03c89110e1a227458383b3121e028448182fb14fa19243158331120e030c1be40a18962))) (q (q (ReplayFast.packedGroup 5 0xe8c36f840b049e01c403480930029000e3838003081e07d44f18579010a001c0ba80050052019413e803701fa00d429a851d0041006e4f18024801f004c011800f13c61d4451d86930c2a006c020875a8037008c4f1800f0ea228ec34986150aa600f40798a19033a1a541cc89370ed2007400d876c803b278c0078751004628ec349874f0aa6185450c819d007a03cc49b876908a2157c346859b0aee069c366847f0c8e0b2c1e8876309da0e6c1bf401b8046154c0178a5907360b2c1bf4017846a0d6434a854f003a1294380400f8196000c00982a5001e009c00d800f046a000400b8850804f00ec01f8003054a003c11a801b0002009c02387d1160206ea023c9251456207a01fc0cb0046020400182a5001e004c00dc2350036000200bc509002d006e2848adc8027004c00d40278a1224ba010c25d0041006e00d876f109a1d2a00dc01b13c600c439b401b8036278c39b401b80d615842078579003e02142c789e3007e164c3ec818f000e00cc00d80050d71007e20785790ac2009c0c78033003e0172021c40f0071009e20780848047278c013400f801e008a020c9fb007500ae0ba8006801f011c39f80410e8200ac1ac84e312a215ec4c2847f0e861cf420e85cb001d00ae3a4868d07ee010c007c0410e821d24007802a808f1d2401580410e820e943a284cf0466010e342873c80831d244b5873a805715d42dd83a5005500fe0378067082201ca00cc019000500363998415001900f61298af2806f08340a740338b26016c2c74007831e001a017c59b13bd00b6340829c80531a0414f40278d021dc2012c6810e71008e34087468043097c014401f881a0b8410f8179064d00463408010803b198c28a82ce80331a04158401780920bdc4c54015881e2b9a008c2ad0005003e58b803a801b0b5c49b81a9079a003c07f80568017022c38d40098a6a19c2003c40f0221001606481791391000e003800300822332001c007001221d405c8907009a000c486800b1166001444e80dd023e226427985f70c96087400f4009800e0134001890d001622cc002889d01ba20ec004828b1182226427985f10bce284c487833d160e14a2004c007009a000c486800b1166001444e80dd10d602fc48388990161001e005800700062262003c0070012000c486800b1166001444e80dd07f50026001890d000a0c14180890711fa0cd419881ec800f000c4868005113a001c00483b3121e2c1c00588b306620cf4483886b060a003400888c1002a175c31a807506fa21d41a78abe802b000c486800b1166001444e811f0131004606e8a9f0b9a13ca006c0050006002448680c51139) (ReplayFast.packedGroup 3 0x1cc40478703083e1ca4219801700190026001817113c618740058a3b0d1a0fdc39786930aa61c1c2cd80010e620e840048147005a0944576805f09da1cd43998487109d0026001817113c61cc439785a30029000638380010036000c0b889e30b4609f40a380090c3a002c51d868d0e5e1cc41fb8015811e09542ff831d0e4d00260018171001e000413e81510b62006c23f89e30e5e006439885610742023c022873300aa120434987350c8213fc2b982da800305c44f182570a6a14f423f86cd00da00244d780010a16075400d8019069607bc00584cf14761ccc34a87070902198c5328734800705c400785790006)) (q (ReplayFast.packedGroup 2 0x1c039801f0986001418886b90f6d0036004800b001e010c0da400b801e0024005808d0071002e4f1800f00d600c4005857900c9002e4f1800f005600c2004c003088e02340074003801e000c0468084800701ac2b08445006615e403040018026278c0128001000605c44f1870703ea002400c8029028e) (ReplayFast.packedGroup 0 0x4005800f036a00344f1818f0012110400180110ac2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16589 : (runProg 6 (evenMask 217) (s16589,get4 s16589 0) p16589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5865 u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1095,(R Z2264 u48 48),Z3456⟩,⟨⟨(R u65 Z208 65),(R Z7028 u111 111),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u31 (R u27 Z1346 27) 31),Z2667,Z3840⟩,⟨⟨(R Z487 u78 78),(R (R Z7751 u30 30) u111 111),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u4 Z1833 4),(R u117 Z2846 117),(R (R Z4751 u23 23) u78 78)⟩,⟨(R (R Z755 u95 95) u111 111),(R (R Z2056 u38 38) u48 48),(R u124 Z3086 124),(R Z5186 u63 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6398 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,Z2319,Z3633⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z7160 u111 111),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,Z1498,(R u53 Z2722 53),(R (R Z3996 u29 29) u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R Z7829 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u117 (R u102 Z1903 102) 117),(R Z2906 u128 128),(R Z4849 u78 78)⟩,⟨Z882,(R u57 Z2095 57),(R u121 (R u117 Z3142 117) 121),(R (R Z5302 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6650 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1221,(R u112 Z2493 112),Z3719⟩,⟨⟨(R u4 Z351 4),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u65 Z1689 65),(R u117 Z2748 117),(R (R Z4249 u23 23) u63 63)⟩,⟨(R u68 Z589 68),(R u102 Z1970 102),(R u121 Z2940 121),(R Z4912 u15 15)⟩,⟨(R Z968 u91 91),Z2175,(R (R Z3263 u95 95) u111 111),(R Z5575 u29 29)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6783 u30 30),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1288,Z2581,Z3754⟩,⟨⟨(R u1 Z398 1),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1796,(R u117 (R u102 Z2785 102) 117),(R Z4620 u63 63)⟩,⟨Z657,Z2009,(R u124 (R u121 Z2976 121) 124),(R Z5027 u15 15)⟩,⟨(R u68 Z1015 68),Z2207,Z3386,(R Z5785 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5966,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1107,(R u112 Z2269 112),Z3471⟩,⟨⟨(R u65 Z218 65),(R Z7065 u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u31 (R u27 Z1358 27) 31),Z2696,Z3866⟩,⟨⟨(R Z492 u78 78),(R Z7759 u30 30),(R Z492 u78 78),(R Z492 u78 78)⟩,(R u4 Z1838 4),Z2859,(R (R Z4773 u23 23) u78 78)⟩,⟨(R u32 Z770 32),(R u112 Z2064 112),(R u124 Z3093 124),(R (R Z5224 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6489 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1177 u95 95),Z2354,Z3645⟩,⟨⟨Z327,(R (R Z7237 u64 64) u128 128),Z327,Z327⟩,Z1544,(R u53 Z2735 53),(R (R Z4046 u63 63) u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R Z7845 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u102 Z1952 102),(R Z2911 u128 128),(R (R Z4867 u63 63) u78 78)⟩,⟨Z899,(R u121 Z2123 121),(R (R Z3181 u30 30) u64 64),(R Z5372 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z6686 u64 64) u128 128),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1231,(R (R u112 (R Z2503 u111 111) 112) u128 128),Z3729⟩,⟨⟨(R u68 Z365 68),(R (R Z7443 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1706,(R u117 Z2752 117),(R Z4404 u29 29)⟩,⟨(R Z621 u15 15),(R u102 Z1974 102),(R u121 Z2944 121),(R (R Z4920 u15 15) u63 63)⟩,⟨(R u4 Z982 4),Z2181,Z3351,(R Z5709 u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6845 u30 30) u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1313 u30 30),Z2611,Z3778⟩,⟨⟨(R u65 Z422 65),(R (R Z7672 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1805,(R u117 (R u102 Z2789 102) 117),(R Z4690 u63 63)⟩,⟨Z665,Z2022,(R u121 Z2980 121),(R (R Z5046 u15 15) u63 63)⟩,⟨(R u53 Z1033 53),Z2219,Z3415,(R Z5806 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6106,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1116,(R u124 Z2278 124),Z3531⟩,⟨⟨Z242,(R (R Z7081 u64 64) u128 128),Z242,Z242⟩,(R u124 Z1435 124),(R u124 Z2701 124),Z3875⟩,⟨⟨Z526,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z526,Z526⟩,(R u68 Z1854 68),Z2882,(R (R Z4778 u23 23) u78 78)⟩,⟨(R (R Z805 u78 78) u96 96),(R u112 (R u102 Z2070 102) 112),(R (R u124 Z3100 124) u128 128),(R (R Z5233 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6530 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R Z1181 u95 95),(R (R Z2370 u38 38) u48 48),Z3689⟩,⟨⟨Z332,(R (R Z7254 u30 30) u111 111),Z332,Z332⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2739 117),(R Z4088 u15 15)⟩,⟨(R u4 Z566 4),(R u102 Z1961 102),(R u121 Z2932 121),(R (R (R Z4882 u63 63) u78 78) u109 109)⟩,⟨Z913,Z2147,(R Z3206 u128 128),(R Z5411 u63 63)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z6710 u64 64) u128 128),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1235,(R u57 (R u53 Z2512 53) 57),Z3738⟩,⟨⟨(R u68 Z372 68),(R (R Z7482 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u102 Z1743 102),(R u53 Z2757 53),(R Z4549 u63 63)⟩,⟨Z639,Z1982,(R u57 Z2952 57),(R (R Z4951 u15 15) u63 63)⟩,⟨(R u68 Z999 68),Z2186,Z3359,(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6981 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1326,Z2645,Z3806⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1815,(R u53 Z2818 53),Z4716⟩,⟨(R Z676 u30 30),(R Z2027 u111 111),(R u57 (R u27 Z3014 27) 57),(R (R Z5056 u15 15) u63 63)⟩,⟨(R u117 Z1059 117),Z2230,Z3424,(R Z5816 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6168 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1124,(R u124 (R u112 Z2287 112) 124),Z3613⟩,⟨⟨(R u102 Z270 102),(R Z7133 u30 30),(R u102 Z270 102),(R u102 Z270 102)⟩,Z1481,(R u124 Z2709 124),Z3879⟩,⟨⟨(R Z543 u91 91),(R Z7805 u111 111),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u68 Z1863 68),Z2892,(R (R (R Z4783 u23 23) u63 63) u78 78)⟩,⟨(R u65 Z851 65),(R u112 Z2076 112),Z3105,(R (R Z5269 u23 23) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z6567 u30 30) u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1211,Z2412,Z3696⟩,⟨⟨(R u4 Z341 4),(R Z7304 u111 111),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1623 32),(R u117 Z2743 117),(R (R Z4120 u15 15) u63 63)⟩,⟨(R u68 Z581 68),(R u102 Z1965 102),(R u121 Z2936 121),(R (R Z4903 u63 63) u78 78)⟩,⟨Z956,Z2157,(R (R Z3258 u111 111) u128 128),(R Z5547 u29 29)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6747 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u121 Z1270 121),(R u121 (R u117 Z2550 117) 121),Z3745⟩,⟨⟨(R u68 Z379 68),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1762,(R u117 Z2780 117),Z4568⟩,⟨(R (R Z650 u78 78) u109 109),Z2000,(R u57 Z2956 57),(R (R Z5011 u15 15) u63 63)⟩,⟨(R u68 Z1008 68),Z2194,Z3376,(R Z5749 u63 63)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7010,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1337,Z2661,Z3830⟩,⟨⟨Z462,(R Z7743 u30 30),Z462,Z462⟩,(R u4 Z1825 4),(R u117 Z2836 117),(R Z4731 u63 63)⟩,⟨Z736,Z2036,(R u124 (R u121 Z3028 121) 124),(R Z5147 u63 63)⟩,⟨(R u117 Z1067 117),(R Z2238 u111 111),Z3441,(R (R Z5837 u63 63) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5868 u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1098 u30 30),(R Z2266 u60 60),Z3458⟩,⟨⟨(R u65 Z212 65),(R (R Z7033 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u31 (R u27 Z1347 27) 31),Z2679,Z3841⟩,⟨⟨(R Z488 u78 78),(R (R (R Z7753 u30 30) u64 64) u128 128),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u4 Z1834 4),(R u117 Z2847 117),(R (R Z4767 u63 63) u78 78)⟩,⟨(R (R Z756 u95 95) u111 111),(R u112 (R u102 Z2058 102) 112),(R u124 Z3087 124),(R Z5189 u63 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6400 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2320,Z3635⟩,⟨⟨Z315,(R (R Z7169 u64 64) u128 128),Z315,Z315⟩,(R Z1499 u95 95),(R u53 Z2728 53),(R Z4008 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u117 (R u102 Z1907 102) 117),(R Z2907 u128 128),(R (R Z4851 u78 78) u109 109)⟩,⟨Z885,(R u121 Z2112 121),(R u121 (R u117 Z3149 117) 121),(R (R Z5306 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z6652 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1224,(R u112 Z2495 112),Z3725⟩,⟨⟨(R u4 Z352 4),(R (R Z7394 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u65 Z1694 65),(R u117 Z2749 117),(R (R Z4250 u23 23) u63 63)⟩,⟨(R u68 Z590 68),(R u102 Z1971 102),(R u121 Z2941 121),(R Z4916 u15 15)⟩,⟨Z970,Z2177,Z3317,(R (R Z5576 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6790 u111 111),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1302,Z2582,Z3757⟩,⟨⟨(R u65 Z415 65),(R (R Z7642 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1797,(R u117 Z2786 117),(R Z4636 u109 109)⟩,⟨Z659,Z2010,(R u121 Z2977 121),(R (R Z5028 u15 15) u63 63)⟩,⟨(R u68 Z1016 68),Z2208,Z3390,(R Z5788 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5970,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1110,(R u124 Z2271 124),Z3472⟩,⟨⟨(R u65 Z219 65),(R (R Z7067 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1394,(R u124 Z2697 124),Z3868⟩,⟨⟨Z493,(R (R Z7760 u30 30) u111 111),Z493,Z493⟩,(R u68 Z1848 68),Z2866,(R (R Z4774 u23 23) u78 78)⟩,⟨(R (R Z780 u15 15) u48 48),Z2066,(R u124 Z3094 124),(R (R Z5226 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z6490 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1178,Z2355,Z3647⟩,⟨⟨Z328,(R Z7238 u30 30),Z328,Z328⟩,(R Z1548 u96 96),(R u53 Z2736 53),(R (R Z4048 u63 63) u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u102 Z1954 102),(R u57 Z2929 57),(R (R Z4868 u78 78) u109 109)⟩,⟨Z901,(R u121 Z2125 121),(R (R Z3182 u30 30) u64 64),(R Z5389 u63 63)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z6688 u64 64) u128 128),(R u4 Z152 4),(R u4 Z152 4)⟩,(R Z1232 u96 96),(R (R u112 (R Z2504 u111 111) 112) u128 128),Z3732⟩,⟨⟨(R u68 Z366 68),(R (R Z7450 u30 30) u111 111),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1712,Z2753,(R (R Z4418 u29 29) u63 63)⟩,⟨(R (R Z622 u15 15) u29 29),(R u102 Z1975 102),(R u121 Z2945 121),(R (R Z4933 u15 15) u23 23)⟩,⟨(R u4 Z984 4),Z2183,Z3352,Z5715⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1317,Z2623,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z7677 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1808,Z2806,(R Z4692 u63 63)⟩,⟨Z667,(R Z2024 u111 111),(R u121 Z2981 121),(R Z5047 u15 15)⟩,⟨(R u117 Z1053 117),Z2223,Z3417,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6110,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1118,(R u112 Z2279 112),Z3563⟩,⟨⟨(R Z250 u38 38),(R (R Z7117 u64 64) u128 128),(R Z250 u38 38),(R Z250 u38 38)⟩,(R u124 Z1436 124),(R u124 Z2703 124),Z3876⟩,⟨⟨Z532,(R (R (R Z7768 u30 30) u64 64) u128 128),Z532,Z532⟩,(R u68 Z1859 68),(R Z2883 u64 64),(R (R Z4779 u23 23) u78 78)⟩,⟨(R u1 Z814 1),(R u112 (R u102 Z2071 102) 112),(R (R u124 Z3101 124) u128 128),(R (R (R Z5234 u23 23) u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6532 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1182,(R u112 (R u102 Z2385 102) 112),Z3690⟩,⟨⟨Z334,(R (R (R Z7256 u30 30) u64 64) u128 128),Z334,Z334⟩,(R u32 (R u31 Z1611 31) 32),(R u117 Z2740 117),(R Z4108 u15 15)⟩,⟨(R u68 Z574 68),(R u102 Z1962 102),(R u121 Z2933 121),(R (R Z4893 u63 63) u78 78)⟩,⟨Z914,Z2149,(R Z3207 u128 128),(R Z5414 u63 63)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z6712 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 (R u53 Z2518 53) 57),Z3739⟩,⟨⟨(R u68 Z373 68),(R (R Z7485 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u102 Z1744 102),(R u53 Z2758 53),(R Z4550 u63 63)⟩,⟨(R (R Z647 u78 78) u109 109),Z1984,(R u57 Z2953 57),(R (R (R Z4978 u15 15) u29 29) u63 63)⟩,⟨(R u68 Z1002 68),Z2187,Z3372,(R (R Z5731 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z6998 u30 30) u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1330,Z2649,Z3823⟩,⟨⟨Z440,(R (R Z7687 u64 64) u128 128),Z440,Z440⟩,Z1816,(R u117 Z2833 117),(R Z4720 u63 63)⟩,⟨(R Z677 u30 30),(R Z2028 u111 111),(R u57 (R u27 Z3015 27) 57),(R (R Z5065 u23 23) u109 109)⟩,⟨(R u117 Z1062 117),Z2235,Z3425,(R (R Z5827 u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6232 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1125,Z2299,Z3615⟩,⟨⟨(R Z275 u78 78),(R (R Z7134 u30 30) u111 111),(R Z275 u78 78),(R Z275 u78 78)⟩,(R Z1495 u95 95),(R u124 Z2710 124),Z3881⟩,⟨⟨(R Z544 u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1871,Z2895,(R (R Z4798 u63 63) u78 78)⟩,⟨Z859,Z2083,(R u57 (R u53 Z3110 53) 57),(R (R Z5284 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1212,(R (R Z2423 u15 15) u48 48),Z3707⟩,⟨⟨(R u4 Z345 4),(R (R Z7306 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u117 Z2744 117),(R Z4124 u23 23)⟩,⟨(R u68 Z583 68),(R u102 Z1966 102),(R u121 Z2937 121),(R (R Z4904 u15 15) u23 23)⟩,⟨(R Z964 u91 91),Z2159,(R (R Z3259 u95 95) u128 128),(R (R Z5550 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6769 u30 30),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u121 Z1271 121),(R u121 (R u117 Z2551 117) 121),Z3749⟩,⟨⟨Z387,(R (R Z7577 u64 64) u128 128),Z387,Z387⟩,Z1765,(R u117 (R u102 Z2782 102) 117),(R Z4586 u63 63)⟩,⟨Z653,Z2001,(R u124 (R u121 Z2973 121) 124),(R (R Z5020 u15 15) u63 63)⟩,⟨(R u68 Z1010 68),Z2196,Z3382,(R Z5752 u63 63)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7013 u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1338,Z2662,Z3833⟩,⟨⟨Z464,(R Z7744 u30 30),Z464,Z464⟩,(R u4 Z1827 4),(R u117 Z2843 117),(R Z4732 u63 63)⟩,⟨Z742,Z2040,(R u121 Z3036 121),(R Z5164 u63 63)⟩,⟨(R u117 Z1069 117),Z2239,Z3443,(R Z5856 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5871 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1100 u30 30),(R (R Z2267 u48 48) u60 60),Z3469⟩,⟨⟨(R u65 Z213 65),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u27 Z1349 27),(R Z2692 u60 60),Z3854⟩,⟨⟨Z490,(R (R Z7756 u30 30) u111 111),Z490,Z490⟩,(R u4 Z1836 4),(R u117 Z2848 117),(R (R Z4768 u23 23) u78 78)⟩,⟨(R (R Z757 u95 95) u111 111),(R u102 Z2059 102),(R u124 Z3088 124),(R Z5192 u63 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6446 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1165,Z2321,Z3637⟩,⟨⟨Z316,(R (R (R Z7171 u64 64) u111 111) u128 128),Z316,Z316⟩,Z1531,(R u53 Z2729 53),(R Z4012 u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z7834 u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 Z1909 117),(R Z2909 u128 128),(R Z4857 u78 78)⟩,⟨Z890,(R u121 Z2117 121),Z3158,(R (R Z5309 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z6670 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1229 u96 96),(R u112 Z2498 112),Z3726⟩,⟨⟨(R u4 Z353 4),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u65 Z1698 65),(R u117 Z2750 117),(R (R Z4251 u23 23) u63 63)⟩,⟨(R u68 Z592 68),(R u102 Z1972 102),(R u121 Z2942 121),(R Z4917 u15 15)⟩,⟨(R u4 Z973 4),Z2178,Z3337,(R (R Z5583 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z6792 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R Z1310 u30 30),Z2607,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1802,(R u117 (R u102 Z2787 102) 117),(R (R Z4646 u63 63) u109 109)⟩,⟨Z661,Z2013,(R u121 Z2978 121),(R (R Z5032 u15 15) u109 109)⟩,⟨Z1023,Z2210,Z3412,(R Z5794 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6028 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1113,(R u112 Z2273 112),Z3475⟩,⟨⟨Z225,(R Z7072 u30 30),Z225,Z225⟩,(R u32 (R u27 Z1395 27) 32),Z2698,Z3873⟩,⟨⟨(R Z515 u15 15),(R (R (R Z7762 u30 30) u64 64) u128 128),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u68 Z1851 68),Z2878,(R (R Z4775 u23 23) u78 78)⟩,⟨(R u112 Z791 112),(R u112 (R u102 Z2067 102) 112),(R u124 Z3098 124),(R (R (R Z5227 u23 23) u29 29) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6491 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1179 u95 95),Z2358,Z3651⟩,⟨⟨Z329,(R Z7250 u30 30),Z329,Z329⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2737 117),(R (R Z4056 u15 15) u23 23)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u102 Z1957 102),(R u121 Z2930 121),(R Z4874 u78 78)⟩,⟨Z903,(R Z2131 u109 109),(R Z3183 u30 30),(R (R Z5396 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1233 u96 96),(R (R u112 (R Z2505 u111 111) 112) u128 128),Z3733⟩,⟨⟨(R u68 Z367 68),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1734 u38 38),(R u53 Z2754 53),Z4520⟩,⟨(R (R Z623 u15 15) u29 29),(R u102 Z1976 102),Z2946,(R (R Z4935 u15 15) u23 23)⟩,⟨(R u4 Z986 4),Z2184,Z3353,(R Z5716 u63 63)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6880 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1319,Z2634,Z3789⟩,⟨⟨(R u65 Z427 65),(R (R Z7681 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1813,(R u53 Z2807 53),(R Z4706 u63 63)⟩,⟨Z670,(R Z2025 u111 111),(R u121 Z2982 121),(R (R Z5050 u15 15) u63 63)⟩,⟨(R u117 Z1056 117),Z2224,Z3420,(R Z5810 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6138,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1119,(R u124 (R u112 Z2280 112) 124),Z3566⟩,⟨⟨(R Z254 u38 38),(R Z7129 u30 30),(R Z254 u38 38),(R Z254 u38 38)⟩,(R (R Z1441 u91 91) u96 96),(R u124 Z2706 124),Z3877⟩,⟨⟨(R Z540 u91 91),Z7797,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u68 Z1860 68),(R Z2884 u64 64),(R (R Z4780 u23 23) u78 78)⟩,⟨(R u65 Z840 65),(R u102 Z2072 102),(R (R u124 Z3103 124) u128 128),(R Z5266 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u32 Z1197 32),(R u112 Z2386 112),Z3691⟩,⟨⟨(R u4 Z335 4),(R (R Z7289 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u32 (R u31 Z1612 31) 32),(R u117 Z2741 117),(R Z4116 u15 15)⟩,⟨(R u68 Z577 68),(R u102 Z1963 102),(R u121 Z2934 121),(R (R Z4897 u63 63) u78 78)⟩,⟨Z917,Z2151,(R Z3208 u128 128),(R Z5417 u63 63)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z6738 u30 30),(R u68 Z159 68),(R u68 Z159 68)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 (R u117 Z2538 117) 121),Z3741⟩,⟨⟨(R u68 Z377 68),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u102 Z1750 102),(R u53 Z2760 53),(R Z4551 u63 63)⟩,⟨(R (R Z648 u78 78) u109 109),Z1986,(R u57 Z2954 57),(R (R Z5004 u15 15) u109 109)⟩,⟨(R u68 Z1004 68),Z2188,Z3373,(R Z5742 u63 63)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1335,Z2659,Z3827⟩,⟨⟨Z459,(R (R (R Z7696 u30 30) u64 64) u128 128),Z459,Z459⟩,Z1817,(R u117 Z2834 117),(R Z4729 u63 63)⟩,⟨Z732,(R Z2029 u111 111),(R u124 (R u121 Z3026 121) 124),(R (R Z5072 u23 23) u63 63)⟩,⟨(R u117 Z1064 117),(R Z2236 u111 111),Z3427,(R (R Z5831 u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6234,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,Z2316,Z3619⟩,⟨⟨Z281,(R (R (R Z7136 u30 30) u64 64) u128 128),Z281,Z281⟩,(R Z1496 u95 95),Z2715,(R (R Z3982 u23 23) u78 78)⟩,⟨⟨Z546,(R (R Z7822 u64 64) u128 128),Z546,Z546⟩,(R u53 Z1885 53),Z2901,(R (R Z4817 u29 29) u78 78)⟩,⟨Z864,(R u57 Z2086 57),(R u57 (R u53 Z3122 53) 57),(R (R Z5288 u23 23) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z6626 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1215,(R (R (R Z2425 u15 15) u48 48) u63 63),Z3710⟩,⟨⟨(R u4 Z346 4),(R (R Z7342 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1659,(R u117 Z2745 117),(R Z4186 u63 63)⟩,⟨(R u68 Z586 68),(R u102 Z1968 102),(R u121 Z2938 121),(R Z4910 u15 15)⟩,⟨Z966,Z2161,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z5558 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6776 u111 111),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u121 Z1279 121),Z2560,Z3750⟩,⟨⟨(R u1 Z389 1),(R Z7578 u30 30),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1782,(R u117 Z2783 117),Z4608⟩,⟨Z654,Z2003,(R u124 (R u121 Z2974 121) 124),(R (R Z5021 u15 15) u109 109)⟩,⟨(R u68 Z1012 68),Z2198,Z3384,(R Z5760 u63 63)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7021 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1339,Z2665,Z3835⟩,⟨⟨Z476,(R (R (R Z7747 u30 30) u64 64) u128 128),Z476,Z476⟩,(R u4 Z1828 4),(R u117 Z2844 117),(R (R (R Z4743 u15 15) u78 78) u109 109)⟩,⟨(R Z753 u111 111),(R (R Z2052 u38 38) u48 48),(R u121 Z3037 121),(R (R Z5171 u63 63) u109 109)⟩,⟨Z1076,(R Z2240 u111 111),Z3445,(R Z5859 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5958,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1105,(R (R Z2268 u48 48) u60 60),Z3470⟩,⟨⟨(R u65 Z214 65),(R Z7058 u30 30),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u27 Z1355 27),(R u124 Z2694 124),Z3861⟩,⟨⟨(R Z491 u78 78),(R (R (R Z7758 u30 30) u64 64) u128 128),(R Z491 u78 78),(R Z491 u78 78)⟩,(R u4 Z1837 4),Z2857,(R (R (R Z4770 u23 23) u29 29) u78 78)⟩,⟨Z758,(R u102 Z2060 102),(R u124 Z3092 124),(R (R Z5207 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6448 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1176 u95 95),Z2348,Z3642⟩,⟨⟨Z321,(R Z7217 u30 30),Z321,Z321⟩,Z1533,(R u53 Z2731 53),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u117 Z1913 117),(R Z2910 u128 128),(R (R Z4858 u63 63) u78 78)⟩,⟨Z897,(R u121 Z2119 121),(R (R Z3180 u30 30) u64 64),(R (R Z5312 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6672 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1230 u96 96),(R (R u112 (R Z2501 u111 111) 112) u128 128),Z3727⟩,⟨⟨(R u68 Z361 68),(R (R Z7433 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u65 Z1700 65),(R u117 Z2751 117),(R Z4310 u63 63)⟩,⟨Z599,(R u102 Z1973 102),(R u121 Z2943 121),(R Z4919 u15 15)⟩,⟨(R u4 Z976 4),Z2180,Z3339,(R (R Z5586 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6828 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R Z1311 u30 30),Z2608,Z3775⟩,⟨⟨(R u65 Z421 65),(R (R Z7666 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1803,(R u117 Z2788 117),(R (R Z4648 u63 63) u109 109)⟩,⟨Z663,Z2016,(R u121 Z2979 121),(R (R (R Z5035 u15 15) u63 63) u109 109)⟩,⟨(R u53 Z1030 53),Z2213,Z3413,(R (R Z5795 u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6100 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R u124 (R u112 Z2274 112) 124),Z3489⟩,⟨⟨Z228,(R Z7079 u111 111),Z228,Z228⟩,(R u27 Z1396 27),(R u124 Z2700 124),Z3874⟩,⟨⟨Z523,(R (R (R Z7765 u30 30) u64 64) u128 128),Z523,Z523⟩,(R u68 Z1853 68),(R Z2881 u64 64),(R (R (R Z4776 u23 23) u78 78) u109 109)⟩,⟨(R u112 Z793 112),(R u102 Z2068 102),(R (R u124 Z3099 124) u128 128),(R (R Z5231 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6492 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1180 u95 95),Z2367,Z3684⟩,⟨⟨Z330,(R Z7252 u30 30),Z330,Z330⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2738 117),(R Z4080 u15 15)⟩,⟨(R u4 Z564 4),(R u102 Z1959 102),(R u121 Z2931 121),(R (R Z4875 u63 63) u78 78)⟩,⟨Z911,Z2136,(R Z3205 u128 128),(R Z5407 u63 63)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z6709 u64 64) u128 128),(R u4 Z156 4),(R u4 Z156 4)⟩,(R Z1234 u96 96),(R (R u112 Z2506 112) u128 128),Z3737⟩,⟨⟨(R u68 Z371 68),(R (R Z7467 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z1735 u38 38),(R u53 Z2755 53),Z4532⟩,⟨Z637,Z1977,(R u57 Z2951 57),(R (R (R Z4936 u15 15) u23 23) u63 63)⟩,⟨(R u4 Z989 4),Z2185,Z3355,(R Z5724 u63 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6898 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1325,Z2639,Z3794⟩,⟨⟨(R u65 Z428 65),(R (R Z7684 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1814,(R u53 Z2809 53),(R Z4708 u63 63)⟩,⟨(R Z675 u30 30),Z2026,(R u57 Z3013 57),(R (R Z5053 u15 15) u63 63)⟩,⟨(R u117 Z1058 117),Z2225,Z3422,(R Z5813 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6166 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1120,(R u124 (R u112 Z2285 112) 124),Z3570⟩,⟨⟨(R u102 Z264 102),(R Z7132 u30 30),(R u102 Z264 102),(R u102 Z264 102)⟩,Z1479,(R u124 Z2707 124),Z3878⟩,⟨⟨Z541,(R Z7800 u111 111),Z541,Z541⟩,(R u68 Z1862 68),(R Z2885 u64 64),(R (R Z4782 u23 23) u78 78)⟩,⟨(R u65 Z849 65),(R u112 Z2073 112),(R (R u124 Z3104 124) u128 128),(R (R Z5267 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1209,(R u112 (R u102 Z2388 102) 112),Z3692⟩,⟨⟨(R u4 Z339 4),(R Z7297 u30 30),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u32 (R u31 Z1614 31) 32),(R u117 Z2742 117),(R (R Z4118 u15 15) u63 63)⟩,⟨(R u68 Z580 68),(R u102 Z1964 102),(R u121 Z2935 121),(R (R Z4900 u63 63) u78 78)⟩,⟨Z950,Z2154,Z3209,(R (R Z5541 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6745 u111 111),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u121 Z1268 121),(R u121 (R u117 Z2544 117) 121),Z3742⟩,⟨⟨(R u68 Z378 68),(R (R Z7511 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u102 Z1755 102),(R u53 Z2762 53),(R Z4552 u63 63)⟩,⟨(R (R Z649 u78 78) u109 109),Z1995,(R u57 Z2955 57),(R Z5008 u15 15)⟩,⟨(R u68 Z1006 68),Z2189,Z3375,(R Z5746 u63 63)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z7009,(R u1 Z180 1),(R u1 Z180 1)⟩,Z1336,Z2660,Z3829⟩,⟨⟨Z461,(R (R (R Z7731 u64 64) u111 111) u128 128),Z461,Z461⟩,Z1818,(R u117 Z2835 117),(R Z4730 u63 63)⟩,⟨Z733,Z2030,(R u124 (R u121 Z3027 121) 124),(R Z5087 u63 63)⟩,⟨(R u117 Z1065 117),(R Z2237 u111 111),Z3430,(R (R Z5834 u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6348 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1156,Z2318,Z3620⟩,⟨⟨(R Z303 u15 15),(R Z7155 u111 111),(R Z303 u15 15),(R Z303 u15 15)⟩,(R Z1497 u95 95),(R u53 Z2721 53),(R (R Z3984 u23 23) u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z7824 u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u117 (R u102 Z1900 102) 117),Z2904,(R (R (R Z4825 u29 29) u63 63) u78 78)⟩,⟨Z877,(R u57 Z2089 57),(R u121 (R u117 Z3136 117) 121),(R (R (R Z5291 u23 23) u63 63) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z6628 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1218,(R u112 Z2491 112),Z3713⟩,⟨⟨(R u4 Z347 4),(R (R Z7359 u30 30) u111 111),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u1 Z1663 1),(R u117 Z2747 117),(R Z4220 u23 23)⟩,⟨(R u68 Z587 68),(R u102 Z1969 102),(R u121 Z2939 121),(R Z4911 u15 15)⟩,⟨(R Z967 u91 91),Z2166,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z5565 u29 29) u63 63) u109 109)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6778 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u121 Z1280 121),Z2576,Z3753⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1787,(R u117 Z2784 117),(R Z4618 u63 63)⟩,⟨Z656,Z2007,(R u124 (R u121 Z2975 121) 124),(R Z5025 u15 15)⟩,⟨(R u68 Z1013 68),Z2202,Z3385,(R (R Z5767 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7026 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1340,Z2666,Z3837⟩,⟨⟨Z482,(R Z7749 u30 30),Z482,Z482⟩,(R u4 Z1831 4),(R u117 Z2845 117),(R (R (R Z4750 u15 15) u63 63) u78 78)⟩,⟨(R (R Z754 u95 95) u111 111),(R Z2055 u48 48),(R u121 Z3039 121),(R Z5182 u63 63)⟩,⟨Z1082,Z2242,Z3446,(R Z5862 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16589 ok16589)
