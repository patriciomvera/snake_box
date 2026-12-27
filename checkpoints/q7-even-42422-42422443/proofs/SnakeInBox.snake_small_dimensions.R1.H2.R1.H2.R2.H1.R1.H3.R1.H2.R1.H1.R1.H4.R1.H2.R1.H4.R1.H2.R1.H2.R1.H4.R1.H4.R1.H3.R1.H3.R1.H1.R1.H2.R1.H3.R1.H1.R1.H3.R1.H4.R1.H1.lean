import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s24946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144031962157006934) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 139651667968076) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510599237781) (lf 124809335324742) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 84665616826394) (lf 8523800679) (lf 8523800679))) (node (node (lf 1006739467) (lf 119852807864348) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 981896874993238092) (lf 62125695688749) (lf 62125695688749)) (node (lf 138553297895628) (lf 76969572433932) (lf 138553297895628) (lf 138553297895628)) (node (lf 3375389) (lf 120959567183904) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 9371900839435329765406) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311491) (lf 1080983765390327898) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 7305658328797149446158) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 120959432949822) (lf 3408225) (lf 3408225))) (node (node (lf 15944730714125) (lf 131953073193006) (lf 15944730714125) (lf 15944730714125)) (node (lf 121509793849485) (lf 124805710135328) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 81367618945044) (lf 16175194343) (lf 16175194343)) (lf 1144008872278605868))) (node (node (node (lf 1597575) (lf 1144046255673950320) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 138552693194836) (lf 7046897705) (lf 7046897705)) (node (lf 5973401623) (lf 639588117061419020) (lf 5973401623) (lf 5973401623)) (node (lf 2056411) (lf 990900780007997466) (lf 2056411) (lf 2056411))) (node (node (lf 42334217805837) (lf 1035947767908483100) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 981901273039798350) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839118367) (lf 7674728317161321299980) (lf 5839118367) (lf 5839118367)) (node (lf 3309863) (lf 1044925280483213348) (lf 3309863) (lf 3309863))) (node (node (lf 954862087250813060) (lf 95669054717996) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1035937878814244998) (lf 1022401787203895308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992018976014504) (lf 990899679691046926) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3285391) (lf 8560226107782356140102) (lf 3285391) (lf 3285391))) (node (node (lf 17044242358287) (lf 9298113871936450363438) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436465223) (lf 16846127136) (lf 5436465223) (lf 5436465223)) (node (lf 16175145169) (lf 8560172037099036901396) (lf 16175145169) (lf 16175145169)) (lf 12482723847))) (node (node (node (lf 1105927) (lf 1035922479140667420) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 139653278580836) (lf 12550758539) (lf 12550758539)) (node (lf 1108004270018969750) (lf 8559955859918876213260) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089201) (lf 91263223513120) (lf 2089201) (lf 2089201))) (node (node (lf 96217938927759) (lf 95668115193886) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104749883086422042) (lf 126451891093582) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 666610814337318926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 972868784883220518) (lf 3522875) (lf 3522875))) (node (node (lf 2214797335) (lf 138550008840236) (lf 2214797335) (lf 2214797335)) (node (lf 14027399367) (lf 1022435872199081998) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 6125012668180596998164) (lf 2056363) (lf 2056363)) (lf 3219847)) (node (node (lf 2214846493) (lf 126455917625396) (lf 2214846493) (lf 2214846493)) (node (lf 132505178579145) (lf 1022435873809694758) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 747680004065984534) (lf 2056439) (lf 2056439)) (lf 1144016568860000314))) (node (node (node (lf 1187975) (lf 12482723868) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1080966172667134010) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 76969572302860) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 118753161838624) (lf 3260685) (lf 3260685))) (node (node (lf 5436088337) (lf 126454441230366) (lf 5436088337) (lf 5436088337)) (node (lf 1432213954964701214) (lf 9298185950421209350228) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 108203214755541699262988326) (lf 990876589946519566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457359) (lf 120959567183920) (lf 3457359) (lf 3457359))) (node (node (lf 50031738724379) (lf 9298185928430976794668) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758980235) (lf 137998775877654) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 120956211429396) (lf 16175177901) (lf 16175177901)) (lf 10603446277)) (node (node (lf 88255274414891845003001860) (lf 9298122882434240004148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430134467) (lf 124809065988152) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 82467533226006) (lf 8389566549) (lf 8389566549)) (lf 9060679758)))) (node (node (node (node (lf 286731) (lf 1080989263820882020) (lf 286731) (lf 286731)) (node (lf 1035923583082487942) (lf 15301640270) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134705007206597) (lf 1130522267685158992) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 972862187813208090) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812062219) (lf 138546787237916) (lf 1812062219) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 1135019264605536332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 745503) (lf 972854491231944716) (lf 745503) (lf 745503)) (node (lf 3178785) (lf 1044949469739221024) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 9298122870339612098590) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 9371981942711529554020) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 78069486714894) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375461) (lf 120960775290942) (lf 3375461) (lf 3375461))) (node (node (lf 1279038238836817932) (lf 9297996778346138517550) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306960662733) (lf 15234220064) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718383) (lf 120956211560468) (lf 17114718383) (lf 17114718383)) (lf 918829990421299246))) (node (node (node (lf 1335443) (lf 783713199668314140) (lf 1335443) (lf 1335443)) (node (lf 127554691580068) (lf 14362280022) (lf 127554691580068) (lf 127554691580068)) (node (lf 103367511405016791359471638) (lf 990869992742436876) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756268) (lf 990910675612794906) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000834017453136398098436) (lf 1144034160575987740) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170901) (lf 1144030862041055310) (lf 12148170901) (lf 12148170901)) (node (lf 729169) (lf 7969885229540465754124) (lf 729169) (lf 729169)) (node (lf 3211569) (lf 7969930278730879074340) (lf 3211569) (lf 3211569))) (node (node (lf 10256777027746147745798) (lf 9297942734051098345516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1646665) (lf 137998104920076) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 8560181040999756775438) (lf 1958125) (lf 1958125)) (node (lf 3457393) (lf 8560262142076933308496) (lf 3457393) (lf 3457393))) (node (node (lf 4228112411) (lf 9371927869829187059758) (lf 4228112411) (lf 4228112411)) (node (lf 100949364581849158054887438) (lf 124805576065060) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 8560181044298291658772) (lf 974947) (lf 974947)) (lf 14228168788))) (node (node (node (lf 581639) (lf 981880382318559260) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 139653412798566) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 7674521151578461880332) (lf 66526426882133) (lf 66526426882133)) (node (lf 3416479) (lf 1044926379994693664) (lf 3416479) (lf 3416479))) (node (node (lf 783705509597364358) (lf 98966650126366) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532085) (lf 1135039055815114830) (lf 1532085) (lf 1532085)) (node (lf 134705812644005) (lf 8559955861018387841038) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309887) (lf 118753161838640) (lf 3309887) (lf 3309887))) (node (node (lf 3825410069) (lf 918828890037256236) (lf 3825410069) (lf 3825410069)) (node (lf 14564270277) (lf 137998641659924) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 7674539170375017906196) (lf 7584194661) (lf 7584194661)) (lf 3441021)) (node (node (lf 1335331) (lf 139650057355316) (lf 1335331) (lf 1335331)) (node (lf 1080978823225868432) (lf 124807723647024) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 882787994900365334) (lf 2056419) (lf 2056419)) (lf 1080976069681348684))) (node (node (node (lf 1187973) (lf 15435874332) (lf 1187973) (lf 1187973)) (node (lf 26941189316623) (lf 954865383637680186) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510733373595) (lf 936825693675978764) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 108856349278240) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 139648580960286) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 1080980466855444564) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 78068547059726) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424597) (lf 120960775290928) (lf 3424597) (lf 3424597))) (node (node (lf 102815008776331) (lf 98967723868206) (lf 102815008776331) (lf 102815008776331)) (node (lf 42336231399437) (lf 1022435872735952918) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 738671706507608084) (lf 16980484301) (lf 16980484301)) (lf 1080950781048127518)) (node (node (lf 125905692565667) (lf 8855464075059188760628) (lf 125905692565667) (lf 125905692565667)) (node (lf 1744981) (lf 124807723647038) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 936831191234314262) (lf 7852433461) (lf 7852433461)) (lf 139646433083399)))) (node (node (node (node (lf 548899) (lf 1144039658604183652) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 16912449614) (lf 3288670247) (lf 3288670247)) (node (lf 8117540287063797563540) (lf 124809335472216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496543863466164280) (lf 990882088310046746) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624254603) (lf 1144030862041055260) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 8486529206778466173004) (lf 3959857203) (lf 3959857203)) (node (lf 1040463) (lf 972854491232010252) (lf 1040463) (lf 1040463)) (node (lf 3178789) (lf 747687701855387684) (lf 3178789) (lf 3178789))) (node (node (lf 83418980732527781374738436) (lf 8486529181489698734110) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8412670172895966150788) (lf 1144039658134372452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 891790796243009550) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359079) (lf 990900782826569796) (lf 3359079) (lf 3359079))) (node (node (lf 18144022454287) (lf 954858784151945262) (lf 18144022454287) (lf 18144022454287)) (node (lf 130305886822541) (lf 124807857881120) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 120956211626004) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1035923580733145134))) (node (node (node (lf 106501) (lf 981871586225405980) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 131956025983066) (lf 3959808043) (lf 3959808043)) (node (lf 119311441649815) (lf 666609713886167052) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 90163711868960) (lf 2072821) (lf 2072821))) (node (node (lf 918813498284261508) (lf 1080990361923141660) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279119913) (lf 1135024762163740750) (lf 66524279119913) (lf 66524279119913)) (node (lf 193519952724000) (lf 990906276626694156) (lf 193519952724000) (lf 193519952724000)) (node (lf 3522869) (lf 91263223595046) (lf 3522869) (lf 3522869))) (node (node (lf 118208171532435) (lf 102266124582956) (lf 118208171532435) (lf 118208171532435)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1044956069359321102) (lf 1941675) (lf 1941675)) (lf 3424627)) (node (node (lf 4228112399) (lf 9298185929530488422446) (lf 4228112399) (lf 4228112399)) (node (lf 5436465225) (lf 936838890701586468) (lf 5436465225) (lf 5436465225)) (node (lf 811059) (lf 990910675210141716) (lf 811059) (lf 811059)) (lf 1089656))) (node (node (node (lf 1630343) (lf 1135002771930857500) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 16912449656) (lf 11611234469) (lf 11611234469)) (node (lf 8120901657) (lf 693631311650439180) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 114354578391072) (lf 3211529) (lf 3211529))) (node (node (lf 1140973581) (lf 810734802398773278) (lf 1140973581) (lf 1140973581)) (node (lf 2072757) (lf 1144052852273938510) (lf 2072757) (lf 2072757)) (node (lf 9003074085041039229092) (lf 675618013592076302) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 118753161887792) (lf 3227973) (lf 3227973))) (node (node (lf 5973155865) (lf 1144008871808450604) (lf 5973155865) (lf 5973155865)) (node (lf 15638143177) (lf 124804502372372) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 747678904554356756) (lf 8389501029) (lf 8389501029)) (lf 3359103)) (node (node (lf 12013838499) (lf 1035926877187457076) (lf 12013838499) (lf 12013838499)) (node (lf 1728595) (lf 138002668585008) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 120956345647126) (lf 1728691) (lf 1728691)) (lf 1144026463994478599))) (node (node (node (lf 1253521) (lf 17046683676) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 9298140900131284402234) (lf 34637770711055) (lf 34637770711055)) (node (lf 9224362949183415074970) (lf 7231862344203410636812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 127550328651808) (lf 3277077) (lf 3277077))) (node (node (lf 1812111379) (lf 918821193455861790) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 1144030862041350228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 891790796242812942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 14764458040) (lf 3342681) (lf 3342681))) (node (node (lf 120409073868939) (lf 9297969756748374245422) (lf 120409073868939) (lf 120409073868939)) (node (lf 12249124497688531386380) (lf 1022407285701640218) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 990882087907393556) (lf 7584211047) (lf 7584211047)) (lf 837764097616855084)) (node (node (lf 8412526037914533249156) (lf 126456320278586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12544308434414017740820) (lf 1022425980218163268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547861) (lf 1044917583901868054) (lf 16443547861) (lf 16443547861)) (lf 1144030862511161428)))) (node (node (node (node (lf 1335429) (lf 1135033558256893957) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 125358553464916) (lf 3825541157) (lf 3825541157)) (node (lf 9003002018649834291348) (lf 639588115048153100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 120956614279194) (lf 1007707) (lf 1007707))) (node (node (lf 11476885643) (lf 117655797940252) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 9371981929517390020684) (lf 12550824099) (lf 12550824099)) (node (lf 6107619359) (lf 972854491232059404) (lf 6107619359) (lf 6107619359)) (node (lf 3326245) (lf 120957285302308) (lf 3326245) (lf 3326245))) (node (node (lf 117110136316053) (lf 1035914783767707678) (lf 117110136316053) (lf 117110136316053)) (node (lf 98531217785703672605851654) (lf 1144040757646000230) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 120955809021966) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359083) (lf 8560262135479863541828) (lf 3359083) (lf 3359083))) (node (node (lf 2214846487) (lf 1080959575597367342) (lf 2214846487) (lf 2214846487)) (node (lf 8707800064226900869260) (lf 138002668584992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192074449) (lf 120956211675156) (lf 132507192074449) (lf 132507192074449)) (lf 1144009971790233646))) (node (node (node (lf 1155205) (lf 1134993975837704220) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 126459138850916) (lf 11745452195) (lf 11745452195)) (node (lf 1108004270019068102) (lf 7305577262904345001996) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902529086) (lf 972867685371379744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81604190059559036492267526) (lf 139646433427484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1531963) (lf 1135026961187029070) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 6051198666989325418510) (lf 1892579) (lf 1892579)) (node (lf 3277113) (lf 1044926379994775590) (lf 3277113) (lf 3277113))) (node (node (lf 963857191877664902) (lf 117659287601196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 5973352521) (lf 1022407284896333838) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 7674521155976508391444) (lf 1958059) (lf 1958059)) (lf 3408249)) (node (node (lf 10671571094) (lf 1135002771931463726) (lf 10671571094) (lf 10671571094)) (node (lf 7583965261) (lf 1044959919126413348) (lf 7583965261) (lf 7583965261)) (node (lf 2056437) (lf 693636810148102166) (lf 2056437) (lf 2056437)) (lf 17046683655))) (node (node (node (lf 598033) (lf 1080962874132037660) (lf 598033) (lf 598033)) (node (lf 15906218149) (lf 8855355991966666555450) (lf 15906218149) (lf 15906218149)) (node (lf 119311374647496) (lf 990876589812301836) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326217) (lf 4161208352) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 10603839518) (lf 2214731789) (lf 2214731789)) (node (lf 69823216705583) (lf 981901275053113428) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 990874390923231246) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 972885277557686320) (lf 3260743) (lf 3260743))) (node (node (lf 118757524684948) (lf 9371927868729675431980) (lf 118757524684948) (lf 118757524684948)) (node (lf 6107553867) (lf 1130517865612050452) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 882786895388737556) (lf 8389500973) (lf 8389500973)) (lf 95666571690012)) (node (node (lf 1351717) (lf 8412679166894570913844) (lf 1351717) (lf 1351717)) (node (lf 14698586323) (lf 127558583386160) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 747680005273993238) (lf 8121131109) (lf 8121131109)) (lf 126452897726542))) (node (node (node (lf 1646745) (lf 1135009369000722460) (lf 1646745) (lf 1646745)) (node (lf 130853629149350) (lf 9371972912422530613306) (lf 130853629149350) (lf 130853629149350)) (node (lf 139103053766861) (lf 747674507178983436) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211543) (lf 120959432949792) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 1080950779504345118) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 1144031961552978006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 1044913185855111182) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 120960238354488) (lf 3539291) (lf 3539291))) (node (node (lf 981886983952621706) (lf 117659421818926) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 121510062301387) (lf 1022435873004388378) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 747678906165018644) (lf 7449927759) (lf 7449927759)) (lf 1035922479140667397)) (node (node (lf 10846892702916925472774) (lf 139650460008506) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119311307530389) (lf 124809335308356) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 990900779739562006) (lf 2023543) (lf 2023543)) (lf 1080981567373705302))))) (node (node (node (node (node (lf 286727) (lf 1035947767908483077) (lf 286727) (lf 286727)) (node (lf 783718705347707014) (lf 14227767374) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 134704738771141) (lf 1044959921408114758) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 84666153697306) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812045835) (lf 126450682937372) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688745) (lf 1026932871938031692) (lf 62125695688745) (lf 62125695688745)) (node (lf 745559) (lf 76969975087116) (lf 745559) (lf 745559)) (node (lf 3391773) (lf 1044943972181000224) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 8043744273325080887326) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 1144034160576233562) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 7674593210272011567118) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490145) (lf 120959567183934) (lf 3490145) (lf 3490145))) (node (node (lf 18143888187405) (lf 11677925422) (lf 18143888187405) (lf 18143888187405)) (node (lf 121510062301381) (lf 15234105376) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 81368021598228) (lf 16175194287) (lf 16175194287)) (lf 11678031918))) (node (node (node (lf 1204363) (lf 138547391594616) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 139652204838996) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 7231763265011608305676) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 7969930273233320935450) (lf 2056379) (lf 2056379))) (node (node (lf 80999653353768227677749252) (lf 1080983764853276700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 1035944469373550670) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523538463) (lf 990899679556829196) (lf 8523538463) (lf 8523538463)) (node (lf 3457325) (lf 936838887815757860) (lf 3457325) (lf 3457325))) (node (node (lf 1237015) (lf 7527055302971760164908) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 124803965255692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 8560172033800502018062) (lf 893003) (lf 893003)) (node (lf 3375473) (lf 8560262136579375169606) (lf 3375473) (lf 3375473))) (node (node (lf 34636696870935) (lf 9298122879135705120814) (lf 34636696870935) (lf 34636696870935)) (node (lf 7449747535) (lf 127558583386144) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587536) (lf 7674737328758622568468) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1089614))) (node (node (node (lf 122887) (lf 11677319196) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 131956831289446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1108003719927611542) (lf 675616912067182604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072817) (lf 91263626166304) (lf 2072817) (lf 2072817))) (node (node (lf 96217938911371) (lf 783713201815928862) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550824091) (lf 1135033558256894030) (lf 12550824091) (lf 12550824091)) (node (lf 107598678076773038304280644) (lf 7674512145478718750734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162431) (lf 120957419634726) (lf 3162431) (lf 3162431))) (node (node (lf 3825410071) (lf 139649520484396) (lf 3825410071) (lf 3825410071)) (node (lf 14564270279) (lf 124809334865934) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 693635709696950292) (lf 1663147) (lf 1663147)) (lf 3375485)) (node (node (lf 2214830105) (lf 131953475846196) (lf 2214830105) (lf 2214830105)) (node (lf 132505178579089) (lf 124809335062566) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 82466593570838) (lf 2023651) (lf 2023651)) (lf 954875280114745420))) (node (node (node (lf 1253511) (lf 639004) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 102262635085882) (lf 26941189349415) (lf 26941189349415)) (node (lf 12765696388194831515674) (lf 76969974956044) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 14764408864) (lf 3293453) (lf 3293453))) (node (node (lf 5436219409) (lf 131951999451166) (lf 5436219409) (lf 5436219409)) (node (lf 11732696719070832476190) (lf 1035944470581657684) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407277777095) (lf 8559982882616152113166) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 972891874627551280) (lf 3244369) (lf 3244369))) (node (node (lf 50031738740763) (lf 9371972904725949218860) (lf 50031738740763) (lf 50031738740763)) (node (lf 14698504387) (lf 1022408384944848918) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 1044916484389994516) (lf 16980484325) (lf 16980484325)) (lf 86870478929950)) (node (node (lf 88255274414894044227608580) (lf 8855419039062914973748) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14430134419) (lf 15235514424) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 936831191234248726) (lf 8389566517) (lf 8389566517)) (lf 138547391594574)))) (node (node (node (node (lf 548875) (lf 125353252028516) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 15435874382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510330671253) (lf 124809335406672) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295513) (lf 120956614082586) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9597722763) (lf 139646433083420) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 1144026463994495052) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 712783) (lf 120955674689548) (lf 712783) (lf 712783)) (node (lf 3211553) (lf 120960775290912) (lf 3211553) (lf 3211553))) (node (node (lf 29139004497941) (lf 9371909846634584522782) (lf 29139004497941) (lf 29139004497941)) (node (lf 7822338331541218279556) (lf 9298240002412830916708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 936826793187737614) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391845) (lf 1044953867785797694) (lf 3391845) (lf 3391845))) (node (node (lf 1279039888305586188) (lf 918829986730311726) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 121510062301325) (lf 16844832800) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144046262788341934) (lf 1044916484390125588) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 95666437734446))) (node (node (node (lf 1597587) (lf 10603446300) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 666609712812425228) (lf 119311441748167) (lf 119311441748167)) (node (lf 208915598884980) (lf 8560262112390119358490) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 112711552835723) (lf 1035953265466703900) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 981902372551442510) (lf 99517816152213) (lf 99517816152213)) (node (lf 729121) (lf 990900779068473356) (lf 729121) (lf 729121)) (node (lf 3244337) (lf 990906278237306916) (lf 3244337) (lf 3244337))) (node (node (lf 10256777031044749778950) (lf 810742496161595436) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4899528773) (lf 124803965501452) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 7969930266636251168782) (lf 1941731) (lf 1941731)) (node (lf 3482023) (lf 1044956073788506192) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 8486529190285791756334) (lf 34636696838159) (lf 34636696838159)) (node (lf 1712209) (lf 1022424878559035428) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7969930269934786052116) (lf 974931) (lf 974931)) (lf 15301910628))) (node (node (node (lf 1171591) (lf 1035923578652311580) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292772) (lf 16107110512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8120901719) (lf 7969669056758351577100) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 3758489632) (lf 3514795) (lf 3514795))) (node (node (lf 783713206245908614) (lf 7527082316872943042590) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1532077) (lf 1144046255204073550) (lf 1532077) (lf 1532077)) (node (lf 128108474179749) (lf 5682272792713718054926) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 14764408880) (lf 3350935) (lf 3350935))) (node (node (lf 5972893717) (lf 1026915279751987244) (lf 5972893717) (lf 5972893717)) (node (lf 15638012101) (lf 124804502257684) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 990876590349172756) (lf 8389533805) (lf 8389533805)) (lf 3473789)) (node (node (lf 2617548835) (lf 918833285265195060) (lf 2617548835) (lf 2617548835)) (node (lf 131955422757008) (lf 114355853721648) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056371) (lf 891795194289324054) (lf 2056371) (lf 2056371)) (lf 112159112495180))) (node (node (node (lf 1253509) (lf 16107044892) (lf 1253509) (lf 1253509)) (node (lf 34637904994319) (lf 9298113878533520130106) (lf 34637904994319) (lf 34637904994319)) (node (lf 1126020867820241098) (lf 972854491231813644) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293455) (lf 114354578505760) (lf 3293455) (lf 3293455))) (node (node (lf 114358941237388) (lf 9297996769550045495326) (lf 114358941237388) (lf 114358941237388)) (node (lf 13356277955) (lf 9298239993616737894484) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 78069083930638) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 1044953867785797680) (lf 3490133) (lf 3490133))) (node (node (lf 120407194820747) (lf 810743595673223214) (lf 120407194820747) (lf 120407194820747)) (node (lf 44535388872717) (lf 124809334931478) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 738671706910261268) (lf 15906480301) (lf 15906480301)) (lf 1144001175831429150)) (node (node (lf 125906229436579) (lf 1026919679140855860) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933972254741) (lf 124808529051710) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 972859988790149142) (lf 16980549861) (lf 16980549861)) (lf 139647037456462)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144039658738401380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 17046683726) (lf 3825541159) (lf 3825541159)) (node (lf 9003002018649834406036) (lf 1044959922616074328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496542763149099064) (lf 84666153828378) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403045515) (lf 981902372551442460) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 1026932873280389196) (lf 12550840499) (lf 12550840499)) (node (lf 647199) (lf 120955674755084) (lf 647199) (lf 647199)) (node (lf 3195173) (lf 90163711967268) (lf 3195173) (lf 3195173))) (node (node (lf 83418980840614172431630340) (lf 1026907584512950302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 936826793187803150) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408231) (lf 8560181070686570725444) (lf 3408231) (lf 3408231))) (node (node (lf 2214846491) (lf 963865983540903982) (lf 2214846491) (lf 2214846491)) (node (lf 130306960629901) (lf 138001997414432) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992432) (lf 1044916484390191124) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1080959577006932014))) (node (node (node (lf 172037) (lf 1026907583170199580) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 14630715482) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 666609714423037964) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072813) (lf 90164114522144) (lf 2072813) (lf 2072813))) (node (node (lf 918828891447050372) (lf 126451891093532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405154423310975000) (lf 1144031961552699470) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 827491) (lf 8560226075896518934540) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 936839987327270950) (lf 3178809) (lf 3178809))) (node (node (lf 711652314142883974) (lf 112161729380396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5436416069) (lf 124809334849548) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 675621310113693716) (lf 1958115) (lf 1958115)) (lf 3506547)) (node (node (lf 87421577519247) (lf 8855473078959908634670) (lf 87421577519247) (lf 87421577519247)) (node (lf 7583965263) (lf 1130517866685792292) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 1044956069761974292) (lf 679987) (lf 679987)) (lf 16912523388))) (node (node (node (lf 598023) (lf 1144009971319816220) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 17046683768) (lf 95119232770189) (lf 95119232770189)) (node (lf 103972048106303450790821912) (lf 693631312187310092) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 118753161773088) (lf 3227913) (lf 3227913))) (node (node (lf 2214731791) (lf 9371756724247253647390) (lf 2214731791) (lf 2214731791)) (node (lf 2072749) (lf 8855401042256591503444) (lf 2072749) (lf 2072749)) (node (lf 8707908163813707907236) (lf 7305586271203111387150) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 14764458032) (lf 3342661) (lf 3342661))) (node (node (lf 10268893333) (lf 9371900847131911159852) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 1022424877485293588) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 81367081943060) (lf 7315693645) (lf 7315693645)) (lf 3383707)) (node (node (lf 11476983971) (lf 1080962874132250676) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 124809065988144) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1044917583901622294) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117656804573262))) (node (node (node (lf 1384593) (lf 102259816349724) (lf 1384593) (lf 1384593)) (node (lf 96218744414351) (lf 9371927876426256826426) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126020317460381850) (lf 7674584201973245181964) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293461) (lf 891820483057057824) (lf 3293461) (lf 3293461))) (node (node (lf 1812127763) (lf 963857187447881758) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 9371927891819419615318) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 936826793187606542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 936856480001851448) (lf 3359067) (lf 3359067))) (node (node (lf 837756402512576650) (lf 102266258800686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12249124496039062568972) (lf 124804904910874) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211023) (lf 8560027921910960783380) (lf 7584211023) (lf 7584211023)) (lf 918828890909671468)) (node (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12544308436063486509076) (lf 1022431477776384068) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443547829) (lf 7305793441184017317910) (lf 16443547829) (lf 16443547829)) (lf 1026938371845161046)))) (node (node (node (node (lf 1597573) (lf 1144040757645852677) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 126458065109076) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 6124958620587021942796) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 120956614328346) (lf 1007675) (lf 1007675))) (node (node (lf 13624369291) (lf 1135024762163740700) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 9298239989218691383372) (lf 12550824083) (lf 12550824083)) (node (lf 8523571279) (lf 120955674804236) (lf 8523571279) (lf 8523571279)) (node (lf 3162407) (lf 1044925280483147812) (lf 3162407) (lf 3162407))) (node (node (lf 810731505810817156) (lf 9372026940224896368670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 98531217821732469624815622) (lf 1135039055815180400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 1044913185855356942) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391851) (lf 1044956072983199812) (lf 3391851) (lf 3391851))) (node (node (lf 34636831121423) (lf 95665565319214) (lf 34636831121423) (lf 34636831121423)) (node (lf 8707854109071898132620) (lf 124809065988128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 1044916484390240276) (lf 16175194321) (lf 16175194321)) (lf 12080685108))) (node (node (node (lf 1220741) (lf 1144001175226662940) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 131956697071716) (lf 12550791339) (lf 12550791339)) (node (lf 972895731106496662) (lf 7674512144379207122956) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783983) (lf 120957285204000) (lf 17114783983) (lf 17114783983))) (node (node (lf 81605370651179753903570950) (lf 6641602572536254922782) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11585104751532957909034) (lf 1144034160575987790) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859779) (lf 6124985643284297842702) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 936839987327336486) (lf 3309881) (lf 3309881))) (node (node (lf 963857191810515078) (lf 119858310889516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7047094345) (lf 124804099604494) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 7969669061156398088212) (lf 1859787) (lf 1859787)) (lf 3424633)) (node (node (lf 10671571086) (lf 12080234548) (lf 10671571086) (lf 10671571086)) (node (lf 7583965257) (lf 124805710217254) (lf 7583965257) (lf 7583965257)) (node (lf 2007267) (lf 7674539171474529533974) (lf 2007267) (lf 2007267)) (lf 1080966174076698682))) (node (node (node (lf 598041) (lf 98964099989532) (lf 598041) (lf 598041)) (node (lf 130303739076749) (lf 9298077849736501100602) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311374647448) (lf 8559982881516640485388) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178765) (lf 107756703383584) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 117658348077086) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705567) (lf 9298140914424935563348) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 693632410088325134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 120959432949808) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 8486529189186280128556) (lf 1269787) (lf 1269787)) (node (lf 5302214667) (lf 124809334915092) (lf 5302214667) (lf 5302214667)) (node (lf 7315497005) (lf 891794094777696276) (lf 7315497005) (lf 7315497005)) (lf 126450682527749)) (node (node (lf 55528894341157) (lf 8486466143189543338036) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 124807723647032) (lf 14295916739) (lf 14295916739)) (node (lf 8121131093) (lf 7305658333195195957270) (lf 8121131093) (lf 8121131093)) (lf 131950321729614))) (node (node (node (lf 1646761) (lf 1144016568389681180) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 1144016568390189114) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139103053717709) (lf 747674508118507532) (lf 139103053717709) (lf 139103053717709)) (node (lf 3227927) (lf 1044942872669356064) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 86869472296990) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 8486529214475047567450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 738668408375377934) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277151) (lf 1044949469739221048) (lf 3277151) (lf 3277151))) (node (node (lf 981886983751221386) (lf 119858445107246) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 114912724082829) (lf 124809334964250) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 7674593213570546450452) (lf 7449927727) (lf 7449927727)) (lf 1080958477495304236)) (node (node (lf 88859811084653856798556166) (lf 126457528238156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510330785941) (lf 1044959921273897028) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523817079) (lf 990906277297782806) (lf 8523817079) (lf 8523817079)) (lf 117656670634070))))) (node (node (node (node (node (lf 548871) (lf 1080983766262743130) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 14362001486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311307415701) (lf 972891875365814352) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 84666556350490) (lf 17114783975) (lf 17114783975))) (node (node (lf 2885787659) (lf 131948912164892) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 1035940071326990412) (lf 62125695672337) (lf 62125695672337)) (node (lf 745551) (lf 882782497342357516) (lf 745551) (lf 745551)) (node (lf 3490077) (lf 972891874627551264) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 8486466131094915432478) (lf 12013756563) (lf 12013756563)) (node (lf 117111747322053) (lf 1035953266674679908) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227497) (lf 7969741115451901263886) (lf 62129454227497) (lf 62129454227497)) (node (lf 3514795) (lf 972891874627551294) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 138550143057966) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 130306155323589) (lf 16844718112) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 936830091722620948) (lf 17114718439) (lf 17114718439)) (lf 11677319175))) (node (node (node (lf 1335435) (lf 139646903238776) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 126458199326806) (lf 15637749927) (lf 15637749927)) (node (lf 5839052823) (lf 7305550241306580729868) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 990906277566218266) (lf 2072701) (lf 2072701))) (node (node (lf 81000833945388945089052676) (lf 119854821228572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716796102272647188) (lf 116556286296142) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8523472927) (lf 8560172032700990390284) (lf 8523472927) (lf 8523472927)) (node (lf 3522861) (lf 972867685371592740) (lf 3522861) (lf 3522861))) (node (node (lf 10256524826167014998022) (lf 8486285994806401679404) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1035945575462789254) (lf 1022407284762116108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811051) (lf 7969885230639977381902) (lf 811051) (lf 811051)) (node (lf 3408241) (lf 1044956073117417542) (lf 3408241) (lf 3408241))) (node (node (lf 2080595991) (lf 8855419035764380090414) (lf 2080595991) (lf 2080595991)) (node (lf 5436465167) (lf 138004279394336) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 7969885233938512265236) (lf 958563) (lf 958563)) (lf 638983))) (node (node (node (lf 188423) (lf 95662746484764) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 15436021862) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 675616913140924428) (lf 1777753) (lf 1777753)) (node (lf 17047716080) (lf 936839987327189024) (lf 17047716080) (lf 17047716080))) (node (node (lf 6420178585566483398790) (lf 9297942726354516951070) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550758555) (lf 1144040757645852750) (lf 12550758555) (lf 12550758555)) (node (lf 107598678076773038304280612) (lf 7969660050658608447502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244351) (lf 990906278371524646) (lf 3244351) (lf 3244351))) (node (node (lf 5972893719) (lf 9371783753541599313964) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 1022401787740766228) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 693635710233821204) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391869)) (node (node (lf 2214830097) (lf 12080578612) (lf 2214830097) (lf 2214830097)) (node (lf 131955422757064) (lf 1044959919260631078) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023635) (lf 82467130441750) (lf 2023635) (lf 2023635)) (lf 1026932874152804428))) (node (node (node (lf 1384583) (lf 14362001436) (lf 1384583) (lf 1384583)) (node (lf 26941189349391) (lf 1135009369000886330) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439179) (lf 882782497342226444) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 127550328602656) (lf 3162383) (lf 3162383))) (node (node (lf 9731956877) (lf 10604183582) (lf 9731956877) (lf 9731956877)) (node (lf 1432213954964602910) (lf 9298194957620464107604) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 131407277777063) (lf 738668406630514702) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 120960238354480) (lf 3260753) (lf 3260753))) (node (node (lf 102815008776339) (lf 9372026947921477763116) (lf 102815008776339) (lf 102815008776339)) (node (lf 14698504331) (lf 1022425977131155478) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 6125057704176870785044) (lf 15906676941) (lf 15906676941)) (lf 963857190736281630)) (node (node (lf 99517145063587) (lf 981883682867068980) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698569923) (lf 16846127160) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 82467533291542) (lf 7852564565) (lf 7852564565)) (lf 138547525812302)))) (node (node (node (node (lf 286739) (lf 125352379449351) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 16107044942) (lf 1384489) (lf 1384489)) (node (lf 134705007206549) (lf 138003474939984) (lf 134705007206549) (lf 134705007206549)) (node (lf 66527500640313) (lf 1044919782924877850) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403029131) (lf 1035944469373550620) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 8855401037858544992332) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1040471) (lf 1044912086343614476) (lf 1040471) (lf 1040471)) (node (lf 3244321) (lf 1044953867785797664) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 9298140884738121613342) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 9372026978707803340900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 120955808907278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424613) (lf 127558113624126) (lf 3424613) (lf 3424613))) (node (node (lf 1302559) (lf 8855355985369596788782) (lf 1302559) (lf 1302559)) (node (lf 130306155323533) (lf 124807723647008) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 936830091722686484) (lf 1974385) (lf 1974385)) (lf 1026916381478387758))) (node (node (node (lf 1597603) (lf 86866653331484) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 139652339056726) (lf 3154485291) (lf 3154485291)) (node (lf 119311441748119) (lf 6051198665889813790732) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915598884972) (lf 1044956070164627482) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 112711552868493) (lf 1080989262411497500) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056213) (lf 1080981565829988430) (lf 12148056213) (lf 12148056213)) (node (lf 663585) (lf 8560181039900245147660) (lf 663585) (lf 663585)) (node (lf 3260721) (lf 8560226089090658467876) (lf 3260721) (lf 3260721))) (node (node (lf 118207768879251) (lf 8043591158634331406380) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416071) (lf 1022424876948422668) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 990906276760911886) (lf 2056429) (lf 2056429)) (lf 3506545)) (node (node (lf 2080563215) (lf 8855464071760653877294) (lf 2080563215) (lf 2080563215)) (node (lf 5436465229) (lf 936838889090973732) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 990906277163565076) (lf 974899) (lf 974899)) (lf 15436128358))) (node (node (node (lf 1237127) (lf 1080959575597105180) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 138554572243056) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8120901717) (lf 990874390789013516) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 4161142816) (lf 3383707) (lf 3383707))) (node (node (lf 783713206178758790) (lf 810734799580200990) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2072763) (lf 138546787582030) (lf 2072763) (lf 2072763)) (node (lf 134705543946405) (lf 675618011578810382) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 127550328602672) (lf 3547567) (lf 3547567))) (node (node (lf 3825475609) (lf 94566053691436) (lf 3825475609) (lf 3825475609)) (node (lf 14564335817) (lf 137998641790996) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 8559982885914686996500) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 11208532131) (lf 8855355988668131672116) (lf 11208532131) (lf 11208532131)) (node (lf 131955422724240) (lf 124808529051696) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 936831191234117654) (lf 1859795) (lf 1859795)) (lf 1135019265209892940))) (node (node (node (lf 1384581) (lf 983068) (lf 1384581) (lf 1384581)) (node (lf 61027123601455) (lf 9298122885732774887482) (lf 61027123601455) (lf 61027123601455)) (node (lf 1126020867820241050) (lf 120955674558476) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3178773) (lf 118753161887776) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 9371783745845017919518) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 9372026969911710318676) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 78069486583822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 114354578505784) (lf 3424599) (lf 3424599))) (node (node (lf 120409073901723) (lf 8486313017503677579310) (lf 120409073901723) (lf 120409073901723)) (node (lf 12249124497688531386436) (lf 138003474464790) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9298240007367613317292) (lf 7231862348601457147924) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 783720902088310828)) (node (node (lf 6641602578041397330052) (lf 112162668904506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12544308436063486623812) (lf 124809065988158) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549845) (lf 1044917583901818902) (lf 16980549845) (lf 16980549845)) (lf 1035944469373550597)))) (node (node (node (node (lf 1138821) (lf 1080990363332509798) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 117661971955796) (lf 7046766631) (lf 7046766631)) (node (lf 9002984002601856041108) (lf 127558584336488) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1024123) (lf 972862187813339162) (lf 1024123) (lf 1024123))) (node (node (lf 11476787339) (lf 1035945568885194780) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 9298185946023162839116) (lf 12148170915) (lf 12148170915)) (node (lf 1040415) (lf 882782497342472204) (lf 1040415) (lf 1040415)) (node (lf 3227941) (lf 936838887815643172) (lf 3227941) (lf 3227941))) (node (node (lf 83418980840616371656237060) (lf 9298185920734395400222) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 56630687948871) (lf 9372026979807314968678) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388489) (lf 936826793187852302) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424615) (lf 7969930296323065118788) (lf 3424615) (lf 3424615))) (node (node (lf 18144022421519) (lf 981880382318821422) (lf 18144022421519) (lf 18144022421519)) (node (lf 8707854109071898132676) (lf 114355853721632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 882786895388983316) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666438078510))) (node (node (node (lf 303109) (lf 1035914782559158300) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 138553095848026) (lf 11611234467) (lf 11611234467)) (node (lf 118211661586583) (lf 666609714825691148) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072797) (lf 882795691481792544) (lf 2072797) (lf 2072797))) (node (node (lf 918828891648401540) (lf 1135033558256893980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1405189058262794264) (lf 1026940568519524430) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 843875) (lf 990910674673270796) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 972868784883105830) (lf 3211577) (lf 3211577))) (node (node (lf 7895918115861830975622) (lf 11543363628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5973286981) (lf 138003474382860) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 675621311724306452) (lf 2056431) (lf 2056431)) (lf 3252619)) (node (node (lf 87421510402190) (lf 1035923579860729902) (lf 87421510402190) (lf 87421510402190)) (node (lf 5436465169) (lf 124809335046180) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395718072385586) (lf 693636808134836246) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 17046683653))) (node (node (node (lf 335877) (lf 98961281417244) (lf 335877) (lf 335877)) (node (lf 11611234445) (lf 139654889193596) (lf 11611234445) (lf 11611234445)) (node (lf 119311441764553) (lf 693631312589963276) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 14764343328) (lf 3260681) (lf 3260681))) (node (node (lf 3288473615) (lf 102265185058846) (lf 3288473615) (lf 3288473615)) (node (lf 138550948823212) (lf 9298122900026426048596) (lf 138550948823212) (lf 138550948823212)) (node (lf 9003056068993060733092) (lf 7674521152677973508110) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 127550328651824) (lf 3162439) (lf 3162439))) (node (node (lf 14563877015) (lf 981879284820557868) (lf 14563877015) (lf 14563877015)) (node (lf 5302231115) (lf 1022425976996937748) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 81367618813972) (lf 7315693613) (lf 7315693613)) (lf 3408255)) (node (node (lf 12013854883) (lf 98964100202548) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 15235514416) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 738672805482364950) (lf 2007157) (lf 2007157)) (lf 125353251864654))) (node (node (node (lf 1646737) (lf 1080966172666970140) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 1026922977675739194) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733455565) (lf 7969732107153134878732) (lf 121510733455565) (lf 121510733455565)) (node (lf 3326229) (lf 936856480001851424) (lf 3326229) (lf 3326229))) (node (node (lf 3422773267) (lf 981871586225799198) (lf 3422773267) (lf 3422773267)) (node (lf 55531042054213) (lf 8486529212276024311894) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 972855590743441422) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 1044942872669356088) (lf 3440987) (lf 3440987))) (node (node (lf 981871590588432522) (lf 112161863598126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12249124497688531337228) (lf 1022424877887946778) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584210991) (lf 747678905225494548) (lf 7584210991) (lf 7584210991)) (lf 94566926106668)) (node (node (lf 8412526040113757855876) (lf 12483231802) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121510599237843) (lf 1130517868833275972) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443416757) (lf 7674737329858134196246) (lf 16443416757) (lf 16443416757)) (lf 1035945568885194757)))) (node (node (node (node (lf 1138823) (lf 1144040757645852679) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 131955623329876) (lf 3825606697) (lf 3825606697)) (node (lf 48934106587207) (lf 639588116121894924) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072827) (lf 7969876230037792391194) (lf 2072827) (lf 2072827))) (node (node (lf 1155085) (lf 1144031961552699420) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 9372026965513663807564) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107553823) (lf 1044912086343729164) (lf 6107553823) (lf 6107553823)) (node (lf 3227943) (lf 936838887815708708) (lf 3227943) (lf 3227943))) (node (node (lf 954846693886673028) (lf 1134993975838441502) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 7305793436785970806798) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 2214846479) (lf 1135002771931119662) (lf 2214846479) (lf 2214846479)) (node (lf 8707854107422429315212) (lf 138003205521440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177961) (lf 7305793440084505690132) (lf 16175177961) (lf 16175177961)) (lf 1035926877187244037))) (node (node (node (lf 1351813) (lf 11543085084) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 15301804132) (lf 11745452171) (lf 11745452171)) (node (lf 1108004270019068054) (lf 7969660049559096819724) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204511772910) (lf 1044925280483049504) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 81605370723237347941498886) (lf 94568603549726) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751532957909018) (lf 125352379449422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859747) (lf 666610813397794830) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 972868784883171366) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (node (lf 7047159881) (lf 1022425976594284558) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 990874391325884436) (lf 1859755) (lf 1859755)) (lf 3449251)) (node (node (lf 10671538318) (lf 116560312827956) (lf 10671538318) (lf 10671538318)) (node (lf 7583965201) (lf 1022425978204897318) (lf 7583965201) (lf 7583965201)) (node (lf 2007251) (lf 990876590483390486) (lf 2007251) (lf 2007251)) (lf 102263507845178))) (node (node (node (lf 598057) (lf 1135006070465789980) (lf 598057) (lf 598057)) (node (lf 15906218125) (lf 9371864826031473524794) (lf 15906218125) (lf 15906218125)) (node (lf 119311374549144) (lf 747674506507845644) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195149) (lf 108856349229088) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 119857371365406) (lf 5435957261) (lf 5435957261)) (node (lf 69823216607263) (lf 8486529211176512684116) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 693632411162066958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 1044942872669356080) (lf 3457357) (lf 3457357))) (node (node (lf 32437673631771) (lf 8855464070661142249516) (lf 32437673631771) (lf 32437673631771)) (node (lf 13758980291) (lf 138003474448404) (lf 13758980291) (lf 13758980291)) (node (lf 16175177957) (lf 936830091722489876) (lf 16175177957) (lf 16175177957)) (lf 138547391594524)) (node (node (lf 88253503491431971867082756) (lf 8855401024664405458996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295916691) (lf 124808529051704) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 7674593214670058078230) (lf 8121131061) (lf 8121131061)) (lf 131950455947342))) (node (node (node (lf 7379454317793767374980) (lf 112155421147164) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130853629149326) (lf 954875276826361932) (lf 130853629149326) (lf 130853629149326)) (node (lf 138553297944788) (lf 7674593209172499939340) (lf 138553297944788) (lf 138553297944788)) (node (lf 3277079) (lf 936857579513495584) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 1134993975838097438) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115943860034904068) (lf 9371972930014716657754) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243913) (lf 7305649321597894688782) (lf 62129454243913) (lf 62129454243913)) (node (lf 3318163) (lf 127558113624120) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 125356003328046) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849541) (lf 138003474497562) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 990883187419037716) (lf 8523735087) (lf 8523735087)) (lf 94566926450732)) (node (node (lf 96218610196643) (lf 131955086458956) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510599237829) (lf 1130517868967493702) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147495) (lf 1044956069896192022) (lf 8121147495) (lf 8121147495)) (lf 117656804851798))))) (node (node (node (node (node (lf 155659) (lf 1035953267547095140) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 14630469710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134704738771093) (lf 1022435876628267088) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 936833390257373210) (lf 17114783959) (lf 17114783959))) (node (node (lf 5033271307) (lf 8053702684) (lf 5033271307) (lf 5033271307)) (node (lf 11215841098488869093392) (lf 112158239735884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1040475) (lf 936825693676109836) (lf 1040475) (lf 1040475)) (node (lf 3522845) (lf 120960238354464) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 8855401012569777553438) (lf 14161240211) (lf 14161240211)) (node (lf 125907840344261) (lf 9298194966416557129828) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 990883187016384526) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539297) (lf 120960238354494) (lf 3539297) (lf 3539297))) (node (node (lf 1279039888305635340) (lf 139649654702126) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 114912724033677) (lf 15234170912) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 972858889278455828) (lf 16040911023) (lf 16040911023)) (lf 837765197128482862))) (node (node (node (lf 1597579) (lf 1144052852743716988) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 131955757547606) (lf 15637749925) (lf 15637749925)) (node (lf 7986667543) (lf 7969633027961332547596) (lf 7986667543) (lf 7986667543)) (node (lf 1711436586065756268) (lf 8560226083593100328986) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000834017446539126980612) (lf 1135026961187029020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170917) (lf 1135023662652096590) (lf 12148170917) (lf 12148170917)) (node (lf 12913288354633530064926) (lf 7674737324360576057356) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3178801) (lf 120957285416996) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 783720901215895596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1035945575395639430) (lf 124803965386764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133264657432618) (lf 990900779202691086) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3441009) (lf 990910679236673616) (lf 3441009) (lf 3441009))) (node (node (lf 2080595983) (lf 981880384332185646) (lf 2080595983) (lf 2080595983)) (node (lf 5302181903) (lf 124805575999524) (lf 5302181903) (lf 5302181903)) (node (lf 958515) (lf 990900779605344276) (lf 958515) (lf 958515)) (lf 1105998))) (node (node (node (lf 319495) (lf 963865983540641820) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 138553901154406) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973401685) (lf 675616914080448524) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 120957419438112) (lf 3293443) (lf 3293443))) (node (node (lf 711647915559436422) (lf 9371729702649489375262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1126002723126591642) (lf 131949449314382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 107598678076771388835266596) (lf 990873291411587086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 114354578456624) (lf 3277119) (lf 3277119))) (node (node (lf 2214797333) (lf 918828887218683948) (lf 2214797333) (lf 2214797333)) (node (lf 14027399365) (lf 124804502126612) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 693635710636474388) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 10625473221738958618640) (lf 138550545711156) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912656949392) (lf 15234170928) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023603) (lf 82467533094934) (lf 2023603) (lf 2023603)) (lf 1035940071326973957))) (node (node (node (lf 1646727) (lf 14630469660) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1144016568389845050) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510733439131) (lf 891789696731185164) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 107756703432736) (lf 3244303) (lf 3244303))) (node (node (lf 14026940559) (lf 138549069316126) (lf 14026940559) (lf 14026940559)) (node (lf 1597507) (lf 9371981933915436531796) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 747675606019473422) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293521) (lf 1044949469739221040) (lf 3293521) (lf 3293521))) (node (node (lf 120407194820755) (lf 9372080991117006307372) (lf 120407194820755) (lf 120407194820755)) (node (lf 1679437) (lf 1130517865746268182) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 738671705970737172) (lf 15906676909) (lf 15906676909)) (lf 981871589245796382)) (node (node (lf 125905424130211) (lf 8486529193584326639668) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698569875) (lf 127558583386168) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 882787994900561942) (lf 7852564533) (lf 7852564533)) (lf 139646903238734)))) (node (node (node (node (lf 548883) (lf 1135032459349426276) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 983118) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834406084) (lf 1044959922079203408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466164312) (lf 7969732114849716273178) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476770955) (lf 1135023662652096540) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 981896877006602316) (lf 1466419) (lf 1466419)) (node (lf 712735) (lf 936825693676175372) (lf 712735) (lf 712735)) (node (lf 3277089) (lf 127558113624096) (lf 3277089) (lf 3277089))) (node (node (lf 83417800140907063963435012) (lf 9371927861033094037534) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8412670170696942895236) (lf 1135032458745413732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404901) (lf 1044913185855242254) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457381) (lf 7674737355146901635140) (lf 3457381) (lf 3457381))) (node (node (lf 18144022454295) (lf 9371864819434403758126) (lf 18144022454295) (lf 18144022454295)) (node (lf 121509793800333) (lf 138001863180320) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 972858889278521364) (lf 62129454063665) (lf 62129454063665)) (lf 1035923578652311557))) (node (node (node (lf 7158066364012550996100) (lf 963857187447488540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 126458467762266) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415303) (lf 6124985642184786214924) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 90163174998048) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 774698310208405636) (lf 125352379449372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098977826827436180) (lf 117655797940302) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973352481) (lf 7969930265536739541004) (lf 5973352481) (lf 5973352481)) (node (lf 3309873) (lf 1044956070835716132) (lf 3309873) (lf 3309873))) (node (node (lf 118208171548823) (lf 9371756731943835041836) (lf 118208171548823) (lf 118208171548823)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 8560226076996030562318) (lf 1941707) (lf 1941707)) (lf 3539313)) (node (node (lf 4228112407) (lf 1026916380605972526) (lf 4228112407) (lf 4228112407)) (node (lf 62127843434573) (lf 1022431475628900388) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 8560226080294565445652) (lf 811091) (lf 811091)) (lf 16107217008))) (node (node (node (lf 1368199) (lf 95665565057052) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 139654083887216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120901705) (lf 6125012663782550487052) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 107756703318048) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 8412526032412612132894) (lf 1187857) (lf 1187857)) (node (lf 1482925) (lf 139646433427534) (lf 1482925) (lf 1482925)) (node (lf 9003074085041039229124) (lf 675618012652552206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195205) (lf 114354578505776) (lf 3195205) (lf 3195205))) (node (node (lf 5972959257) (lf 1135001672419491884) (lf 5972959257) (lf 5972959257)) (node (lf 15638077641) (lf 124804502323220) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 738671705165398036) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 11476967587) (lf 963869282075787316) (lf 11476967587) (lf 11476967587)) (node (lf 1080978823225868432) (lf 114357464334384) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 972859988789952534) (lf 1859763) (lf 1859763)) (lf 1144026464464650316))) (node (node (node (lf 1646725) (lf 16912449564) (lf 1646725) (lf 1646725)) (node (lf 34637770743823) (lf 9371909862027747311674) (lf 34637770743823) (lf 34637770743823)) (node (lf 1126020867820175514) (lf 1044912086343483404) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195157) (lf 14764458016) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 918821190637289502) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 1135023662652391508) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 882783596853854222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277145) (lf 118753161887800) (lf 3277145) (lf 3277145))) (node (node (lf 120409073868947) (lf 810743598491795502) (lf 120409073868947) (lf 120409073868947)) (node (lf 12248998395249496195084) (lf 124804904779802) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999)) (lf 11543814188)) (node (node (lf 8412490009117514285188) (lf 12482887738) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12544308436063486623764) (lf 127558583386174) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 936831191234363414) (lf 16980549813) (lf 16980549813)) (lf 1135023663256404052)))) (node (node (node (node (lf 1204357) (lf 126451891093509) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 119860995244116) (lf 3288670245) (lf 3288670245)) (node (lf 9003002017000365523092) (lf 5460875833932270125068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 120956614213658) (lf 1040507) (lf 1040507))) (node (node (lf 13624270987) (lf 1080981565829988380) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1035940072535146572) (lf 12148170899) (lf 12148170899)) (node (lf 6107619407) (lf 936825693676224524) (lf 6107619407) (lf 6107619407)) (node (lf 3309861) (lf 972867685371478052) (lf 3309861) (lf 3309861))) (node (node (lf 117110136283283) (lf 9371972897029367824414) (lf 117110136283283) (lf 117110136283283)) (node (lf 98530627489893313900199942) (lf 1135033558257041510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 972855590743687182) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457383) (lf 8560226106682844512324) (lf 3457383) (lf 3457383))) (node (node (lf 34636831121431) (lf 1035923578652573742) (lf 34636831121431) (lf 34636831121431)) (node (lf 8117504253868195217548) (lf 124808529051680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194345) (lf 936830091722735636) (lf 16175194345) (lf 16175194345)) (lf 1135002772535476270))) (node (node (node (lf 565253) (lf 86869471903772) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 139652607492186) (lf 11611234443) (lf 11611234443)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 936838887815544864) (lf 2089087) (lf 2089087))) (node (node (lf 43433863667727) (lf 131949449314332) (lf 43433863667727) (lf 43433863667727)) (node (lf 11511308765289616048152) (lf 119854821228622) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876195) (lf 1044956069225103372) (lf 1876195) (lf 1876195)) (node (lf 3227961) (lf 120957419520038) (lf 3227961) (lf 3227961))) (node (node (lf 963853893275631750) (lf 116559775957036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7047028805) (lf 124804099473422) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 675621312126959636) (lf 1958091) (lf 1958091)) (lf 3375481)) (node (node (lf 87421510402190) (lf 9298194936729743179822) (lf 87421510402190) (lf 87421510402190)) (node (lf 5436448841) (lf 138003474579492) (lf 5436448841) (lf 5436448841)) (node (lf 2023669) (lf 693636809208578070) (lf 2023669) (lf 2023669)) (lf 17046741118))) (node (node (node (lf 335889) (lf 1035926877187244060) (lf 335889) (lf 335889)) (node (lf 11611185293) (lf 918836583800078394) (lf 11611185293) (lf 11611185293)) (node (lf 119311441764505) (lf 7674539165976971395084) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 127550328537120) (lf 3293449) (lf 3293449))) (node (node (lf 5435957263) (lf 112160789856286) (lf 5435957263) (lf 5435957263)) (node (lf 34638576082975) (lf 9371909876321398472788) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074083391570215076) (lf 7969669057857863204878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 936856480001851440) (lf 3211591) (lf 3211591))) (node (node (lf 14563877013) (lf 9298140892434703007788) (lf 14563877013) (lf 14563877013)) (node (lf 6107537483) (lf 1022431474555158548) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 81368021467156) (lf 8389501005) (lf 8389501005)) (lf 95666437472284)) (node (node (lf 8338730055520019054755) (lf 1135006070466002996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430150867) (lf 16846127152) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 738672806019235862) (lf 8389599349) (lf 8389599349)) (lf 126450682937349))) (node (node (node (lf 1384601) (lf 102262634922012) (lf 1384601) (lf 1384601)) (node (lf 96218677297294) (lf 9298185936127558189114) (lf 96218677297294) (lf 96218677297294)) (node (lf 139103053766869) (lf 990882087370522636) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162391) (lf 972885277557686304) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 1035914782559551518) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 1080981566367072342) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 120955808776206) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473755) (lf 972891874627551288) (lf 3473755) (lf 3473755))) (node (node (lf 981886983952621714) (lf 11677581358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 114912724082885) (lf 1130517866014703642) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 747678905762365460) (lf 8523735143) (lf 8523735143)) (lf 1026915281966759980)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (node (lf 119311307530437) (lf 1022435875822960708) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 7969885235038023893014) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 1035945571099918422)))) (node (node (node (node (lf 1204359) (lf 1135039056419192944) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 14228062292) (lf 7046832169) (lf 7046832169)) (node (lf 5973401671) (lf 639588116658765836) (lf 5973401671) (lf 5973401671)) (node (lf 2089211) (lf 990899680496353306) (lf 2089211) (lf 2089211))) (node (node (lf 24740957921293) (lf 1026940568519524380) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 963886874261880910) (lf 1482805) (lf 1482805)) (node (lf 8523538511) (lf 7305793435686459179020) (lf 8523538511) (lf 8523538511)) (node (lf 3260711) (lf 120957285367844) (lf 3260711) (lf 3260711))) (node (node (lf 954862087049461892) (lf 1144001175227400222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 963880284776317062) (lf 1130485979237498892) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110232232) (lf 7674728318260832927758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539307) (lf 990906280519008326) (lf 3539307) (lf 3539307))) (node (node (lf 4228128799) (lf 1144009971320078382) (lf 4228128799) (lf 4228128799)) (node (lf 8707854109071898083468) (lf 15235514400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 7674728321559367811092) (lf 16175177937) (lf 16175177937)) (lf 1144013270325116980))) (node (node (node (lf 1613957) (lf 981879282806915100) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 138553766936676) (lf 12550758563) (lf 12550758563)) (node (lf 9076770979996205891734) (lf 990873291277369356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089213) (lf 91262686642208) (lf 2089213) (lf 2089213))) (node (node (lf 81605370723245044590043142) (lf 9371720695450234617886) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11585104751532957843482) (lf 1144039658134208590) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 666610813934665742) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 1044926379994841126) (lf 3391803) (lf 3391803))) (node (node (lf 1677910037) (lf 131952938975276) (lf 1677910037) (lf 1677910037)) (node (lf 13490512069) (lf 936826794463068174) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 8559964871516177481748) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 87421510402190) (lf 117659824472116) (lf 87421510402190) (lf 87421510402190)) (node (lf 101553901283135817486237712) (lf 936839988602601510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 8559982887014198624278) (lf 2007219) (lf 2007219)) (lf 102262634921991))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 963872580610670650) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311240331416) (lf 76969035431948) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244301) (lf 114354578456608) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 125354929586206) (lf 3288604689) (lf 3288604689)) (node (lf 1432179320012783646) (lf 1026937271326900308) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798886) (lf 693632412101591054) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 936857579513495600) (lf 3490125) (lf 3490125))) (node (node (lf 50029859676187) (lf 1026915281094344748) (lf 50029859676187) (lf 50029859676187)) (node (lf 14698520779) (lf 124804636344342) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 972858889278324756) (lf 16175177933) (lf 16175177933)) (lf 139646903238684)) (node (node (lf 88255274378863047984037892) (lf 963869284357554228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698602707) (lf 138002668585016) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 82467130572822) (lf 8389566565) (lf 8389566565)) (lf 8926462030))) (node (node (node (lf 1138699) (lf 1144026463994478620) (lf 1138699) (lf 1138699)) (node (lf 130853629116558) (lf 963882476215320652) (lf 130853629116558) (lf 130853629116558)) (node (lf 138553297944780) (lf 990883186882166796) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293463) (lf 972886377069330464) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 1144001175227056158) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289283) (lf 1035947769116541018) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243881) (lf 7674584203072756809742) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342687) (lf 891820483057057854) (lf 3342687) (lf 3342687))) (node (node (lf 18143888236557) (lf 126455514972206) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713566560397) (lf 124805575901216) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 8560036929110215540756) (lf 7449731119) (lf 7449731119)) (lf 1135001673023848492)) (node (node (lf 127005338443943) (lf 138552156323916) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007239381) (lf 1022435875957178438) (lf 134705007239381) (lf 134705007239381)) (node (lf 8121147479) (lf 747682203089240090) (lf 8121147479) (lf 8121147479)) (lf 1135024762902249558))))))
set_option maxRecDepth 524288 in
private def p24946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c37846c98d961b6a361c6fd0d911abe37e86ae8d431bf435046978dfa1a5a34dc7410d9d196639f86c28caf1cfc34d45b58e6616d2293c71f0a4d017e32c805e8ca3195c02f464f8ca2017a323c64f00bd004e32380129f3315c425a8f988577186c15d42bd8c360af2160c61b058118b630a862c9e63185479844638c32118a262c4b30989131e25984c685df01441774fe180963f827ebc4bb1fad3ef60268fbc9f9712e47e54fed84661bb27c6c04f1f193dfe1118f7e8e3312dc38c4f7b80a23dea22dc04d08b53cce3108f329eeb18847ba4f6984463da27a8c2251ea13d6601d8f589fd702347a44203809e080a102c04f0409081e02782068417013c105432380a20c8a193c051064d0c860288320863f014418f432580a20c9231ec61f0c790826027820883df00f40f7446f8c4211ba236c62108d911ce310847288d7188423544718c4211c228cc6210a3102ce01c80b2816300e405841d7897a075a178c4bb05e1047e01d811e823b00ec08e411b8076046a064c04b0191033602580cc89e712e42794135809a04d209bc04d026d04ee026813a8273013409c40cb8096032a062c04b0189031e02580c6816b00e405a4133809a04ca090c03b0241134625b84d089ab12dc26a44f1897213c2277c4b909dd07b601e81ec83eb00f40fa41f1807a07c20f9c03d03e50c3601f830c861700fc1854311807e0c42187c03f061d3cee30a8f3a89a712dc26944d7896e135a7f1c04b1fc529c630a8a709f6318847d84fe980be043c33786509fcf310c69981811b693f961f083e3005d3f8e0738fe085df0bbc1904fe1812e031a7efc04b009e09ea538c6190c3629c27eec55503b6092a7edc05108752ac6248848d15613f6664d8d99030639ba7ebc34306920bc27eac17d030631620d0ce0b1ba2068467b4fd3803a007c0ba4fb785b21eda3a2c4b11f6e1d127e8c5df0aa2189a351c72b0d452dbe0c08b6e9f0738046a9818118bd3cde0c18e3e8c5718543154dff84623cda6a8cdff18ba06046a846179f06185a370c72b0dc136566cd8c9d030639c264acd951cce060c64a4b518856174a595cb511656060c5c44fcf8466097a7e2cfc500bd02a602f8fc501513f3629c825e9f971604278470f8e561c3a2bbc57709b9194e39a865300bd1b8e371805e8c53177c2a884b3055e076426286291f931c3439e87489f8f10c40de46778e7e19da337c7410cdd3f1632e86508cd71abc37e866a9f8703bc0934fbf8c3e3efc7e0c483090a121c5594fbf8c42187c555caab15e6122c55d4aab891a12445554fbd82aa04ca7ddc6b70d5527de4fb881390262952398c73d0e6216d2332c73f0cc919763a0865c90270b644c246e38ca61cd43714751808600c404080d10172078433386958e6a1a5238bc811102601f20bcc0e700f905de0bc802302ed1bb62c1827c8833085c0ee4411882216f420c429b85360a647ce46c18e7a1bb22d9c61b02c216ca35ec6cd0d8118e639587168c2f1d4435e86170c7216b415d4fb987961d0a7dbc7470e013ed618a84dc9f670d2c03e4fb186be0f6423a84708d1f1a3c32ac65500bd1ade39a86b69f5f089c28f46bb8dfa1aea7d6c4eb0a391c7638e85269f57160c13c4f9f8c46174414c829b1f3e11ca324c6490e893ea61d785949f4f08ec2a242c78c4608ec2c4863d0b8e0b1a381c30907291bce3a986f28c97192c381445b81fe04ea22cc5ed08250f7622c807908b50f6e1ed83dd005d3e9631182c69f17188c0b68f2c8883188c7c5443b8882171421d4719844a088c268464d8c9a1c64293462f8c5e3e8e29387430ea61c627d0c3651f3f0d8c0174f9d86c20d740174f9b805605d27ccc4f709bd3e5e25d84bd005d1b7639586dc9f2b164c7c9c7450e8e1c927c8c6170c713e3e25b85eb0ac613427c6c1d504153e2e0b68f328e2b1cf438a471b8e36149a7c4c54b0c4f18543134f878a6614a47c3451987b214627c3c5eb09a13e163798f838ea61d0a7c0c0cd0196008c03881349eff013c10185871e8d3df615a805f0d72195639086549ef70bac1904f79807a088c0e681f09eef19bc3a0868a9eeb0f7c2364f7381b2071a07ec0fd01f6174a7b8c34107913dae2e385d1087139fe7b58e7f065a3a127b7cf6f1c96088472b4f6f843a087c7324f6d9eda3a3419d8e849edb0cf419c8e889ed70cbc19c8e7c9ea313ac1a28f5089db12e427685449ed307340f74f6380a23d8a7b3ce69066239c27afcf5f1cf60ccc7444e739ce60cb41958e749ce739f41998e729ecb3d94741832b1cf53d9619883371ce53d8e177831e9ec3074c1214f5f86760cdc73a4f5d867e0d041ca4f5b8422087c7244f51809e3d427acc0f902353d5e10e82b29eab08cc2b58f5386be15127a8c207005a0c8a7a7c34107993d36028834500f93d2e25c861f0c0a174a7a4c257015f00e405746938e821a4a7a3c223009e073410346d58e7e1b522d9c2c10b66118a7a2c16702d600ba1e5c7530d790f161e2807507953d0e1d6835506e13cb679684729e73156c79c44cf896e133a7a0c62106be11c279fc301005d3cf625b830909ad3cee2f185590c511afe3a386be9e7302841274f3785220aea79ac34b0a3d3cce1ef84728e371d1c38d4f318bae155c3144f2f8142061a796c3e507ce00ba28cc47708d5145e28b807b0a31) (q (ReplayFast.packedGroup 6 0xf3a84cc0e90799425e092800d03f13e061af8f80a12b16dc2e28412a12714a429b839aa0ab15ac82a46758da619d2848c07b00e60f32847c0ff1f793e562a58f94a11b0cc4329438d86f60e342a25085843200d402281430ca93d9e1fb84030ba539a6082808d058605ea5c5c1ad1b8d1a46265830e8cc704142e944e381de04421c2c1d103e10aae155811a86ef13240f841e18446080a02dce6f00b6399c1bb8e6d07fa078202dc38506ee39b4194832b066639a473585a109c5016602d805900ba077434b86730cc6043c00380a2899b016c02c8009001a13321c2ce7103c20ddc1c28e6c89d710c409b44d981f204720f0c3771cda0784194845e899b028c833811086ef0cd4733832f1cd20bac19c8e6b067a39c41948e6f07060c341bb8ced01ce1a421bbc3351cce0ce47358e6f07060cf473883351cce0cbc73482eb06520c342658e33097e0ce4735805d06421a4426c84eb01d2390c6318e4d039609a412481fb099a077a0f0c1e11cda0cd473383391cd60ca4038833d1ce20cbc73482eb06ee078473683351cce0ca41978f7b1cd10dde1bb83cf0a1e0c3245dc08d01611a46190850f0791133632b8690870b0cdc8428e6683c307840388329099a39ac1c28e67066e422c738459980e20f1a1c2c1e1099a39ac0388329078e07841c284cd86520cb41998e692032399a0f0c0710652115c0f083c71cd60cb41998e691cce0bac18543859cd60dde1c18e6e83c342347338457083605546e381571aae03bc72c805b00ba0ca41bb8e6b065a0cec7348e7105d63dec18784eb097e132c7218e3303960a8409481e10d2e19fa1bbd08d1cce115c0ab8d5702aa01c403b832906ee0e141c383cd18c616847b3842b085e0bac7bd830f0b32160427888bb099a393245dc1d300ee16fc268820300c601ac03b8233047a07b414b802e899b074c72c8dc717122e2c2e98203099a17cc11982731c6633b40de82a1049206b445d508d80e20ca419b83331ce239ac845c5a10799231e04080bc9187100408e44e3879a01cc03880e70a3e393467684e709d6138c721827f0c7a09a422e84311b8e06f40d688c30922231a844c3cd210f01c422e459986522e245c583cd078e157c2a285990b020c847b3508587fa39ba841c08b01ca031a7cacf950c4d3ece01f8fb2a1030f7c21e507f9f92130a83ec0d501a6394283dc0e101ae33a283cc033006e00d46b650779caa3ba42578ee4a0eb3f9421e4729867e1ca2839c1cb03b941c62ac862ca0df055c090506d888e04341e983eea0d7043c834c66f0cf12a361d68a8c8c57175c31544c78aa6131a833c6610ce1419611d8fa495ef0d5c1b946ef8caa1bbc2294ae995d22b4c2268af695d3112c2238ae8a0c7155c3164a6181fe04d252cca61075a2962830c5f50ba5417e1a88520a0bb076c2f3c5e70989416e2f0862aa0b317f43985057846609f282ac2330a89414e2a8855912b9131e17b84c6939b27341d689d2a0a30b0c2e9504f8bc63cb2373c6af0dcd413630485d2a09717cc2675049811600ba823c5890c7941162eb8626a087178c313504182a604ca81fc33b0dc540f62f1862a8d1f1a3c0e3503b80f601dc22f503982aa04e281bc075061940d61eb8412a06701c41e750318c0e18f2817c2590a8940b6337864ea057159c26b48e391c6124c506502980e2117a813c22f057d409614985d28dc71b8c1df40cd812a0332811c74d0d0a061a810c0250539407e1ec840ea03b161c277501b83a207b280cc2eb063d405e3138fb9057940562c2860506860d44277501387ae103a808c13300460332807c225040540362f08f2ca0170be4369805ea0131c74803c60f0e6f1b9439b43078aca0c1c267500581260312801c6490e711d1e1aa8746a00309f413f8239040d3ffe35786509ffb0a7401281729ff7024c0664ff981fa046a7fbc6510d5e0a2a399c5530e653fd62ac86269fe704a47f8c6770c8d3fbe2f884ce8e0715943814fc38126031a7dac0ff02e53e0623a8f7d87b211aa797c1c11e5d3cb62ab86269bff15942f88309099d1d4e11886271f720afa3a3c615046218ba3a0c21d1ef91cfe07f81328e7b176c226860e8e771944357828c8e6b0f7c235473385ee130a395c44b0c1d1ca617583228e4313e430740a9806202a2314c6150c5116ce1ab85b28e3f1884796471d8c063ed2388c61b1bfd1c360228fc28aef12d42bb4419806a1062385c04d1f01138625a84e0857f186c15f44c38966130a087c033021d137625a84dc83bf00d40ef41e1806a07820eec03503b90bee01b82fa85f300dc17c40a78062029a051c0310145029601880a4825301140944127808a049a095c045025504960228124822700cc08940b9808602e205ec043017902ee02180ba817f010c05f41fb808e07ea0fcc04703f10456019811485fb00dc17e41e3806a078a088c03302210c6602483188637012418d431780920c5a26fc4b509bd1a0e3a386828e0b1d1c38546e58ea61c4234fc7210d3d198639086608d5b1c8435646698e4219a236cc7210dc91b4639086d88d9b1cd4368469d8e6a1a7233dc7350cf51ac636686b08d4b1b3435246878d9a1a1a375c7050dd51b7e38286de8d0b1c1434246ff8e561c7237ec72b0e511bc639e873a8dd31cf437446db8e7a1c32365c6cb0dfd1b4e36586d28d9f) (ReplayFast.packedGroup 6 0x10da895c0e52255443e1a4910e9eff07347bf4f7b867e3dea7b4c03d1ed146c614b91b0a39710cc09b51c98672038c32351c781d202d28e2c5f109a904a621180f30251470e0d98fc2a38300a409b504b83da412c0f741df842a13040e581de817b002c05e51bf899607c28dec22102a2194a266c5610b45001601b86cd0ca6001417c4059899a01628ddc0e9071622ea8dcc0e7019146de04d80990a8946d62f89198a3671c6410351b1852a00ba0f0c1cd03c146be07383c6a35b157c2a2416f8e3e05bc01751ab8aae0d5c1b650258c4640928d4c35506d93e4e7c98594a34f12ec25c85cd0b8610e4843c3410641127648588ff092e243a24cc4991566127457944998942126455d427f80ea421a13bc27f0a7209da8d2c5890b0a265a8d1c4bb096e0c3a8d0c02700560f940b98470a33f0234057519d8b0213ba8cdc5810b4504460778110a01317fc22585d72011138e09f84e2a3331574268518580564612331c1070cc546560409194a32f145c79ec5651e79465606880a484a7094c2a251938022077a8c8c1cb03f1463e01b83330ca946361a1807ca31716341e2512f81d244ba8c4c0e7018d461e15082b689cf139c190518588620c7a272c4e5040a160c28f518386a2117a8c0c023015d45fe1a8845ca2fb07b486981f0a2f70e3c05851798106029289ec6bb0cfd044609f8111227945de1a1831ea2eb03fc09b5173811603940584f4d844e3d328b8c0f7026d45be1ec846ca2db0d3422e48c381f2230a846c0492119005e00b801f00f945ae0e8829ca2d3005400e807ca2cf03f408e46738ce604528b2c04905d2402a8b1c199223942960a390a4a2c3041c1ec817a811f023c04885448d230d2c34850a18446428289dc033227529860aa8a60a2bf20b4418849b1075457607280aea2b70f5c2215159869a0f3a36bc32b05d20c5c17c869b0dad455e12480a6a2ab084c15944c989923de28a9c04722a319448a7c6bb0565453610c82b2a297009c06448c382ae230a088d069022145262af839ca0330cfc80c5147806e0cd432a51458956304a8a1c0931f2d43de89690f697db12ac5f65141880244d256ec4fb15b944fe09f913d81de049254bc4f7152d003600681dca27719543388110a273195430686b9056d44de0ab840108bd44d60a980f7023944ce024873aa263190c28b512f871602c2896c01d00c202c2895c08b01912eee5dd8bd904222f125ddc21f042a2eea894cc07173612a45cb4c07895a12ac6034b75971a05f45ba51279816163c5ea48ad896e12e44564ae395be13dc57148b381f2047a456c8b3115a449627d85011155432e0a990caa247199405c5121872a008c058511f89822e3288ec141024d446e024804516c9446606f873aa22f170c2e684b909760c8421f48b186a21472456c4b7097222c427c88aca22b12e425e8206a227302c2578c10a22312dc25e822703e1443e25b84bb07fa0c3a144c269051144361c190f9868e0c3245bc03b21f122ce25b84b9115f22bc45b84f7116542261a69088a217017c36982fca2130d1c0748387079d441e599818316b544161038278a13703a484d51039ffe0a1a880c0e9078d43fe32b8646a1fb05ac0b38f96a1f72e1c5bf82a1168d43e607c90f7811a3e5a28dc4b7097201e403b851aa1eb10048374fad868a3eb2879c6510d763d5a874cf792142434e2b384ce89d7055427550cb81ee046a7d6c2251f59203630684c1101910de175830e886b10d421b85d2a19303dc0a98136a14307340f6506189e6403c2774f9f89ae089c267498b87720ecc4c5485382ae3d62427c5d9219506fe026804b037d21360b6884b02da21247d2484b8ba23e7a424c543047e090438f46038c06434c4294847805207c2422c4b90c121d5a3acc415071e104a3abc3d720c11c7625a871c8c07180c320884c8c071d5c3ac884907be211c2e290d310a64324850884b109e211430190e88eaf1d5c42487598eb2120c42350f18c4e43be801860ea1db1bc4428c4dd0c1e0c4c22284388eb3213c876884b09f615c442290d310a6432431f88510a960ecc3ac50eda1a6214c30390a0a1d700a410150e988964022871c605214140262b984b509f64022414c6e50e851d5e3ab882921c611ca873c74b0dfa1642414c82910891d662c88f930c4d1d5e3ab8759108a3e7c414c16d092620a27cfc47306ca3e7a872c3df08711106220816d21c7150c7d250e18a02183a86fc6f10c1d43761af8f329e7b17c479e50c7a18e131286dc65d0d514366863860e8e6f183c39b84dca1af1bc439350d58c1213ba864d0c921a618fc42950c9a1922142869c491108943461af83630619433e2a5862c8e0b1c1439250cd87ae1172865c501098543262eb884ea18f1c1439c472f8d4a1cba862c54b2085430e1848416a183178431350bf8052008c0969074a17b0a840ee50bb826e040e08181010ba542e611c82010b0e09e285bc0ef02250e7e294853707310e5e1cf852f072d42d61c983810a8942ce15986738d7619ca33ac32b05d2044433a82f8a16309d482a41fb89b607ea857c56709a142b601880dd0c8d42ae06c8031008a03bc327866f214d42a629885430735429e0c18110a14b03c40be8110a14717cc26b43eb87d60ba417c50a18b0a18f2144c6510d5e0a2284fc51f213b01dc22e509b8716))) (q (q (ReplayFast.packedGroup 6 0x4b228f1d1d91f923f428e7c0ef22750d6630c83589f4f188c7d342fb866e0bea8a9c23f23c53d4e3108f52a17f018c85f504d8aba49822f2c6212099131e2f284c68e6717943994a958a962a5282ec5e5239d15562aa905c961b00d48a94731828e44ea37cc4f916191bd630292568a4b1bd437c87310d7a149416052dd83a6082a4f4c4fb09f227a2962d2c51fa14b6e0508950a5b30bdc96852d78926222a96ac2f70e961b7496852c589f24b12814c07520514b4e8ee80b306ca3cca968c3ad23514b3e37e92c8a59b1524965c50121c2435c964c57307661642963c5710b214b16801873ca587187c30385d308863dac0aa92c1820604ca589c54d1625487e2b983b3243d4afe11a8202a57b0bac18650d38be2434a95dc3ab0b454ae61d98594a1b7436c1434a9b87662a6a930c58124c14ade24392aea563163432252ab8bea103c2098305255548fe2ab923e8aa712cc2a992b0a56b0c3420b52b38a6e0e72958c61b0afa08c437f52af89222202870c5d921c10f461e8847295070ecc1dc8a8293970ee44e552ad8692105a955c11900f94aa61798416a54f08cc7d552a58c123dea951c43b087a16dc30492439ef61052816d02d022545be23b916e89e318242c384f08043006c010920b24854a5e1ef86210c12413494b8438a52b01c494a504d8972413286ac58721a94a862c086090a1e13ba94fc6491fa109ee29b827aa433140490c529da3de13ca94cc52925314a6e2c4827ca533424c1ce834707994a5e14a8fa1063a3d12826c3df20994a560979268a52700a40b9529180e60304800528f8c120f7c221843909de04bc8c1528d9e663dd41af8480a51709dc1129000a51308c493d52879e8e09e286cc50121b2213a900c35524014a161128208888305b44258440a50713ec26e5281a36e05ea93fd1b702e549f681885370e6949ee2bf83550c99133e2ae84cea4f30c0417851d3a3a2474c2355227896a489a93bc29124eb08c416050f3843a43ca8f0c35f0e693e7e0f691e11f3d49ce16b8710a4e31c343134471816647740488470a4df05b47ba526d8c0e174a935c2a70ba549269248f32a42b0bdc90a4f558c42160c7aa5269837a06e404980c89f4f160c7d352678102034405351cd8b064732932c34908bd0f8621e843b07c20c821acc4b506b2489a1c8c16d0721498e1628544a4c3143c2d151ff876615cc8ff506b81de04fc8355259a4b224e292fcff1024d49768db9220a4b747bc8305259a46a2482290d18306a2148292bc58509dd495631a8f268bd717ac2b184d6a4a700fc01e84d6a4a3181c21c524f86be0e6a926c6dd06d9416625a90588c171ba42f0861509661ccc17b87310c160fb2358c6b10e9d492e04780b2a42b1d0c37991fb07aa1d24374874b0dba485457b52499f42491e29d85d29f430a547d05245a362174a921c027005a0d8c38f416382c6057445442fb89820bea920c18118d91e7e086879ea47f0d5437f47478aae15fc3a3520f82c2483a91ed0e3127948ee027805109e548e62a1825ea46f07e434f867ca46b181c82352338ae213ec2fe84dea463181c872522f8ace134a835d06b024948b6019803707e11a862b284d280271a8400946eb818203aa2dac6eb0b6948ae25a85790dfd48a61ef85d2a44f15e43264abf8ae62afa912c5732435488e046817a8e5f1cbc2ca52218cc605ea290c0770a41487e2a485010b214876361867ea4370ebc2c85219909e1c163828590a42f0584487521583020fc2909c5850c0a13c2908c3490615483e1ea835908c548368718516a417009c01581729a1306746844a958a9a152454a5209840248227a9c55f1ea548263048fcaa40f45740dd52058142156c126437386aa0dca901ce01034a370a900c55b0dfd3ea66e781ad19e92c6e67b81ad1ba12c4e2b98fa88def17cc37b4b0b96362c2c27c8b12962f140458b43919f4a14e42a1863d0b8a11ca1bfc37f072215128ffc6fd0b2947ee1ea91faa3fb3864731817f192547ee1ab8462a3f3023c05851f78a5214dc1ca51f58aea164a37bc565099e1bdc26851f38b6647841854f9b804e3e6a176c2ed061547c672a8d8902fa385a8f7c051063a00ba8f6c53708e547ae074919ea3d31b943914b0989f62c228f3c09b011a0e6a8f2c04d009606f28f1c29923963e927cfc51f09a13e1e7cf851f099d139685084e51f0d47862d9807b069607b426851df8e323cd62688f3509ad3cfe03b811d055d2126424884b1f491bde0f58f3e8b67135c7cf81ec8a4f0d5c29386ff0d7a1bdc2d951dd811a02ca8edc4f50b2547662a885df0989475e1af846e9f43174414b8fa108e54756236846f07ce474e1b2802ea3a30f941b1846aa39f17642ef8aeea39b08cc2b08544a397009401481749fbb08b41408f3b1fba1a96352874e8e23410c7dc871095bb140456e5165865645928dec33d237945360a0914ca17f01ac85f50ab828242aa820c0f72081427e1a8909e82530514094515781b6455a272c22509c946861b191a0a1ef00e487b50a7828e429a1f5c32f07d507ee10a81faa17b086485e51bf82aa472a83ec227237d0dde1138376a0e7083c839484f8a92213a38ec5790e39231e06888c6a0f7035c83e505381c641ea386c54b20a5180609f870c8aef18042bb512381aa0a2c89186a6a2bb022c8ae4437867e) (ReplayFast.packedGroup 6 0xd643798a190a0215442fa83a306ce264453e83b90aea439a1d1c3590de6286428080f50bea17547e8874b0e921c3c31c86f1109e0fb436b90e313220e8c55143ef9f723f421acc5f50bde2a9c2f785f5059229ac07a86f3143217cc2db9047134208c42bf864121c62bac5708ae50a924b242fe83ef0e464b3438e84dd06b2111456a831324622b6a1f7c7150e4e4b2455343158bfe0c542bc873681eb03d42fa857714450fb62ff872a87ab15cc7e443b58b0241821d1c5fd0af6137217bc61b25110bd62fe92c4848f01cc06241d3839e090a087c5fd10a103d650c80f525f6154437990c10e961c3c8ec85d5089a1d2437886130dd2183c2d583ef0292130c17a821907e61d343258577053e0acc35c8a130f7221c432a83b5038a12c207ac6f3143214042bb80f525f6074c54e85f515da1544806874b0dba4b6456540f58852121450c81d30baa17d4379857725f610a42769209053e2aa42a886150a12141c25983d505ee40347c2874b0e92485438786dd0dd2131c30591ab15ee0fc41f6922d01ea0374041814b086e043c33886610fd2028c1d18247240113b628484f90a0e0a7c54c881d10362b9c21bc2f707aa15448068f850e961d2490a870f0dba1ba430591ab15ee0fc41f680f501ba052c7f4442983a6286497d85510de613e42bb85f508522a6457390c10e961b7496c8ac4885316dc27a81d324123f2c50c92fb0aa215dc37985f30bde17d42148f310e961b7455483ad25a2130421b85610b3e3da42408eaa886f17bc0e992090bea15dc2f985b70b0213d427784371f9628642408891059e254c7b480a109da328c2608c7689db16ec2dc924a88534bec0e992091432154486085d50e961b7496c85f50b0215dc2f785bd0e6612042358aba83a7074c2bb8a370aee0c7e2428a1283a71bcc50c857709f2292427a85ef0b6e074c27785810c890c760e0891a83a71bcc50c85010aee293c27a8b010b6e13d47e5835f0b72157c27681d300a24bec2bb85f507560c7c18e84290fe22aa45818493120110a650c85510aee1bcc22690c10e9a192c25884290f6e0c740288577160623a2214c1c125ad0c7e2fa83ab25f615dc18f842912021b0655484a115ad10a650c85510aee1bcc22690c10e9a192c25892fd03824aec485431f89ea17d42db8fcb06be16e42af84ed14324bec2bb86f307820c7c013835f00a2006c0e98f8b06260b3c12182731fa206f43a481230d82288c2268a2d0bfe0f4c21452fd913a122c44552fb8aee17bc52a52f589262aea95dc577251f122c50952098aee438c50050078c82238a52fc5010aea0a047ca4577892a486c248848d0aee281230bc491091a297a2bbd2f50aee013490790070de617ec50c85ef0bea124450887a30aa2430495d92c50e92283450586f10b024a3c39e831d0c2d15de3798a190baa16f42db843d0886111418985772412124450552d5a1c2290a904ca190b6e16f421e8445088601442ea86f325aa15441a1920f200e17ec2f785f5063a4bd422f8491218201ac95d8749141a1bc4307861789ea4a347a28617241225da97ac2c925cf12444f752d58bde124450852bb9fa21d2437885fb0a021cf290dc49111b1231616c88c4a41f121c2488a068aef17ec2bb473789f21cda803c4910bea280a2bbc4f9200e15da7e4c50124353e660e2818496070d7c7a28f329603157c8cd4a7d9e6229f22a9c3550aa52b662488aae8de72b643794aff8922125447d4ae38922221a56cc491141d2b3e2a890c08de71bcc52942bf85ae0afa399c3530a5e154417b873306da13d495d46f38c821bca1f8c3d505ee0fc2379c6f30c6e4bd248cc4f712312b1e27b871c951f3f4450c4a7b89262b3a399c7331f92189a3a9c3b3156d1bce2f78a510ea61bcc2fa8a19151e29ec56c8485158d2b6650c85511fa21d2c38786fd090a28642f785f50baa16dc31e90e30a5214dc2b78ac109ee130c2c882f307564b9a547c55115b22c0455b90c1076615cc3a586fd0b2213dc8718afe94f728642a885f514f62b645478ab725aa430253dc5f514f612145524a7b87aa28642ea8a7b05ee3f443a587490dba1ba48d584a907d929ee2428a868de71d4c58185f515e228647e882c914f61d0c3798acf241e22e23a9d2f50b7a16dc87190470c7a14dc2b782c908e6292c50c8fd10e961bf40ad85510baa2b8c97d8fd10e860f2c3a586fd0c7215444cd8ac10ea608c427b82c10b2616b41338f98a5f74b2427b8a4495c727c453184f7259128662f98a3d15c617d42f98a18a5f3160c7a952338b6e411a571d23315c54bde2a590c0a3f70d7c2394ae3a5ee438c5714f85a3f63e1480652f78be629027d6cfad03ad185e2be823105b2185c82d52f58bde19121f9c033006e0fca48bc489122d4bce2af8fa695c72b8c2f9923314814bc62c185a2a46717cc577c49114112b8e2f98a390baa2b8c22690f10be62bba878c5fd0a9613ec8784aef8c8228ea414c54b246620a43134ae38be617bc51f4add95ba2b8a570caeb15de14045704b0f89f613dc58752ef81263ed2976c09302e518467fb821d043e1842975d06709c54ba62f884d0a5cf11f41ca52e587c605ea971c3fd073d4b86012802902f5425e33d869d212d4b7e04080b8a4c3174c331846702f54196011807102350a6e2af90650b9e0a6c7d3525789f6)) (q (ReplayFast.packedGroup 6 0x36458c8bc104d24b7c0c6819516d12de65ec87b5068e17342dd91a3082612dc25d830d06ce2f245988b8d01b22f8432e868b168a2de45e28bb91ee62e325e2c18d031e2da68208b6895ef17342dd87b517b20d1c8d18413096e12ec186836717922cc45c680d917c2197457b803118262f145888bc117721c4a5f0c0a5232a020c5a08b4516f12f165ec8bc916622bdc5888c1317fe01245c680d9006212dc25d87b5068e0c341b385cd0b76468c209803f009e2f9c5a080e7168a2de45e98083043e02945e2865f21962f849554be781b200c425c84bd232a197c1038be1841a2ee48464af795ee1ed25edc0e118152dbe0268b6e97b3444c5c64bc98f6a2e341c39112964f037c06c8b26978b2f14327865d014a2cca588cb1117fe0cf46014bc5829e05045b44bbd8092011c5de4423884630025dcc14f175705345f04b25806a00c45924ba7855a44425d1c54924312d9609f91ce884730442118b6a8623173425b84bb0b760c44186834908250e1e25b84bb068e0e1a20fcba3083e10845b24ba397fe10945b44b8d8f6a2e345cf910f22512e4625b84bb011a0e3c81b917a8a0f013407f8506971b2c245cf4af7867e2bda191c34306452e262e185cd009a014421f4b81809641225bfc63509012dd6135912296e7055c8b64b6f81ee3e5a5a9c40108f91a7e34f86b8965b168428b47b597f22cb43da8b5316762fdc2558b8c968b012c5a24b3b869a44da596cbf3095a2e323dac7b516762cb45c68b7517f246ec2568bf296771ed40c18b8c8a0f12f425d80390a0d1ed65c687b501be2f223dacbdb02921ed40e3819f17d11ed65ed868d16022eac3da829f16751ed65ed8bc9043a052401984b7097212f425d911103e22fec03d908d0f692cee5ed8bc9043a1a3435b814905652c0634686b703f7052410c82a1056500460fd84db00220c6a3dac32117e11c4e02382150c9d1be601891508c23095c8ae457b81a6037c59d44e189f213dc52544df8af612e452487b50f7212dc52084bd0df229542ef84df14a613e42fe8be717b21c4c0fb820b04c23f445d1874b0e92053406f86390de21844270832f0c1d137e37c8a550972292425b8a4109ee1c4c26f85fd14a51c4e2bd8bd9160214cc29e8279178a099c4c344df897229242b884b7148213dc0fb84df253e1c4a37cc57b0a6614f425c82d30c86250c52786f917b20a044c382791e8e2dbc5dc457b896e12e42bd913114a915ee25b8a410bbe14cc580853d163209e44c384b9149215ec27a8fd10e961d2431c86f116e6168452985fd0c1e137c1338bcd095e2e0a5b9c4b9096e145a580c4b714822c0452a85df0972292452984f90bfa2dcc28b85a11fa22e245f58749095e437a5b9c4b9149212dc52084f917dd2dbe25b8a4105a60b444a181db13912d1601d84bd0976024c07c802e82c7058c90b883a963312e425e8b15844a081a580c4b9096e190c37c851717dd291e5808b908df3291c25b84b914961be458a4b1186620cbc6094b09896e12ec8864b019702136c5d14af7897212ec1904a8f951e2e8a0b4c16502d23e5a572cae515db060c0bf8b4495d72c8c5c1824916fd2b9e5b88b7304922c82572cb6f168d2b861a8860a95b701d4039860a95ab2f545da824916652b3e10c821d174d2b161798414870f0e1c1864323897212ec2188322953310145354a8fa23e2dfa53ec2cf03dd291e25c8a4694d70d248d14a47948e140427b8b18948f12dc25c8b091621288e8938c1494332ed42608bf8934b001c85349a181fe450a4c8d0290f3f0d341e6475f8f3e1d7a49ec34d08bd05e61a68178921738ec72a824918d922462ab85d709f6439c796485182ee05cc1ec802523a5213e2eb90f0903b181c1ef872a8fd3019c031845c8e4317f439047378b0a181491d46b1a3a23d148ea42a5a07a1ac41524733807a3d32275c343230a13aa397cc67188613ac635472b809a014422143a3895239aa1c8c16d0722171c2e883a2811f02c405a8561011d1c76028918c8de73ccc29b903086333dec21d40bd80be194c3648667017a0c62330c10d1b6117d62a6857505021cbc90242bf82ba17d415f464b81ea188429d83652489184e310924708e5148e07a862107be181c9244375896615447d18fd0857f08c415f436f86ea148c1b7460b897212dc28e45f58d7a1d3c31645a78c4e169c16045f38d4617be3a5862c8a1308cc28445ab844e07ba11fc299047e3e922bcd0231e7515de1b182f08a13162413c4507811a00ba276c621245110de21b8626898f11342238af8898706e404981bc889303d401e803b055d10de7dc82c08853088c79f435987722a1217ac4ad1e090776241848b140d03d637981dd0bfe0d6422480f5143217bc32090e308522b3c17a87490de24b52214ca4d0a924b2c50841dd94321bcc1ac842903ba03d42ea864105ea438c5218a5f059e24f2214c6f306b2113407a8a190bde284432090e3149a4b342fe8a4683bb077407a85b7208e03d4320898087e32694242899883bb03d42f781dd130a48d451541dd94321bcc1ac85010a9207741f98ace83bb1bcc50c835901ea16dc17a91a50c79000e10b82870d561a54329800303b90d661ac80f50bea190450e43a3a3da18f21acc359246603d21acc3590de62864280855107460fc41f9d2cf0e950fc654783588747) (ReplayFast.packedGroup 6 0x2f2c151871b24021c943a585950c4e207a00ac0150f6e1d7c3bd82630efd006e01d8039007a30ec63982a1191d005613783a500d201bc3db836707921e0400a873d019200e400d803f21c60c8440a836b07423092137c7b707521e6c034806f06ce0f2400a873d019200ec370826f19860a84689426f87521edc3af881f0aae1e6c2f1861500d201bc1b383c90e2209ac1378bcb24f61d0c31347118f6e1d7c40f85570f361c4416587ba8dc31edc3af881f0f36178c30a857f00d201bc1b383c9002a1cf4064803d175a33fc796874b247e09bc75143a980d201bc3db83670792005439e80c9007a0ebc1318265175a2ec467f8ea30a9a09ac1378b1324f61c8a132c01500d21cf4064803b04ca330c6cb826b1b0909963cd82a10072323c3af875d0306397a131c54d0f3618542f18627075e15342bf835500d201bc3db836707921e0400a873d01920064036874b0e861b8437e85950b2213d413283a9167e0c4c93d86f504c608146814265875e153439e801900da0994134927b04062efa3c0c79b0f6e1d7c5b8806900de209c41087e70bc6152c1e683b30f021f3c796874b0dfa204496447818ebe2dc4413854b0e7a1e642ba8039007a00fc7c4874b0dfa16541408781176b15ac5da48258a860e62408c82516e21cf43cc803d007e13d428088110d42134c3e7856716260a043c04bd98a9649ca5e4c19b0356370a5e2c2a11c5d1ede5b886410f6d2f060c1817d18a12da61019212900f1864403475f8c7e1d7a3b6c73d046208bc3b649a1821a11346d8475f96e218d431882d116d21d7a40ac9a11a3e0e8468e46198a0213e440a45278c32149a5decd831906060c7264bbb807a00fc92984d50a8e476a5dcc46902f51a8601e803f0d412ed691c8398974f0f642394771859e0b243b84b97807a00fc2b284d696cb01145b24b8d8aba1eba5c0c41507b211fa5bcc0451fe51cf639e8b7189221e8a59cc2d30c89201e27d88068e7b1cf459c87b696d301ac01d803f00de10448668416967b157426b4b39967217148234b39a46601ac01d803f00de105491a845c966f357c63581811c112cce0d28ccc966316dc2e284168ff7086c19b90aa8fe338dc74484c11ce91eb66b092411c151cf639e87b68f5305346c7475f904a1fc4035806f0c6a117c226875f007636c23bbc60721011cf639e87df246a122c3fd473d8c821ebc3d4873d0e924bdc31f87b28e7b1ea4378873d21c61eb239ec5fd09f61cf234cc5510ab21dda252c3210885128e22690f084f7013c025854304f5127e2518765093e1d8a251c4a3094a1f4a0efc0db0492077c34c86950da6197c17d800b014d2cb6260919305f52c9e0738f70964b0b2c0b94b11867e4af2584c0e70682452c1904ae784d20a1a54cd06f01ea459a535c3f9080e174a4d2c48123f611f24d0c3a7074a3c3a3dac38b2376173c2dd85c30b9a184c23f47298c7a1912389c66f014a1c4c3678b3701aa2e0a389c713014a19bc011912f173d1c4e0528b9701c62e0a367c039097a12ec5c0468b8b861734345843e8cdf19bc06d80a517051a2e1a091168cdf0294591457b897212ec8434311a46e0492052c0df01c215ec5938bcd011644bc5ea40818f6a2e340408729164d02065c68713028e1ed4040910f153202945739107038e1ed4040910f171a29ac1f48a9906220d9c3898ae716661b3c5bd803f0cde2dac02689a1033a2d0a337c19917190e1e10f8221178d02965c687b50102443c54c868b014a441c1c384ad181502963da808114d60fa43898b8d0cde42948878a9906220d9c05284e3134a2c242838b6a96131ed4040910f16f526963da8081221e2cca052c65d0cde269405248ad915a303a367c0d9214a419c3674ae7971a12b45734af7865a1952573c7b501020e1c8878c0a8e530e1c040910f17b62e32389c7b501022a648878b5a8d9f05fc8bc445382fa03c489d40a9881644d2040cb8d0f6a02045848c0681032f24599808101522e340e181c50b9a16ec3da8bd9068e468c20983e9097200c40bf8c11182a2f8c5bd833d0c1a08845a28b430086017c32a86cf0d72114c15b829f1ef6432c2114081971a02a42e685bb0f6a2f641a391a3082605fc5bd8b45168602045f180d9096e12ec186836716322e9c5ea8bc3159e2ed4134824921b6455a054cbd90152196e25b84b9165902a65c6865b029e12dc25d87b517b20d1c18683670b9a16ec8d18413179212e425e8b270152081c1068b3317aa1c4c88b87291622446c59e8b4516611c4e5c68bc917b212dc25d87b5068e0c3432d85bb01522ccc25c8f47164a12f4103820d00ee082c593814f06ce17348d18413007e03dc5b7813300fe030c0528b3915ed02a65e48b3317762e345e48b270cb6053c25b84bb0f6a2f641a3830d06ce17342dd91a3082600fc25c84bd00621c4c88b872916222ef432780a90cba0914052919500fe020c5b48f97022e03e40f98ae696d3012c5a14713971a0364018814f0f6a00fc5b7807f014a197460a8bc3067a1c4a57bcaf71f892cf601884b70152194c12282490cbe3da48bc8b70967312e402480431ef62cf2598c031096e194c054865f048a09248ca8f6916712bde3da84b91ef62c4232dc4b709761ed45ec8347061a0d9c2e685bb2346104c5e48b8d166203645f0865b0cca2bdc5e98b791682)))) (q (q (ReplayFast.packedGroup 6 0xa846ab47df8922121c24a88f48fb70cac2bf4017a2d2005c0bd4527845e156c29347d785b224823eac46902e91c3638689630922252a386c6410c7e25844af85d724e21d2c37e870d12ba438c4a5925712b51f3e1ef876c8f9b0d8c32547cb9ef649423e4c5d3081e13761798080883b17fc38a86f120b2137420e860e8f8f0eb4565471987720ecc54545f5845a17d2101c71904051f1603c90328a1f3da42878f468f87089c15747c183b20aba3dec54d07724b1a287c50f099d1e7695684128833035435586a70d2a199420c800901711e3e11992be8ef300c406d865482530114094832f1fe1199e019814701be191a188c211212e199c05c800700120c423adc197025517ce1a091ae8027011c009820e8aaf155c2f98f388bd30a048fa45b5823600a40f6449b806200d401b80331ae230b41c78d6c87a318642f483d087a732ac63f84db196d0f461e985b4879307ac8684373811a05ca152c3470791093e3de824f0c7e2062127c031006a1f5c15287790ab21e74313874b0d46093c116878f06e6200c24b849b0fea48d440d4373854a1de42ac875b00621e74313874b0e9a1a143a486e90dba1f5c019837303121f1c0ad835f1f621fb41e8922c8f3b175c40b42a5859627c401a8033059e1e742f1829105491ef640d84910fad0dce018803706e517be36e85ee86d300d402390ff06d11eee0d181430ebe44f47ab47b78412082c03d802d0641005600a8b6e82f300540bc4169802a05a2291c0150a45192e00a864a8e3b005438e47b3802a21223d8c01510a11ac600a86b08f5f0054581429b802a0a6a3d5c01524b51e8e00a929c8f37005494b4799802a3d123cbc01523a5110600a84408f2b00548f746f7802a1bda3c9c01510991e4600a8fa08f1b00548d8416f802a05ba3c5c01521f91e2600a884a8f0f005483a4783802a3f923c0c0151f390f6e00a83da8eff00547cb471f802a1c7a017c015005d01f600a807c8efb188c31081768ef7084410e8eba8eeb0924001477382861a623b8c98305b227d23b7c5cd255202023b6c61f24d91dae09781bc8ec709fc8ac475f82860492317c0490c5d11262ac84488ebb086c596473d82ae2a621eac54907a90c562ec8314885303d4214471b8bae20a2107c20f23211c5e06892de8e2303d481245f781ea17da1bbc0f506ed1b8610b8b0c8da314dc94c462981ea18a2350c5d921b11a6601b91648cd308cc94d44c981ea1322317c0e115ed18662f4906c8323064466c45478a8e169e3b584930fd5164e0cd81ab1b9915fe1088fff15cd151e24884950ec5112611785a687e7099c1089096855f03d415743ef87de32bc1978ca687df0cb419c8ca8875f3f8c06580c7079a0f1c04a858323590ea62488485121d0dd60ab8a6b1531049e0c78126817705240c18b011ee5002e33486d10176002c18b4369842e099c8c842bb8062034432342a380ea01cc28f40b786660cec789406f806600c4615406d8bfe112c870406ba27a04aa034c26b04d23b0a01fcd0d1a0e099c68c402b804e00ac0bd403d8ad608dc055825e8033024c7c0817a802b005400c828f0891006600a80b70032177c1518b710e7a00f43e087870f7a1dc452f86410f7500f600a82cf016e00643b6803d0e7a1e0c00a82cf0ede02dc00c85df1f6e19043d88a5f0f5d00f61f782ba803300541678015007a00fc00c90a30f5500663b7836906ea1cf400c806d04060ea43928069171a1eaa034c01501ea2dc4035806900da01bc2c685750502164c5dd84f50e2e202c9098806875302dc32486270bae1ec21bac01501ea1cf401e803f0f1a428c5cb84d50a8e15743c4873d0f2613d41ba874b0dfa4b243c54375816e1cf4798879486d302dc00a803d007e151c851869885470b2400a426f983a060c65e426599d209c471f426399f209a472440b78ebe1eca01dcd0f1daa09c475c4039816e0b5c68d4015802a1edc39e8069007200fc03783cd0f4600ec3c987c90afe098c13288090aca0e641af84851009099601f8039002a1edc3e4875f103e185439e87930f36478c0ed877b059615ac3dd839904620d4c1ba42638f6e1e0400a803b0f92292c39e801900da13d4350880916d2186201dc7a300d201bc3db83cd002a1e6c3af873d007200f401f803b10461e543e585e30a96006c27a86a110163f745da877c80771e8c034806f0f6e0f3400a873d00d600f401f8263007613d428082650f121f141d991c509a6117c3e18567089a1dcc1408ee284cb1e043d18263007613d43db873d003201b43508b69100d098e034806f0f6e0f3400a875f0e7a01ac01e85490a96203c3cb87cd1e7a0ecc13287ef08be1134754403b8f3617743d1875f0f66006e1f98626802b1e6c3db875f0e7a00f401f80150fc61e2c3ed85e30aae15d43ef83b91e5a006c3a587750dfa164427a8501245e1f5200dc73d002a1e2c3db87db0aea1d7c3f185570f36178c30a806900de0d9c1e48039007e08b41408c871dae2f2c1b4862e802b1e0400d873d0f6e00543c983af0ae61d7c3cb85570f360064036904f0e961bf42c884f516d1006e39e87b7002a1e4c1d785730f221d7c39e879711221e5200ac015075a01a43db806f06ce0f243cd803b05021b84124801a8077156c11680690f6e15fc1aa806f06ce0f243cd875f007600f45e78d851d2a) (q (ReplayFast.packedGroup 6 0x233e5e88be0919b233c46892cd1199332e0c98db69733181c8718b9897d7051c5f54b999ef6110a336c66d1cfa37346ae8b991d1132f610b821d1c6119b62c7866c97a3038c5e84cbb81264622653c21f042e08746158ea0994332942c78ca098e3367c2c78da0984b35742008e8696b330945ac4c659856304a336c66d17e70cb474140dd875603745f94c55903207cc628c4bd0ba530ae10690e916d13096199833b1db9304e10c82211d35303e10b8ea09813354c2c78d62980f0eac336858f17e52ffe6c0858f1b252ff6725858f1cc919ce7b78d5d1c6e0a8433947fb9bd2363477d8ef31d3a1fec64748c78d6e1b12260c03509820cdc88542bb857619944634bfb9ebe2d946e64bf98092011c6ed4bf79d3e086c77e4bf18432088475747e78432088471e40d18fce38ca02bc05701a22fc253aca750332333a5fac531047208cc8254bdf967e262c6cd8cc904e235fa5a4c22116911ea64a587a8967f16345ef4b338292051c09f8dc495672cfc599450d9b0a3b9c76b8ec71566378a282cbf51b0913fe286850509fe2c125accee7066e3b5a559c22116b1066e5558ab30336065c6654bf5a0d6378a068c0d101ba342a5f8cc31183a32346438c4501ae2fc2070cbf501b203846434bf598be037472840d381a633a40688c5e91df0ee41d988ee97df2fbc67941e583ca0aba008c33100212fce7288e571b862fc619d8b6497df164c7354beb829a050469a4be9895a3b925f3c04b01ca01f247acaab11e92f8683d90531a152f7e57b850115052f6e3b6861d0c892f2667481ad1b8529d65e481951bc111262a585950e4a1afc3248fd11f121c342eb844914e9034e06c80d318390a5e14a82970f1a1e5417849299fa2177c83f492581ea1f0c7a5851e924724a4493892513162244491414b828e052a339c1490ce60ada5e8c0d519e52f3e1968f22867f014419f807c9797008c09b4bbf8eda14cc31e4bbb828e071a5d9c0df1a7e35cc6d08da90282085c34c4bb18086334a02ccc6f01b601625d6c0d501b6306202cce3d1ba631bc10b824900b22d925ccc33116c92e4e82380c88297052c09f8dce971f05040a78d3a971b0cf41988da496ef06540cd8df096cf12f429585cf20960aba5b0c0df01b631825acc33716c92d2619e913895e7099c1358cba9207055409b489d8e2e33e23ddd09b22120d3420a46d981e61eea33ac2eb005d04560a490b3022919b66b18b651ba503c630e862101e22e645c68ba108fa11fc20083fd06ce2d245c783330cda2d8433a889d0912121436c489d8cea03c45cc8ba1171a188430e847d08022d243368b6107fa2e3c199847f06ce227424a84910db3180433e86d90c3e1874322858d077e038c5c2489d8c42187c51b466d8cda19d620d8fbe8cdb03c45cc8ba1171a188430e847d07fa2e3c23f836707d219d4242866c8ceb03c45cc8b8d0c42187c33a8af308622e4c1d08aba8ceb03c45cc8ba1171a188430e847d07fa2e3c23f836707d21244336c6d7172610c47df40f18c42187c30e8b59028e12ac2568bb1181211f423f83e907fa0d9c5fa8bad16ee05f407890a50cea19b45fe86771766240c5b384311126121c44e4bb3891a120c4544bad895a2ec42558c090c42187423e83fd08fe14fc296839916b2188c0bb808d031a05ec07f8b6717be2eb40de8b0d01ca0a847a48bb296b3188430e84ab095a2ec46048b5316b1138e300906909c52ed60aa845c976312b46064bad843a2f425cec48925e92e5e295853b07312e362548b9c96e3011c0218ce696df2dbc76582171d3d2dbe10c821d1d312da65b48b6f043e084475f4b6f96d23ac410a8ecc96d3084c110821d1d712cfe10a82211c812cce72482131cc92cb638e835120392c4e10c9186801b08648a686b30d6a19dc349800d02492c3609f913f160744f41594b0185ba25d257bca4b07720ecc5434ae78c7e4abc4544ab39b7238140ca8cde862309a41884aab83262a6654c81a716652a6666d81ad1b69077e6748ce519f2339c0ef8cee94d7084410e8dd881474bac05147db9b46367c3ed8d7a94bf1214443408f81d2023a52cc12f02b121a624888728e2b258c2e386410ba218fc437886521c618f42b7886310da21ac43485d70a9613ec2fe92c90e4e1c54876486590c6122c4324a578a2e0d147bd8f8693eb438c28f401b8a96006a4cbc86310ca125c4334969860613524b1c87112c312444314293852621822bbc17b0aee00ba087c4fb021d257e119895d896e159c2a2495b81ea49aa0bcc04b02f1252e0a5814f02a23552490cc65049238d2008c6570daa0042487c38f11750d3e1a7908a920703bc8b148f599ba38040ca8db6910b08940eb48519d4e3bc41508d98909b351c702818318a91f5e3eb893090970754103418f824606840c7819519c121266798e4504d23942414c16311d9209e03c811b0f39208e16c8a00904306040bf8d56902b198c40a481f898605ea40dc04f044a01f240cc1d103e5205e33185d3102b40840bd48118aea15cc2b88996901f0ee41d6888490171304386480994b212761dc83b314ad126624e84950931127624e848d090e240a403c96905ba23223ebc7d71285201601b8035006231c2401c7f513f20b7446a47f585b20b5c47447ef8926123c55947ed9f822aaa3f3ce710982399a3f1ce591c66) (ReplayFast.packedGroup 6 0xecc43e491d9ac631bc0c08e0c915f44944574135826a2392192c34306492326128902e908f03445fb4427830231a2009c2d300250fde0ab8ff8870b2a640688e8e826b13ec4704089a1c6162494340138b1a111413f82cf0596438c84f808904ba095412b83850f3e04d4203840502ae046c86584d108ba00a40dc807b0686420c334819b19a6081448a8b77002504d62c6827f0f3e04d40dc908321c616343348811033606e484f844507ee0bcc20184d119a6245448e86a10a9224a45bb8cdd084e24221fbc6690372438c59890d30c7a334c29b8395150904d613f815508ba340c1a48b31172618f40dd8537224204d21c2c61f011a22ec7c0817702f603e407f876f24d21624823837f166102262c690e3213e0b3c13f8089080a055c5b9811b1eb2432c86980230372031c12cccd304072ddc74740898b1a438c84f82cb059e09fc2228847011217141fb90470c7a434c29485390da21e7c12f89b7176606e469a40898b1a0b3c16588471b6e1dbc871909f04fe0fa4122861f088a1e7420b845d079a0c94179807702aa06e46d1825104b20e146ff81e9011218ec2a283531fc223240cd88ee811306e482382030196066c66a88ef01ba38940448dbb82fa36b21c2c1b905e616341e690e30c3e0e146dd85d3073617e47f08cd303361a826d1c58d079a438c2868da31b76159c79a4dbb837216341e690e3061a009c063866919a62a126dbc58d21c6427c13f84450b6e17c4823863d0a5214e4368879f04be26dc9348bb31a6b032c542c0391e55211e16582cf04fe36dc542879d108e11742e3810500c6055482392690f612a1613f85c507b24584823863d02ee02642949269136e097a423c58d059e0b2c6db876f21c6427c13f861f0f3a105c2e9845d079a0c94179863b00ee05544238dff0ace3cd48db82511e8e1514284835324d2032466a8a851193343446488e71a6a235a66acb6919aa02f2423cdbb0a5e14348688847250136ee2358da300560c326dbc27f0b6e16f4823863d0a5214e429b825f08d626dc93481769b4b3d9c1ca4da38ad60e6a614c183185136662948fcc9b2745d40de4d838a92176486390e089d3477c27481d50ba535fe13b827d009e150c11c823d07b535ce2f890ae86b3009404a910481470ecc1ac40899a5a36b46588e251bf602240514d358a9a4314926874a93d30ecc4dd49e78766283a12dcbff1a69094e12d82528a1b14bc91c405780ae14323edc7db198520262c689e90a02279a01cca950b1a23bc59f89cb1012262c01c92731a170ee454449239022248a3a8ceb3162e3b3c6858c871d2a09c43a84cc9874a33221edc02f07b60bc25ffc33706623c3a57dc14717fd2bd628084fb15ea120c57d4bff829a2ffa6b8c147029a36324dbc15522fe117403d83492382268e8be85f103e102f66808bd11d12212472f8e7d19e629dc4678e450066052419884db017926764dc899d1362268c18a89b69adb2eec7bb90a49a8f05548ba4d3f9df63ab41508dae9a770a8477c41159aba045472f4bc59a763572563cd53178a392a53bccf3074e39f2536c9f114da29dc5638a649a2b067c0ce8d14962f361476382a11d292c3e2a590e72189247648a854917462472583cb0f162e2c1a69dce5f054238da229c14708a53406024804700863402542c58d16ee0ecc1dc8af709f62a12628c3511f5d30660198037006230da0efd17d070a3142070c1df1831037607080dc816f140c05b8d359e420cac78b4195832e065468a4bb180922ec268fc32d066637ca599cb331a66050c6aa4cff877224ca672c049008a37d2669c1b7033603424e5c3b31395303e10e8c0e97f703747af8bfb17a131962c6851718c932860cf81991be13216106820916d1319665384ff18be3b325b2cb6519fd317e6538c6496cb05040a68ddf0b1e37b2339cca11909142e02380451b81038606f80e081bb038407180db18d1016606e8f6f17a201642c78c691cbe373406d86730a162d92616c4ff0a06194a5fbc7fb1b5e32cc05d8eac979300cc01a803118591a8648a85490d422476494891c80b338f47328e571ac60a8402c466d9c9a06bc6e143bd8b1a145c7b780dd0cda036c1de8c689767344c522c4f70a0229125bbc4ad1e552aae0c981991b7d23d655588f519ca2bae2c78cd2951f2a3c575870c923324647694a75a1c617c48e284d7213e14a481849199e1a163c78349139ce2163c73540dd9ede2f4472880dd18bd244653a8bc8835733e40d58dd283972ecc6c540d19232244c27d8910802738347248cf901a238f46e98e7b1d0603cc0448271039600d41748012835706ac73840b7865a02da582cb771a61140e281850b09fa2c125f8cbf117ed346e6e68b0d1cbd1dbe2dd876e9a333b9c7908daf1c4e3a2406f8ca700922ccc2294d13947e28e44278a3c922b2454489884f1221066e0cd8a989233140448c4d0f8b1a145c24e898b11de2cfc16b8e71033a346a686cbef1a0f06746964d03869a42623f3c58d0a2e1f9c27f8e6499ff05040a68de899df08741088e4099cb06746714b9381ca022c5c94cd38326334a66ecdc30b1e374a66ace550b1e3a3a603d0a121a63de25fdcc0717f5164e66a85931bdd334e0cc8dba97f301145fc462f8b1e18bc79241118222378a5f0c0df17c1333e8718c098b1240025e8cc091ab9))) (q (q (ReplayFast.packedGroup 6 0x7b41fa83fd08fe2d9c07d85c7055e0d640f78029039e46fc044926886b33fbc0f5852f08e60bc43cc41ed8b1a438c84f8057059209fc3b1818d01ea18dc3b780fb0b8e171431d82af0f3a3d1c22e813d02aa130c0dc92691232098413c85431efa265c0bd8a6d01da2ecc092921d05c903ee07a861f0c7a21f4665405780ae432c1fc840702ae046c07d8f4b22fe10142008b7303da008c13f80c7002623342da91c51eb20e120f6c0572196055c7ac81b880af015c7c084c1119a18fc009858d05aa438c8a9909f03da40e46ff90e3064a163413f879f07d211141ac8315115e0ef43178fc315550d666ff90e3064a3e042c6827f0f3e23341f4864d072e0e7c1ff8c650c9e180c31780cb06b2031a301cbc901ba180c25688468c9f034466a8af509121d4c4ec464d9bfe438c2c6879f088a0bcc1fe86d1123218f42fc8a6d19aa067c35044c18982015c7c089968983004c31f82d504fe2f2c6a38013119a015c2c690e3213e37fc0fa8bc9064a3e0431f82d5057209fc3cf80dd031a0d9c1f48637199649a4542863d04c216dc32783fd18ca130432686030306072a301c6031d11193633986991959130605b8a851792037457a8a6119ca19344ec8bfb0ca213043fd8c710d762c4a530c4ad0c05193e54280dd1fb20b8c362867b0bce2ddc5e8913f1ba5179e27f8c2d211a01146fc40598bce01646a6460397a23d7c32742c796aa2f040bf8c3080b3060c62d4057919a09fc2c6876307d2004c02c83fd0c6a11fc16a839121c6427c1928057009a29843d94057a1c60e441638fc3199e08242fa880f0c06015c344c281107917d65b485f5122218bc2c781c1017918be65081aa8beb2da447780bd17f622f414088c0858f0e4416380cb0be901662c68763002618fc16a90e3213e01648718135923229b40cf88ef026a3caa02cd0e3064a0ae413f83e917960b146a3818d01ba18dc9348a851232098404482e30d8e1964344862f038e0162317cbc9150a29b469a8bf10c5e331a5e5c2c7037606e406481551795235e46b8c25187605fc6a44c2582fa060c62b48d79c0e31a40c08c248beb066c47788d7105623042fa88bc998f19346208dad017632c2614cc29198d34d664581831b110e56295853b07293466295853b073934561388eb69a27055c26c4bb1808a2ec2687c34905d9332e2c49268994f0a541574c87809201146e54c5f806e00c43394c53831e36f2575caab15d62fda009c01307b931066c68183191d2fee64381831b092fde0cc8cca963b317c6538e9304363b323ddc95b03bd00e67ea8d4b02fe30fa009c01304fe0ffc01c825504ba0b2c3dd808d11760e0423a817b163a187c331863b0a891eee009858d059e0ff41ff803904ae40ac12e825508020fd43dd83e917ee0e0458e858d119a417c30f85450c7616142e98325172606ec81c80b7150a334c4258369095a34625fbc0130c6a00e413f83f508fe02c41b284728073438c01c4b559782350a576cc5303063512538cd531ab635546ac821d0d311b6e7b786db17f526de2c68b3f15ee360c54148cd80f6427201cc2cf00710aae0408b55169e053434c40398072004c1fe83f507fe163484f90d3055618ec1cf909115d90aae2c6827f0f3e0aaa3a2cb070a961d1431645e782fa05fc62042ab8b1a004c01c863d0bf20ff484f90d30c6a3e041658a7104fe15ac222839906a6150c1b0850d03b202244db80c91a2649a42a481770336334c46682ab0bcd2c8e848839e80730b3c01c4b218a5214e4299895b04bd00e601c8b1d8a66170c31e4a45948a28e427d8a3c8dc32a145e88f5f0c9e394471b8bc51cbe1b84722464f950a337402286550cfa44fa01cc01307fe16341fa863508fe0ff484f90d318ca1d8c13f82cb08020fa430f8325163a1174033807b15da18ec01c917508d22a147eb864e80730c9400983fd0b1a0ffc1fa863508fe427c869876304fe0b2c20083e908e600e44db850c963b004c2c683ff07ea18d423f909f0ec60ff4869832518ca09fc165840107d2187c03b8063027a055401c846905e22bb431d864f91922c743278fc32002343c68a88468c9f09140c6879924d20724130864f095a2fda327c0b701ba30644578b3f19ca19343fd86530c9e1aac3498287217a361258ecbd113b22cfc4e58bfd054238f24ecc7f11cfa2f146e6842513b12bb630f863d03be366201cc1b908e63f8401c4ae595ca2bb459146db950a037460c8f6f17a23d7c7f380450db52bb65768b1d02fa2c8266ac1c101a100e605b866919a600e468c43f787ee0dd2655c5671f0d2fae30f84b90c0a3d2c1fbc2a907ed2ece62681831a7929b67478e550b1e3a1a4f4cdd11cde068c705406980d200fa4cec6530d560a1c47ac26704d6339a384c18319551b961ec91d11f024ad236dc0ef205919366b78e37030631ca07ec5f1096e101407e84d6896722bc0688b3f03823a1a155c5490966204438486db0dca193439387490b2227a4862899d046229b207ec15701fa0aac1ba401d803a05ca419c8af10650e161c288f501a22dda419c80f1e5520be41a84fb106d0c5641a8833105e20b418a88369523140427d8a90915f16344574a99a3e22a642c78b339d0e36ec7124a999d1e38b40be8db2950b2fac599436996d2233c7388e3d1cae0da4724487d82aa42ea407c58d101e) (ReplayFast.packedGroup 6 0x20cc1b48923811a4774165817a8c5f22b43b78aed07ae163420b862f1cd22f6c7b3462f915a1dbc15d80eb07ae2bb44d4858d037a03fc4cf86450c3e411c871863d0eda3e343178673102a256c01f898b12463b941dec3bd1961267e4d4899e95f730ac58e48ad915a2bb621981bc915b3f1c15d8505031a163445688cf0c62411c871863d0bee40a4294929508be460c03d83290692321426982091fd634041b48c5f15da29b2456c2bb0b1a06f4026812f01fe10b44ca845f230605ec1a4808d072e0da44078c0d115a1c542e94af59a02141405e8aed94c21a3a15dc58d078a0d3484c8709037a10cc15d85b90b7e1dd431e88ce857706f42198fc70b1a424438483d7078a2a0c82f879f019e0d3484c83ab031a0f5c3b789a915060aea4d4c62320a10aee2c68445133e1914871876d0e2a0e1415d8744933f18741688816932b188c4ca41c79776071c0a68d90932b0b0c0b485d28e1316344c8466798c6092471946538ca6124424389948ca726a4242899e89fb13f432942bb9fb20d641c28c290e12087c021826b06620e9c05f86650cce30fc6c8814d0575222e576888b090e2202576c485092222a2555c26918f52a5e5b490a118252a4e641827118f12a4669183311a391c162e585cf07ed131638284c4950717c48614115978a0452530cafb1ae113a611c84e904f127a665e8e2f0432392a4ecc2731ec126de10e8b0c8ee31dc452947098e12369a0f7c2571e9201cc0f747e795221f9a4cbc2d11227432c0dc411182223612481c5290a6209e247dc17d16f923de5fe8e5e91af051c6c848cf8c62191243ec64505a23d64428d0cb0369028e1c28393150613dc051436986b20e142c7836914d9211e61b86991871193e32791ea904b27a40c981991b791fee07390048fcf2a5c54947b181f205ea06bc1b701ae34c200ec01d0f611eb61a88f870a2d1d4e3a98f1e8f3b11fc5d384808f1f3e041ff92208eeb14cc7b383ff0bcd0e161c28e8e8ee723f447d864d909e23da069c64d01a51d8e58d819917651d4e1d38d2c8e3b2bb40bf817d1865109e2138d49184a381a213c427184a05fc61d4427884e3572381cbfb1ca11bd65fb92028db739ec74187e70d311a8616582cf1ff919ce29c852904be2c848b542d785ae23ba14cc299005d0b5e407849d13160b5c7ec4659811a0b0c0b94325864a39aa327c56b04aa1512163c2c71f05193606f8bac8c5f4b8c36846038ad617d611a825e8bcf14a4959450597c2233a27fc78f03c2097a260c2a116190226772808901aa34b2044c0891dc912ce716817f196d114e0bf8cb08343101c1fb41919d5634ec6d6403980721eb20c7cc53031e06440d04069962e141201fc069007e345476943f99316272c034803f1a2a21421c9ce8706d336b40c18cb083470da47358dcd0346381a1b4ccdd06d2163c48981a31c190da672681a31c010c562568bfa84b3096448983150b1e0c9664b81831b2d0c566cd8183193909665b48259095a31047ab86b30cb20b941338ddd161a35ea12ccbd104b2346a188cb0d1b99096666e8b0d17f908161248e368397078415740899bf63be47628d2d02860c4202bc5311049004e1ee801300ae4574044815722e2072c8ee808d01f2080e7c081bd02e9072e04481570396405422e41cb8112055c8b8801300ae4574200858d2112072c09a8dff04b1072e009805704fe02d20dbcf1b1bfa3bf43b98f24826b31448cb40fb8c3e14a429b863b1b4902262c68057002609fc84480af004e45dc009827f016a02bc1b08023004a0d9c8cf88cd22ba0fa42c6808901f60ff41c98ccf21c6081484f8d0116d237fc82580b7093640e4669819b150a0da45f081cb08a6298471340fb919a1634381905f0dea1634466905f20720962044c903036d015e02b80fb0b1a422409a808907fa40e42008f81053e0fa422282c902ee438c84f8dff0db613fc18a4089826a42a42c683250406171c2e2805701ea1e744928b310612181407d90391f02004c13f88cd055e07bc04491cb01960962192c4050981080e09a858d04fe1b4431e413581f604d402b8401080a0fe42c6876301ea0ab45f5909f09aa12cc101431595d60c5209ad0e30bce0fd409a858d213e233413f83250ec603ec02b80130c3e18d423f82c916ce40e40f688650c0618bc15785c7208e032c2fa462f888a07644ad81ef0bf2009401489b702e6235a301c58d1fde29d4297853108e602247e185f48bcf03ec09a805701ea105c1ec90391662163484f88cd04fe0c943b18013208e07b406585f5132d04d607d83fd0b1a427c3b1813483db3d1c42582ae81f707b407d8405080213065b9839681f7130430284b900ae09fc07d44ff858e235c2c780588983015c2c6827f0f3e07b42608b97072e0fd423a909f1bfe004c46684ff055e171c07d44ff8592187c0f7895b004a00a48df817b037113062c6805703da09fc3cf82f307fa0d2404090a908ba055407d92690b8e022415743859b66060c65b41ed83da055c22e832904fe233438e917f0dea015c20084050b1a1d8c07a829f088a0ab440284d501ba45c466592690c7a09842fc838516ca12b479584ff0bce2fa465886ab050e0ef61248eaa870b03747438bfd19ba2cfc4db814318de1dd472b43599a6a39520f6c057119a09fc009858d0c7e438c8f28325213e)) (q (ReplayFast.packedGroup 6 0x214c07e80d102eb47848ee40fd8b1a0ef206bd1a107be1634814899120de035c2368fc3233e493c90880fd230614843d6807709ae406c2f240fd8b1a26441b4880f1a0e3a1a06bd06f0b1a2644814927d01ae467c068d24f11de0e4c06840d7a0de16344c883df1e8223bc599882a811303f4051858d0112035c30f860707ee100c1eb81a10966132c2f8920d06d20234841817501fe06aa259c0d7014602241fb84030c3e181c0d0845701fa163454c8039241a420c2f8883888070fdc06b86070c3e022405180fd20521cf42018fc310660da48c181550ec50fde1fb808883472bac0d141ab835634321fbc4890926220206bc089014603f42c68645119e187431982d305a20b340bb888b0cb20fdc06b8b330fbe12241d98aba87ef028c54c840520820fdc7f7819b0346182466a915d096519668378403953200e48c1908302aa066a09ac489092a22a2044c0a301fa163404481350c3e181c20183d70cb248342f883f709962a0c4778b328cb3028c41884851059100e09a808906a216340f7d18300ee27d209ac0a30751035e20283f70c121eb2068c83b092220b2044c0a301fa1114384845507ae04d430f86070c7e438c0db81a10c3e0fa41b48a990cb2420c04691cb1f3605dc20185f102ea07bc19082cb01a203fc059919f06ce01cc103808917e2035a0dbc835106d04d638480fd0b1a1914467861d0c660b4c16882cd014605dc22b83e9026a101482083f702363fbc57d842f0c12008c068882b036e02cc2598e8e836f0d9c1cb90830a0a06da384c0a301fa1c2430f86070e7a40a4871877506d22a64419c177105f0b2c8cf4775905a20bc1d98f2a8e13163432282d1059a41bc0bb81359532457a07ec58d0e1226441eb81350c1203f409a860907ae1914467861d07ee1dd207ec61f241a0f143ba856501f904d61a682a3026a0f3a3bad091078a2a0c82f47098e1220cc051858d10fa187c3038d03022a0f1444885bf0eea18f2448c6070c3e115c1eb84cb107121f638488330146163432288cf059a05dc2c686450c3a115c2c68115033610cc9604839a582066a419c0a30b1a1c2441c88330c8a187c30390e31a0621f41e24839888a20dc8af863f21c620d641c884f106921f66ff80d1070a0dd63828374906718fc1d4c3a90fbe23fa0d5c1ab0b1e2442382c5bf0e091ea60a387a88fdf154449447ab892a1fba3d1c09b17711d6e0a0875a8bd3153c2f441278282049a3cfc09513b11e6e09f90b68ea30cec5ff4739843a304a388c5f112d1176e0a38b8e86bb0d7493c4523903a148a2bfc0470afd000e01a80028947176c25146bf8ae22242347c6090f551a3630487a28d1303d43cd466b86762fca32cc36909d22a62325cb5d11f62e82317ce31049231822fcc2dd05b625ca28dc199033a33620d5cb05035513ce0c9819d19c113a62e986630cb1132e4d48176893b1f7c5ce44079a1239321fcc1bd23ca03fc01743bda3c20f120eace4b0292354a0e3c0490086349a051c1c7014616340ea82bb858219142c4912b037507560e380a305a6481a0e3c0a3038e0754203858d132e0b0432285350a6618ec1fb41d58146071c89a81b8838f0aec05181c703aa0fa40c6803901ba203c7128dad1ada3a1a15dc0a303aa424c2c682bb058340c432242bb814600e47ba863f111507562c681150375071e0518f75007207540dc812f086610c48c1818d0b1a045406e8a6d038e2984346888b208e438c31e8c852126117c40783491e3e3cac60c908c83ab028c0dd41118dd6206c13c40fb84d6035405f80bb8cd60a1a051c18d0b1a02ec0d9809301460f5c22a80fb0c3e181c82390e30c7a49f45c98b9922b6045406485290a7214cc849832100e60a8c016802b1fde0b0c38881f106ea097c1b4806881f7028c22a845707ae0fa405d81b3009606342c688cf0c8a187431982cd05a60b448ae8f590ede105c07d81670e6a47843728797022a150c29b8111099613a403483931fb20d6415d898a80d3203c034868910850446268836912324284407827902221f5c140884281f7115c7ac876f22ba1634322861d08aa024c0ad844502f6198c2fc860901f613d41518135079e075215dc2810fad07562c6888b07262bdc24e89cb0522177430787390d7e0b041178cfe81f745742c680fb022b039c3cf40a38176024c0518607208e40a406440a38b1a233c05d81b31a262a14025818d2052191430e8633059a0b4c168915d022a059c1ef873523c21e2c3cb899124d2150c29b8d0f01ba09e460c81d503fa428410084ed1e6a1eb42178c65014629b405b880f19ca1a3a08ac0930b1a05ec4c8811506a2460c03b851b0a3e09f63048662822b457407dc369111502ee2c680bb02ae3d6468980f505520f5c0ab8aed177e21f205dc0fb02ce05ac15d845507d216348f083c50e6a14ec29b85430a5e474493783df031a49f47e38aed23ca09f4467864509da00bc32586e505a645ac0e481d5097e134405984f30a3e083405d83f9072502ee2c683c5101e1d4408a80bb077a1f5a05dcd97192e3bb405d8ea2857703ec8f0816b02ce40a445d91e123a2484460c858d078a1cd429d818d24fa3f1c57691e5037a233c276802f025e075422f918316d20ca41b4880f15e903ee456876f15da0aec2c6862f0b7e233c2f890e30c7a48340de80fb01fe) (ReplayFast.packedGroup 6 0x1f223edcaa508962a7a26ec56b20aa13741cc47c781020bcc68c47bb842e08743bd90a11d391ec670a82171c1d1eb629785370b451e3e80c8f6322911c9619787248eeb0e2c07890b48ee714c429c85a2834b06940d48dc68ec701240218cf08e8b30442558b9e8e7b02343d8401d81f20072394c5e3052210da384c1450e111c9619e8e828e1305446e246ff829a05046f546fb84d6099c68246e19dd212ac72a46db996a12ac63646d580f21b5216dc2db10c11b5603883cc8d970d7c1e246c981d222ea252c7190949021e1988f1c810b021c04286fe87a73c242558e6e849f00c41e9824e8ce305445a446679456111c51046598286373a2fac23b0dd917be1a3834105e10a5e2ac82968b333c2478384af1cdd162e2c588eb05ba26222c5c2db1189131e2638ad70896111c578458784724be22a8c551095612b479345519d1612a4743454987860f0403e453f80f21662296c235005d148607c927e8a3729941d68a5a8807166c201417581ea0f7c0ba41698a7a173c0b48fa48a27039c1bc92f30191044e089839f24b914461e180ea8a072e840bf8b3483cb0a540f244e997663742265cc2919ed12ce7bc92a11e8d129e63f8d7d0306391a1dac609076912963e38a9c88db11b4133826b183511b65558c2088932bcc6bc82691981110e4c7882314b910ae2b285b2875f039c1d7441795220cdc1958d288807167c2a243f7962241347bd40b7853a02dc2fa43bd8a1a097c11b83da86c315641b0439b86a20d342d143698b02144c2774361845e10da1a1c32d06663c4206cc0d91caa036c63640d981be0364645431b84ee160c10081fd20010c5e1a691ae861b020419b832b18050be627c91e285af14ec3c58f328583199c72642bb8b06030482b42978aa21c3213ec025252509662c3925c84370d840644205874a0e8467841ef8a6e14a41cd839f07fa11f20f3c51b163506de2a58f93219d06ae0d38cec81130cdc1988efe8017002c2c680890c6a068e2e185330e51002e00580890b1a18d4322920d03460ff48718c5114e9068e1a881ee82eb0a5c2f241138a5a14fc1cc40bd9e660d9406440b792b645aa034c6d50635003e946847c80170224005834d226e163484d83ab088a106c31a86450c3e181c87183c513220f34848811506ce0e241c183e907fe0f5c6ff8475019e1eec60c876d00d20b0491a8fc7037614e42b78c850412056c0d589a9102a097c680807f053e1c5400780b703861d146b140b79832211c05b8da90d32368205bcc2d160e140c32f84490ca2455c35d8d6922aa3592007c00f028e05243a28e64801f02dc0c1800f0a0632b41958ca4801f017c32a86c90da619c4089800f05f2327c61183a7062d02de3a286da80d316343228607088a132c03484eb258501a60cd8cd30ee624542b985490b221c9432490cf090a2432005c1a300d213ac026818d011205d420083fd07ae0ffc005858d083618d4322847f058218dc91a90e307221db423085290a7214dc3798c851f1a3fbc17881b302d6340405b87990f1a14140e882d520f2091412f809d017a2f445ef8d8514c21f6a05ec0bd028e052447b40bd8a0a340402f86cb152a129c1d980bd0fce2c1c2f78f4280d3068c0c6808902ea10041fe83d708aa0ffc005858d0c6a191423f82c10c6e187c303923521c60e443b681b902ce14a429c8a85037a110c9348fef22e60c8403980cf0f76317c016884b04be0a7464286e100d20a7c12c83148347068c275808902ea0f5c1ff858d0c6a4b0c32241a3811205d400583d708aa0ffc2c686350c8a11fc30390e30de6110c19089a9241505d60058b7f0111002e044858d083618d432286370c3e181c8718175085a05548a084eb0c7a411c29481a1073e2e4c0d182bb011a06ac0c6800a83570ffc4d4878e801732140ad8505013a0684814845f08fa3fac8cf807b0652118483c84d3059e08240d580bd0766129c25686fb1d06002c67c40bd9a02141477d8d3f017a05348a841ab960e2b74457854b0c5a1d343428189021a20244e241a389d610b40d183ff2585068e81489a501fe467c0468b2483430ff493241758b1a022431a864521c6181c30f81a1172606f40ba834308560c840d583ff09d2068c2c680890c6a1914871860703422e4c0ba842b037a187c1a1832103560ffc2748dff19a644dc2228773036e33246d741b7888a02242c686350c8a181c0d08b93037a06dc0bad15b02ea110a0dbd0e30ee6187c1a1842b064206ac1ff8dff09d2334c0db81e7074a3a240be8e2683cf33e40be8ce28357009c81489a5015e0b2c90541a18b1a022431a86450c0e18f41cf83fd173205d61ef847c824f086c1108b691ef23a4a07ec0f3024d035e46c849111d1034609a915e814731a41028e50811302242e185330146115431e876f097216342e185cd0976191416890cb0949028e04484b90b1a12dc28b89911445022604483df0c42028c2c6927d0c8a233c31982d305a20b348d080d708aa115c0688f7510a605d420b80fd249e0c340d081ab01263f0c0b9827d054506ae2a388530b1a03ac03e881b0a2209dc2c582d7236e05cc07f8d0c8343493c93e854710a616341b48f8f101e42840d080931ff63f0c0b984f100e600a47cf41a187be03ac03e81e71a1a03fc3cb40d1814602242c6927d0c8a18cc16982d11eea))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc2ea83ff0be210f4872851703660c4c32784c50cc21a8c81e85b1007602c413146a38e961d0c31c83cb24ee27c42fe92828cc30f1457b8849095602c477144c5952a262c27b865f161e13144d8465f89f614044d544f7937226d44d784f7161d193e4c08a4d0bff40f43a183cb24ee27ca070c1e9246a4a5487180e1049a3d64209800b0c9d09360f48607037206ec8658b93007103860f483d723ca18fc87192350c0e11fc2ff81312196186416581ef132a06cc1ff85f124a21edc070809d2376467c03981f50c9e145c32f824d207a16c469f803b07660a044a7424d8e961a8c37e824d0e1a198490f89348cc31ba424289548cbf25ec242897681c307a4871923507ae18fc23f85ff026218648f28607219607bc4ca83ff24a21edc20485f10baa06cc165863d0ade0e7c1d5909103ea145c1b3864f0cc20384058803b036e197a374cacd157a3f744a640e18fc62b1c13580e08cc319844c28977003625fa330c99b090a269a327ca0d090a28c20f7c6070c7a14e40dd8fa5172616fc30d811503dd186e1eb924324a1186623f83d70c0e18f429992350c3e0b5430c81bb25c205ec40b808d007a17c42048b2303e118661eb85330c0e187c5c986730ba60ffc204925116120e7a2ffc3d70c0e18f429991e50c3e10f40dc81bd07fe198c4ca801887c3438c91a860724d201d481483e08b33432c87a843c8aff04bc27581a107b515a602480431a21149e7308d8f0306324222cc607087a1ddc972441d8242047c83790be81ab03542bf441387ae1f2c20843d1901216421bec79b20d244fa1bdc3d908250d4e4e589cc85130dec327428388260df420a422f9c9a33b47218f5b051107a61a981e9045e18fc3f6422f83d218fc141822f15f20a0c1178ad8850708bc4df81e90c7e0a0c1ee822f03d20f4454f8aad1066107492a83b914fe11e41b689a0883b1b541e2812108f226821e8c28307ba08bc0f483d1083a0ecc23c836d13422b4a1e8c28307ba08bc0f483d108f20db44d08a1487a30a0c1e283d10922131a1e8c3dd24aa07a2141c22f03d20f44141841d14fe0ee4556441d87662a32141c1e907a20f1423b82d307b211c42f6822f08b2107422784510b320e4c83b901f21961eec80c8ce505063a1c6fd87790cfa1d6a27ec48513c5116623b8f27083b11dc1c9885308a508be245822e87a311dc1ec85ed1f62059c41383d100e209fc08d845887a33ec42b48477079a213492743538c8607a205dc0bb017108be0f4863f045e0d4c7c087ec86a707a411786430fda0b4c23b83d908e212341e28a8b1596254438c80a1196108be4dd87ed03d208bc23c836d06a50dc66d88e8b030632d21a9c2bb07ba19841a9436d9166047c1f38f4086a71234554422f845e07a215dc4470fb508be32183c507ba18d42a841e9857607a411789cf13c2438c4ed89df115e006c32089dc803713ec00d422f83d208bc24589d6845f122c0f482bb045e19044e9422fa1c6274427e89d483d307a451582bb03d228141178641144d08be2b983b3161e438c51284fb145107a624582bb03d208bc2418ab8845f0e4432090e314ca2b245618acd0c360a4425a85fd0ae213ec2ee83d1083a2a9c3938f810f7a2a220f4c2bb0bfe07a43208a0c83d340f43a486e90c321bc400981e90a4e11fc1b841e9a07a1d24374861921c607a47c08aa50fb6213c55141e9a1c640f43a486e90c3207a4225884f141507a62a5858d207a1d2c37e86dd0fc22a945438af71582298c11787bd09ee253427a8abd21a635cc0f482f306060db43cc83528bff0e442418a068a4f120c5508ab70bfe112c2d4806d09ea149a1b8c4830b1a0f145408ab70772112c79342bb86e228b42488a048467160c7f68233254e158415d84cd22e6097c1e38347180d0dc6246928e845f08bc050872906e2056c1a9c353174d23fe14081b691f70eb454d47c9909e270232fc4f50f9113f6225884e850718d46584085896a152c81e874d0d0a1d2c0c28f990312070c2568085014e06dc587865f050613f247bc26b06b123be865803891d702cc83280b491d3395470b817f1915233e6c88e630306324a462cc811c2605fc72548af8bae178c4ef47c99bfe16c22d2d0710c56418c4a445279bfe2ad2231c5010e190d5e1ab84630a4d09362a78281045a0932231c5a508c516c65838b0a8b5f171420a45a98bae183a292c743079649d2231c5af0b5216c429284628f27097c16a45b3a54e08047f692a7239a45cc7a3850c8acb15942d9478b8f163d5214dc23b0b063f7c14d45b3861217c42d945558a02155213dc36506c609ec017416d82da06fc3c945258c36149238ec5c30f91060638e81808e8f12d43a348ad8bae43bc31547c186f2100a363c6ad0d8d155e21b8557051e1f02426c2d3233d114e74384531c492086426882118c605f461a489188f2475a423c5cd0b86211a0c0cd5518c20604701487d9b2606ea430cc8103063602058c449030611b2048cf81117602c40488ba6908f173c3c5861287eb174c7b383f5073920ee0b581670d620ff42bb47398ee61bb2093c739024e3a8410b8ecc90733e9416a48378c4214bc29b835f23f120d60d28e05035e36d2419ca9f089a2aba418c5db0296357a416c1cf06ed20562dd85cd158a0202093c21f024d1f9e04082f3172d1f262dd85cf0b9a) (q (ReplayFast.packedGroup 6 0x14d42998aed0ba5052e2ed814a894b060c69b435386a636121cfc26b1fed0a0e0198031000230d460b8b75186107be08a864308fa07a41eb92a303d20454321847d102a0f5c23f803b026206cc0f7839f25c205ec16a87a3053a08dc01e8fed0506100c1c185b908290a0e08a864308fe157c14183990a6a41f42d1439f83d200ec08a81b303de190c23e881508fe188c16282c30bea1f04141c1150c8611fc28880d303d204c41f08a5923ca11f440a855f06ce0f5c2c6803b073e10d420a8283060a151403e8597041a1294259849b0b620c9432986310b7a12ac135824e8c632f1420987631d0a19c472f45b1895a1d8c2d844a587c218c419284a50ca612ac42446319a0212b42d8c0d300de39fc10286e2873f157c1eb85b70be2102421c839f0732168c3c087331f5907be321847f08fa20541b383d707d20e148dd838f0eb2188c16582c50bea16dc2f890b5233e10e42c0859700ea01cc1048c85064207d4173849b03de16c42558f05094b3b8c37d865283df141425682a307c22dc480584a91ced045608a81e90cea07bc31881e9022a19d47ba885323c20f141ef803b00160b4c2388393094a1b462488a0c8c6347841e285508b7b12ac272cd870306322221fc33d066e39da209ce8909523a320bec17d1aa10fc683c850507c217fc5b883cd0ca22b1c8a78e4a84bb095412e8544879b2dc44ce439d84d6194a187c5b70b7a10f208ac67503d21b44187839d21960f3408a81b4879b432c42880e71e9e1b541e6811b02420d1c1f1843f0b6e103a1cec675061e00ec1ce8039167245721cec1bb061f1b4418786d51eb10c3e01d81e90dce00ec36887190c8a0b3416986330c6207a433a903506b2233c10e802b25c200ec32286d107e20e74069830f23e607cc1b880bb0956242a1cec0e70366104a187c7c71fb20d6401592e10c3a0fe404d91b7073a0d1c18784e504ee1f5c140865281773f640c683f9099601fc13580ba8e332ce48f547099cde05fc64d46e9996a05fc74546d1807607a436886e780160fc2368c6750aa11b162178b5087430e843a946a38dce0a321d2c033006a353a1d0c3a1074a349a102c20514ed19d631a81ee8ce712a4729414b829620c40a28d32870b06f40dd813124450a8e1c282a31e520cdc78a45b18b62397a2b4c049008615a46928cfd1a3a2034694466186a6354a327c0ef16f118663ca820a8c07093c28691bd1a5d0b7e13382de82fb05f4617817f1a8105f60c1817d189d17fe2ff8e85066a39d22ffc339066639da2d8c7f1178a16c44f5438586720e122d8ce850c1a3a222b5ce530c1a395a286cc1f197e060c67543e18f52252c1f042ef9ef6086c1cc807505dd13f6286856b007a180c33a8398804b082c104802500e6032227bc609064111260a78708885700b4014832100f2046a209cf4f08750fc61f88a4e8437086c1cc43f1890e28c2138c08d04e10f8673083d1829205346af424f984e093c67a438586660cec78c42e385c60d4c6c082131ae90d4e3008c450306370a171c21d14d608443008d7685470cd419e8f1684e34b843c3813102f5096625c8258849f060c662424d939212444dd41ef807619120e8c0e71e9d06de40c81d108550386015832106823dec08980858af61f9a01dc64121c618fc042803b138627144e089c7094626f201dc08503d2181c31e856f246a4a5431f90e300761bcc7c08f5906a6270c4e289c70a961f242eb84451f12186c3a585f10dfa0f4201dc1e907ae021431f90e3246a181c070800b087a494409890cb0f6e104c30d847f0c3217542f882cb03de145c0d981b7049a202401d8281125a1214495424d93aa12144f241b792e225ac4b7801b12d9038627e89d2810b07a4303863d0ade18fc871923501c210741f0824d07be49f40b686f30902056c0d9864f049e021400590e506261edc351903d1442043422684491b0d02161b3856f14a240f40db8031010906de3a1874d07961a1493b8189021a29a2042c615207a1d0c1e5927713e227bc53487bf076604340db82810109093e4c185dd130a40f43a587490c721bc4087897e849b07a407083e10262181c20e863f21c648d423e824d0366093c1e2827107e2262c491839284e309c426282cb23b909c6970820b007d093e0f480e107c218fc23e824d036604c4303841d0c7a438c91a8637031a09c42d884f708fa093c165800b23d61542127c2b91fb2132c2f390930da2002c17180431ef6424406782a3119e0dc43628209049e46f41c245b18a524b840bd820b011a479c25385e70da226440238f7b019e0a8c1b888cf06b2093c1c2833d129618343a0427183d203841f0863f08fa09340d981310c0e107431e90e3246a063413883f109ef1314165803f233e01cc10444c59fb223dc265427188fa14a4970817b041601fc04691e709963f6425386d1132209c41518c8522461b82070c1e90c0e18f42b78529246a4a5431f90e301c205b43798f8102b63d641e282d5098a2e4c048825700e60a8c10492e90bfe002c872831309ee1984351903d0b6234fc47d8d0a8cc30f1457b8bc5162e12ac37d8f0489ef262c69f865f09ed17fe1e28a4b0cc228342ff88fb0b6234fa330c98d133226cc4d683ad09f234fa262c6f302ce056c93e8f8107ae181c31e85330ade14e429492350c3e19cc12f87cf03b2) (ReplayFast.packedGroup 6 0x1204029800708d205ac0b381e902da0f7c31088150806473411a868f0012102405c805f087502e602882eb0f31017e0f48c8507c20bcc0b3816d053a082c40a82450c420454321858d0076063402681b3086a1e6406982830606017c680828d0e761a9c33280b9016225f41178b8d067a0cc40c18ca8845f36543f78813131102e6392805b049e31ac37d8716801308d41058245022a163401d81e9031a105418781b301a60944642805f040a0f8460c828d0e761aac35386950cca08bc05884ab049e149c05c8717001230f485e8c74845f10fc6378263113907860fd811500a6190c0f78481000e07841fe83ff15f615843b9825f180e3064266853301ba09140b5816703d205b4310858d083606348b586c524c210cc5fc8a85045e2d6432386770cc212b41a9422f98321cec1968f5f0ea232cc0c18dae83c3045426685810ac21dcc12f92f1048a07a40b683df0b1a00ec0c68c8503c208bc1fb843b0366017c680828307c20374146873b0d561a9c73f83ef095a199405887170c0508be08a85610ee6097c97881e1099a160464283e101ba09142c6803b03d230641518415061e06cc102873b00bf2ef42de805e840b011c0218b71095634120f7c053000e11a40b5816703d20f7c31081150b1a00ec1b3855f03de165c2d083990fce03741a58f5303f6091426e823520fa126c8f284fd0f320ed41ae900f252a14740d08073041a0f8406485b11a020c940c3822f0e7612ac1f781831b5507be08a855f03d2001c1b3805308d216340c681fb048a08141c180dd0b461dcc978858104be3dec94a84b3034232141f0843b03660a0c2d88d01064a08bc2de84ab03de4462117ce7f079a3942102c1150abe07a41cc83c30782166c0b5816702da0f7c31091e505ae1e2c20188c9252a08d403e85770c3208a20fdc115000e05b4093c64305a9014e003846903d205b431081150c86163401d818d2376014c1c78b91121e12048b992d300e6033c1fe8245239a0fdc872860907c20824680825704ba165c64281270002075425684ab03df3c741988f28800300cc01a80011ace35ac5ba8cb883ab44642568186824f34041f083a51cfe1cec117805f9c9615ac3b84053a376001c234816b02ce07a40b683df0c42056c08a864300be43dc240912d25a622ec2b091cd00ea01cc02983ff024e165c2a28253046a2cf441d87950a39049e08a81e925a615848cd8445048a45cc04e816d0c86163401d82571f8e2bb457d907909da08241478d01024e070c256818704b644620c3cb170499049e7af818703aa1a0434383cb0e9e1c1c83184b113ee0af428d4053917601cc310816721ee4b4c8e6824522e616340c6825704ba41e42c0859704123214029405fa376001c08a855f03d23e041b3809d02da056c321858d031a0b548f2824504ae02b412a878b05ae126c7a985810b2e49a4895929509a6049c282805f088a40ec275845f04120ca468081d503861cec32886bb095a0b8c74a81fb1d8d075628281870d0e1c1c25882050dc60efc35181d480bf141409383e10546014c3db85690e76194402f86970da60a840f784ad1dbe0b8c1f58ee28543104c727875d1c5d014e15183e10a0a014c25682e309563c147718ea91a563bdc37d828d05421062171ccc31b0a365c089c043073d014e15183e10a0a2dc41f8822e802310ec27b843c800f0454321847d000e102c23f80111eb2018c03b840d01f243d4865855f03d20f5c08985a10732014c3c08609085610ea0f7ced9095e3b5a089c55f0a6a166c1bc868b00ba4b8416a817b134600f202ec62324c500467ac8071105e1cf2003c1e9022a190c23e81ef08aa115c1ff83fd08fe157c1b383d707d200ec20d818d000e165c2d0801100ae0444029860915da10cc2179285043601cc28e84bf0226017417186790d360bf418a84ad0ef63b5a18accef1c9d044e5fc80dd1832044c18a84ad064a194c1338d7b030631f2196c28d0e761aac19683331a3e19ec3008d9c82272a145388e7300be191c369867705fa18046e440538fce26a4089401188fa115422b83ff08fe0d9c1eb83e90b1a063400881b322ba2f9c542824504ae0954106849b0eea0204389801700fe0a3403086ab00a6001203fc4ad179901863898081051a1cec35583330d6e2d5c5ee81fb175d005e5af8b47170e43ec586401195da0044165838480230b548cf80611329001e0f481150c8611f40f7845707fe0ff423f855f07ae144429a8379000e012c04991b902f2004416a8fcf04464a9a008c16925e5001e08a81e915da3f1c8ce80d30a6a0f0c57d8dff08aa115c1b383d707d2190c20d818d00222a1403f82cb25c2005c0038fed0415001e1228bb1150a034c29a859b1832157c1b383e90b1a08a412885db055649742e5863107ea0a3439d80070d561aa420b867b0cba499c88e8b1e80ff2bec16a8623135231541558a8e802304540f48aed1f8e467429a859b15f60d9c1eb86430b1a106c0c6804d026226546bf92e105aa05ec105829d048a01fc11b83f50386034c0ea828d0d4e1aa432e80a718ba319c236801118dd0fd668080d30a6a30642af836707d216342ed82ab07ea18c439d80b12246105a318cb4d03062ca2155c08105561a640c18b2e8bb716347b2873b170a2e0c20145358abe1eb41cc45119cd246ec97885a32256))) (q (q (ReplayFast.packedGroup 6 0xa2c7dd82b2838f10041ee41bf88160e0c2404165829a05920dac6b90d5a0a2a035c06b1ead064615d8832830f002c13f41818b8e1c120bec8e50896236a0b2c14302a2373a093cbbd0b1e365208fc47906d901562238a288003015400041158abe493a07dc33b06722f3a075c4490dfe1964730402b91d63ec401540e58016004a061c5b70b5d02c61358267016102ee2728e52815f32346c581831cad02b60e281c324bd023e2df83d724863daa02cc0591239014e64c8ed104923a9201dc0ad0b31001e08a8643000d00ae090811f00e24602003c00700a607a408a802b1eea023c39a853b0a8614bc93791e10c4200ec1ac82d504be47947ec86b10b66073425382670157261c2488976811f478486588b31eb2214c29f843b061e0fdc80f4053800e07a401587350a7647847ba83df007611c441b91730d9209140388f5904ae06345b785511f8e0e8402984ad03220932029ce5519ee03ec737402b800e07a408a80c3030e014c01582b90076106c04781b30bea1314329408f824e3f640c684e9025619fc361920f05c100ae02980c300564b840f48115000e061c2c6818d119e0d6406c82d5043a091405d828d0366024c35584e902f619ec076875e80a7001c06180e500a6023416591eb015e40a42a8405383d2030c9118131003e0454072802b25c202340038187031a0b5412a825707f215845b7808f207602ac895917325c2160c0299115040e0a243048259209a17da055cb5d17ca2db42608bb6811f02ac047855081cb030c0f48115000e00ec07281650c46061c3b783d707d202342c6818d05860b14165915d23d6477405781bd0bea05f42828367150601cc27591bf03ea3d9c5b7800101d6049e093814d11ad049e73181491ac103ae0e3812701d63c041ce8d2081cb07a40619223026204540038187030206d422a802b0ede0b541c2856122e603945f392690b06014c0ff881b06424bc48ad85c1051106d61879034830f432c459885307ae10ec187843d254a103a0c0c45702b102c60588ce682fb0f5c208909506fe10e42c08f7a824f03ac34c8d271e063c7c1a1839e81d73b6c34c8ee0811f166c345838d011d030e00380c3059606e40dd915d11dd030e08a800703d206e40dd8131025e432c01c82d50d9e00e48b9856101ca0954325912b0b06014c8e6838d0f5a206c1cd8550815b0f5c20e40ab8c461704138405fa5ba082c25e840280af157c1c1919b1ef5014e13b92a722b9002610b821d04223a42003c00712260022012ce1502fe3222004c007022a190c2c681e9001216842ce802502da3ccc2a1836306ca014c16380dd05aa06fc41081b90302091412f8131043a00bc14681c9039a1aac0be869d04ce07e2029c025000e014c0f44025822a00242ce85a10b2e07a43218007001e00ec23f802506a20ff422b80ad058e037402b8111104206ec0c0821b015601cc16a84ff00bd02b608a8009000e07a4321847f004a003c903835108ae02b440d81bb254e44aa012c115001216840038025016f109c25684a9166d02ae10e88210b1a063415c823f0536403c0be826705be1b1c1454025800e07a40128053a1ba45cc0dd4025822a00242cb80070c8607a423e847f07ae20541c087590b7209749034009800e04540f480ab0376002479990dd062e1eb2004c0ab03d2001c02981bf058e002408a8643007611f423f83fd08ae14d41bc8549037620840df81b9026213ac8df8369004a030c95381fd016d0096012805e816f04c42bf40ab8012001c08a864303d202ac1ef8f3321ba26940dd823306ca46e43d640ab83d2001c0298ae500120454321847d08fe0f5c055838306f210542dc91cd080608dc8dc81ba815737fc08a82c71042158401d877325e2097c7bc805f82fa099c3294053800e045432181e900a60f7c79989a5012203a43d6405380120454321847f071602ac08a856125e202b406482cb070a07a2004c007022a190c0f4800900be2b9416a81bf088208fc23e847f0aca07cc1fe84570536014c29a405f800e481a004c007022a190c0f4800915ca0b540df8a59088208fc23e847f0aca07cc1eb855f0536014c29a87730b460c1417f88390b020c842e3843880a708fc31181bf0b360de42018549048208a428992dd036a04c43474009800e07a400490dd25a5002600381150c8607a423e847f07ae0e2c3ac87730b7e20e2003c1e9000e18841ef816d08d200247ac85990b8607a408a8053239a4a52029c127022900260038469022a190c02981ef090200240fd805f07fa0ffc0f481150b3a165c0b3816d0c42479416b8545119208d41de829d0d89017e0fd8245022a00242ce85a10b2e190c0f7848100a6001c234816b02ce07a41ef86210b1a00ec0c688150a8a473411a900f0d1e017c05c907d08762f24026812f036603ac1f08fb3041a02dc2de8673030d02de68080dd0e760a3473f83ef0d4e02c425681830cca1c5c661405f846a403c12281150b4203742c6803b03d2306420a85b70be20c3c416843903660d1428e83e1040a083402f873b03aa0fc45de405f8bfe12b42558dab030632ba004c1150c8607bc2408053000e11a40f481fb03c200241fe83ff0ac205ac0b3862100be47940de82d70be60f6c11a840280bf059c0b683df0c4201348df82d7016e13b2004c11503c2166c0fd864303de) (ReplayFast.packedGroup 6 0x1f4a15cc4930ece20742458764853315cc95c4105820a0a640b942ab903e06e2151c4ab1dd50a86256867280ab113402a429d81ea1e340a042679936322c1338c7e8537216c00388d1092627520cacbef032a164a01ec5f90079017602e81f284b7096c2199038803b17b423b801d22dd0a2619c90ac8507001c4214271853e001a0a6d173029a4572132d1bf04c909be1a381a884cb10b40a04263893a0ea212ec4ad09563bda12dc1031f79096600d88e0840b0814300424b8ab23fd4352824a84af01347ed401d803a0dea12ac25509c226cc28089b484ab26bc32f89ac846f08dc296416391ea0992068c0412022019203fc16310f60344539403d930e1fd401e88ec808301fc020425382de3f8c7f6424d8aea23fa11fc093237108ce1eb925083d317842ef8ade802b00540f4405d802a0172112c0150b0d088e00a92f8844300542014215802a0dd20f9c01524fd07c600a924a83bf00544ad41b7802a1f3a0d5c01525e506a600a83ae834b00543b641a3802a13b20cbc0151f4d064e00a91b682e300547a9416f802a47320b4c0150cc5058600a843482bf00543ab4103802a040a0a7c0152161053600a9054828f005485a4145802a15120a0c0150ba504a607a81eb1679049e871861a822704ec09c802301fb01c406340ef835e3712074c16106ad009e013802d06c61c7a068c15f105102962b8928281173ea40ce819919ad02160938324810306bc0cf8dcc8083010441a81991b7101fe0cf883480d31fd446a406580ca06a40cf81b119b5019603281ab1c0901960c9819d19bd018608286a0801b0504006404f8b7e06da020c193034900f60c688028077087454b401780f2005a01bc15107a100360cb800c803f0514094401780f62cb200ac017173e00542e480170076007c38e87e908360194028830d009a1c4c0278041002e020401b8b6b1786300460a8141042a0ba426d80690c8d00ee00a806300ce005c3b7845f0075005601e8017010200dc1798b9f014a01841f4876f02ae021460a833700fe0d9c1ca8d19069a2dcc07488b7083601f45bd820d002a2dac02281411fe203f200ac41b002e020419180151802022c36b83a7168501fe01e807f069a440400b807f010200f4030876f02ae021460a8337173e029401b84b7097a2f541c380d117c605340778073044645645e1858d008e1cec122825681df005c3b784b7097a0ab40f840d1802e02041798a1904c5021600b8b9f014a020401b84b70972145c56d835115c22f542c6881b041a089c5f18bc3029a011c042873b1fee2b54130912b04b9021600b808106560ccc600857b1815018600b8b9f014a00f41ee90292076106c030807d069a01fe00b825280c3020400b8ae1182a0cdc01b813d02ae05545ad8be316d603bc1108b78807b005c3a2403b97120194028804f009a005c25c8c15178630042118232802f005c0328051009e01342e185cd096e12e439587e9083e1ff43f987f709f2451452340178c6a01fc00b85c30b9a173c2dd81a30c8200f415681df219600ec03b8f590c2606e424c403d802e14ac299807f0346168c59d814f0c8200f4337808105e614f425b825f151e01840b8858d010200dc29d85cd08e62d148a28bed09560cdc5e98113168101fe01e80170cb61f9c2408401225101868d387ec807b005c2e785bb0b9a170c45b861316a61ed489440178c6a068c2dd8641002e00f4423888a807b021426f4017897a00f425b806103e60b2400b81df044614f429982790c6a068c32084df0a56168c3da85bb1656125403f8847241d01fe3b884df0b9e12dc25c858b11be238427c862880c3005c01e81df044614f429982790c6a068c32084df03b214ac2d187b50b760b3c165806100fe211c042c495105501fe31a852b0a66005c0d185a30f6a00f40ec86410a7a077c1118279059e0b2c445806189be12dc25c800716561dc42c5849511be0be4470403d8c6a14ac29980170346168c3da866f01020bcc29e85cf096e097c5478641055e09640b88147107205a40b7847f08fa0d9c1f480850556034200bc6350cb614ec2e680170fce11fc2408473102a05bc1a8860b044e096200bc63515b6173c1268017233e0abc12a4017849a05c42e782af097212dc28b86410c6a163432d8081006e091403f83e9102a0d443058073044a2334048847f007a09bc3bf80ed01a206340988017150a08fc12d806106662f32137c4df000e1f7a03fc171097212dc28b858d0cb6020401b85cd134a141c5428b19047e018403f8b82849b12dc25e824c84d3098400142598a7a173c295825884c714f425b852b04be2b54386425d97aa2f0c1348b4284b7020401b80a5028e1cc439d8b4a84b30abc3c94257855a07ca0a3c14704ad077e04082f30b8617342e484b7097a16ec53e81de84af05345a742558a7a173c41c417182e22b3c10b8ba8829f053c5d58b9a84a7302c2568b9e849b095c2d54241891a12443e9414f82a2053c5c34171959e2f1a0b7c53b097a12ec0b8816e847f011c0228b62846b03fc1b9401f803e018c08e423389b61fda032c06700ca182a117c33722a1086e2e382ae840b41a43cd41fb84de33a200dc5d7003507e6024804519ca321c2578df683eb310472f41ef867a0cd477a41e98a721504298852083c305fc63f41d583a6329c12141c9843a)) (q (ReplayFast.packedGroup 6 0x3b22053c02f026e0584053418185b621c20bcc3d70349057e003810082af163436a4151989612a4624414f840a09c42714139a5b62a2a092c55f0731048620081c7251a2d4a02ec1930faa0172033c067074639b2027cf81009e01b657388a6809f4abc454861f114a0484451883f0bae01b444983d70c0e3fd43a5870f024604042aa804f113d048e38a815e80db048445188a50bae20fc2a788810246435c03641218c82222a08dc47502360484454864108ea048441f847b114e22942eb8ff50e961bf42ac88a31102048e90f8123259101b61f6806d024713d46ff889e809f17c41848f3d009e0692090c48510c5046e23a92b682032154080849110bd040631f864110ba0a6c42c88550036438c42b40fd87ca0bc2056cb09015903ce3be81f281db1764390403d831a00f206cc32f05fd031e0d992ee802f01d400b40ada2560bba053c25705e1020e099813907c604040d240038006420c001915d008f0b3c0034023a5e2191200fc14f22550036284912a8007000c01c800d1c162df425581b91c5203dc8df8214801b000c01c90411b7a3164705801f053e0ab47088e1911d209240068e1a803f000c7058039003e008c08d807902ae38a402384af1c49011e5be81a8803f00e400f80fd0235007e01c8003208220940238003007241bc2028e1f16fa085407690411b7a382c0228c590062020c2568e25003e2dcc710841b065602b2041c039000641bc2028e1f02ae316410681791c4a0e5c1b588f111960ac48fe40479c1612ac714401f869a10bc0e8878f0be5000e01c801f21960aa415680f5053e44d41f485030e12020c1a591fd006a029c374804702a2432420d816120263a041798049065e23a406c890b0ca21bbc001873b0d2e12a41368ba303c5029e865913506464322023c17f0db5007e02386e9003e1b6a041c0c723f9011e8fe80c7008e00e428183430e120364474818102ae03cc41291fd0ebe1b6433f867d053e1abc003811b0106098413a827305160a1c1228839214218cc1a58145210a09247f183bb1961020e011824721d5007e02380390a060d0c02291fd028603cc412875f0cfa19e432e80c7010605fc33b828908a6029c1a580310cfe1abc47480d91216455c00f828d06ce3a042c68b26814f039c15690a1000e036412282511fc6451c05382211cf20d9c15240c7843a23a2023c0c703c200e402382ad069647f410c82a90a060a7c0908343226a048c19186e902a20acc35986b50cae1a4c107907311d209241334123a19200e2090c1230371031e01c804723fa0ab41a58219053e410441283390685011e01c90cb03c220941a1804701e6031c09e81570dd247f4109875f0cfe19f435d90cb104a001c3b091fd01b2195422782b4818f00e4865834301e607840238825000e048408d80c7019e039c22988e9042247f40a181250ec219f433b918f23921ba42028352818f008c00380c683c3078472343539cf205fc651434b9c7605fc63b4343989a05fc6e8433981e6050c581875e866b455434f820e86170d1c87c91b506150c8e219815e8643163484843158b1a1f1217bc2f703320674623908319a10bde6e38c63035a420c67640a5814a0cb4958429397021042052d0e3066a0c54196832110c60d9c2c683c510da0f5c303854d014a111422a8339096a13ec2fe92250e4e1c8c37885a90c1e17542ee81a510ba0a4c17b8322867315cc2a6858d116a3cc43a586dd0dfa411c8d483d50b2a210c17988ab050217c46558840814b15341198313014a22d479887430c0e124c242882b208e210c4508339072212ac4f88c0505ed02962fe80a4867322d44508f3107221d0c4f88b9505ed0c562c6886309160c52052c54d09f602948f49224866b0cb41b38481066a218c2458485114a49f444c433586420cb419a888f0d7e438c446433586420d9c2c683c5089a0394793433195c622e2196c63f12c50c8e823884286430d9c4074315912e0ecc44c863f21c6226c35f8894861f40ec45841db91a6076c45f430d9fb206c4265425d84ba39842548e5e860b12a467a4303a3fe1d2a17fc339067a3c82082c3dd0aa1002e0058104853b002c14e4237801608da013c00b004d05d6005817485fb002c2bb42f980161f3217ac00b0f650bae00586b085d3002c3d742e380161a22170c00b0f310b7e005879685af002c37b42c780161e4215ec00b0f190a86005878884af002c3c1424180161e020cdc00b0e3d00be005802e80fb002c03e410f895a3b8a033c4ab05e9018e78384ad1cdd014607a861f0c0e06dc0af847c809b18fc8718a11009a282c507884f08962814303854b1022175c25186270e961d2431c86f114060f5c087404da46a282c5088a0f109e112c502404b85423942005c00b0c7e0142005c04b0016013403187ff09161f92031c73700160af43fe800b0e6e0af424587e080a3002c120880109161faa026c2c70c89012e00582c70ff2122c3ee400b83360b1c031805100960134033825708be002c8ad8aed0ed10ae687390448337014402682df08760634025819b1fa60ae40c682d685bf0634031804b009a019c0cd8fd308ba20740c6854685af127c3f584a110010b1e16384910f4d0b1e8f286410b4d0aee0cc8cec8573063423082b905750af615e87f700361f4a15ec44b0916213c3ec42bb891e) (ReplayFast.packedGroup 6 0x20e0be808321c60a24105c2a512ee083c4c141078a6e14a47ae8f7b0bce42648fb404f80ce09ac027830519e5032e871820a81070a2404182810596043a041c083042a063413086f51ff62442041c21504c2063408380cd019616fc0388082842b085414c82890a9623942eb86270606236214cc2c90512152c2ba800702be178c8628f950e961bf414c82b5110d085616682c90722001c159848500d9050e2ae8214827f04fc0a14069807a01a20d6c1af03590cb6233819a829f06340a740fd86c603f2068c18d01a10a26506848505110a0e91a82cf05050cae1ff825a85130cac51888e3065a28741978f8102da0a2491a90e31496175c14489fd13e628344c0874714850cbe3688a4e86570cac513432d8656289c197832d14610cbe2428a0c865b21ac47180b30de6056c93e923507220a24003805113e6260482d828f0a490cae2458a0c838f071c6d584ab1ab90c7e2558e9685e30bc40c682b107ce003c09d804085e731a42548c6a857f11a41314173812603e40b9817d1ff501a603482be840b3d1c0e686090f2a08120ffcf7b03fe0cfa16ac7850f420b643dc405580aa2ba41798a1f140628548048a1a85a70f7c310908f15da055422f8fd7023d0b464c3848d12f10afe01e88c084db09b408742bb8cd62c447af41a789e6382c0d38cf6856b13ec871888281db3f4480180ec803721dc439886910f61904434887b056a21d4871801b13e10ae618f846e8547297c023c04705960a8a023c04713060ae415f82bb11c90afe2a582bf11c90ae602388e509260ae215dc49314c5011e02382a3849a043a13ac2a31cad09364c1828d13ce09320fbc48b1451077607a825a82fb05f482340d9a1c640c447280d905a6122c16840d981b22414483801b11e50366225848b0c9a23e2043c0fb010e0364794417d83ee123c0be81f703ba120c46e417d82fa07dc302839104ea0aec16688e1109e401a15dc48f03ed09d624788e482fb07dc303844b04ea28cc1c8848f02f909d62258497141d07760fb839103b909b6050826c819b03347fd8fa483ef0b2c08786050c0e289415d827520e21d2c37e860703ee0b5427d801b0bd2264a16ac6410c0e289a0fbc2bb04ea19043038589047609e40fb871b144d0aee3038a2884eb181c16a401d91860072133c267090e09d20d6c1ad0575033611d80cc8273124c24a813882430d14273401d803a0482011c01d00450a4e00e829280a30074028431f803a1e7218ec01d146906fe00e81be8613007441c400f803a003a17fc01d13ed0bce00e866685e300744d242ef803a4a32176c01d20b90b6e00e8ab085ab007451542d3803a2422168c01d11f90b3600e88e68573007456642b7803a21ba15ac01d10f10ace00e88888563007423e42a5803a261214ec01d14210a6e00e8a54851b00745284289803a2932143c01d15a109d600e896684e3007416a426d803a27fa133c01d12ad099600e856c84af06bc621408786760cf4043425194ce122c537424781ae124c24a8a128463007423f42198e163fec02041b7803a4ac20c7c003031d043e0878943092224d2087c641127e24d410c810f090a24ea087c10f09164962087c01d1282152c1c889310c5a1d0c08789371f0224cc1aa86150462489c91e410f803a043c07a89410a960fa4860848b0e86496449c83cb090a24ec9468391036e056c498828f24e9086649a84931179043e003883c8097012c255810e842b134426b851505d9084e5c58cec8423119417c41b5836a0ada100c4f121aa08043ca42038c4a4ac20f8c1990949076e6f281991cb105760d784e8809f12b4027411f82d60a7208dc54b0571043607c82ae820f101c074c1b1033e33a205ac033027e440a059c01d0c89023607b8265219101fe04680b322ba080a027c4ab1a5500ae00e847f023611f200ec2d1003a001c196401d803a486c24a801d865a190c31a801d00560914027836700fe45cc8ee863f05a2001c032891a80ff007431f802b009e02841688007063a31b2015c01d048a013c1b380a1077200ac31a83c519623aac05a91dd00e601c459982ad0b6900ae03f804f07720074050824506ce0b4431a80e923ba471c0158b3281d332c436587c50db6146449e407f83b2013c1dc801d0142156c122863f06ce0b34108861d01d2041c2b185eb05e60dbc36f872d0b2215bc0f8807f05a2001a03fc07f02ee18d462c4107859a18fc00e824505a218d40038177020e000c03281da81d313d42808f8f15fa29e455f80e8820f245c57e401d85a2013c08683b90c7e0d9c1668211000e0b4c45f81070912256423b83d922de007428c847110a61b2c1c9410d8c7e0b4c4b24107800e25144a9892f117e113408681c102ba061425886830e01013e31f8a01063e041c16982d1009e001c7c08262820f21c408f82cd020e28da08fca1705a211e4003890123c21b02083c2d1000e047c1af84790422113444891e108d60f74083837306e1084631f833104220b4414d4211853e001c31f821115fe247a108c49514f5050e019864e80d7050c035420f803625fa102c257087107ce0138ba706ca00ba0f1d20f063e28da0f0c1e114762bbc3208a4083c32bbc520863f147e28f450490e3003628e20e3c4ad0952357a0d4c5970b3a05120cbcfe301ce065c065419388da2a4c60e41378956)))) (q (q (q (ReplayFast.packedGroup 6 0x63402e820f0c460b1409680b50e7e41048478071233e0c3415f822100cd022e164808a819b3284738408b80ba04d47ec812c80bb083c0db820f027204cc06b8113010a043c2ac82c9011604b4821874d0d0a0704311815d02b60b0c2bc81851e5e00c404f810b02920c0c06680ff016a03a409d873f211e017403b8339067a0cbc1048f6d190a013c5b88ff681ff035c07f80b482bb04cc013414f816a035a0a4cb01140104e6042813301ae052405a915d059204ec013812d041e06dc0cf81af057e310c0d581388293083c0a481b706fd0526099802702831cfc03891c28277009c096808501ae04ec820873f00e2467c8e1830c827704b406b80b522ba057409acf5900e23f0a099c2c9000e04b2089c113053504b64b0812d056621c2082cf7d020904b60db8865025a03d409981030e2a05e2099c1b710ca181c09680f50e2a068a096c0b30035049e185901e8247089c44241219bde0664735411385ba0a92081c1130206438c09084851406128c5054121890a0a72089d0e3142e040c226831d109e28ba081c103156e07dc0819235049a02144aa4103820648d41514103890628a2080c4ad1bd103ce6e28e5d084a030a077c1710a7d032e79b8c78818735540a78dc4814b39fc0c183ee80f308740da40658bae07a202bc5fb13f100ae02b838c80530634013c029004e0194158802b01de032c00d80f50082410482380a5024e1c2a032c0650082410406b80392106069a032c0cb003603d403c80410056040c077802701ae01942a881a7018604d415983150265030e7f1908304de179c1bd863d036d0196432801b02460ac2015c5c50b8e03bc065801b01ea009c06b806510ca06940c0808500560f4a032c0d700ca420c07780412082009c0808039018608c41c180b681df032c00d80f5008201e412d40d1867e065a065c20f005101e630f802984c6009e0138ba701ae0bc423740278082009c06b811300c9009e013836505ea006c15e80f501de032c29b85430c42035c1778523108a068c0db8387024210ec82080790f8600a4096820704f20342077c0410c420bd40ee801a81973f8c0524079804e0d9401790410a8604ec0998fbd05de01e4065801b0542021418440cb86be0d9407a82bd055e0f2414940b5840606b4668819d1b8d02760ed819f01dd025e04b91b88117063440389c8810b0b3c165801a80db131c2488190808301040dc80d680c3055c39f401b811603cc04e827102be01b40bb877d0036035c0ca846900c22ef406580c705ee036c0f88dc7008a355c02d8bbd048a396410e80b504c21fec10980848197027400d808b00c22ef40af80d700da03cc138824504fa034c0a0806f19da016c6ab80431cb2052410e80d52206390c13080cb036d05060ce8cc103063082030c15f01ae094c04e806d02ee006c045819508d2119c0798271241609f43be806101ae080c07f8237033e06c40db850d21c60394334824f008e183467c82990ace257412f863b06ee0502129c15f01ae067c03680c702be035c336808b013a05dc00d819508d203cc138877d035e084c6e9858f19763732109c1b721c63fec14c858912bd06567ec830d035e031c274408b80da057c07c88b325da3d64038807910a6432c079817701ae3e0415a81950952022a079c15f00da03cc7fd815f00da09c4182809d04fa1df47e7833106aa094c1a584c91ef20d5c8d940f381e6006c0af80d70382084a079c2b304e20c140af806d2416035c07f80c701e608dc1bc833d211e00f403342138406084a04ec15f00da420c11a809d01ae0bdc101c1ad033e06c466640a580ca035a036c0a500d9040606b908305e200e2052c01b02be035c0e080a5219620d2052c0d7038220d406b80a521060192052c0d700ca00e406b862105e22e9c7f1832b016d01b6036815f01ae124c503406d82be122406b401b80360acc0af80d7092a21c200dc2b70202057c06b801b092a01b4101854b0bc6219414880a502b6060480b40a59eea0bbc052847510fd080e080801b02be035c5ec8843246a2192036c101003621940af80d700da12545ec8843091248d4454406d82be035c244806c82bf001c432815f04e2006c4b1829105660a0c1018863090a219a101c6f302b649d435e874f219e0ada06cc3ad07621f447fb40d781ae0acc10182590b0a036212cc8e511b20964166420384060b32059c58d0165020e2c68082820f163408340558b1a015206cc58d01b10a2639c82888287050c14441a983520a22092c1250511065e0cb828886170c2c144438f9f560a22129c253051109562c68254825304a41444115822a0a2202bc0570511017e02f8288871b14d414441d18b1a07421c5d2f105110e1e3d68288870b1dcc144437f8bea0a22112c2250511088e111828886f7452414443798dda0a22110c22105110dd659e828886370c6c144437387360a221b7c58d12490db62c68a5686d7143c14441ab83560a221b4d19905110d76267828886af41341444355a54e0a221a9c58d1f0d05c60b8828882df05bc144434b899a0a221a2c58d0a3d0d0e2d08288867f167c144433d8b360a2219cc59705110cc62c18288865f160414443058ac20a22181c55f05110ad62c683ce8567190414442998b1a145a132c58d04c908562d18288841f190404140b3810602ca0bec24d124d) (ReplayFast.packedGroup 6 0x294a001c0032082063c06b4013890a0a1a006c0b30032006c07a8013004e06dc0dc804d21c60ecc0dd800d003e109c8c581570642039c03e834f00b20c1c522401fa1920aa40284013803603d400c81b70026022c01a801f237600ec871918b02ae0c841c4887d0412014430385d1008e03840618438808f21f404283890706438c40881bd2376006c07a8f81005248c426c834106da0d4c02e8061177a3654023828108c5018605885bd02c501760be82a504aa046a01dc0d7036e004c01a801f00c202d201ad0470c0e00d406b845b016900d682386050c0e21f403b8c08803f004c061804b009e06dc871820a802706dc0638085002608fc00f90e324d2061c025810f0502082a00fc0c701ae00ec0404013836e007c02683b3018206348238607002618142e285c70b12021400c800d018e024c30f863700360a7c02e879f1e8e0abc07c87a305560514041802d03fa0c9c06c80eb0096037412e81f9006a021c1a2832921e5021e01a808721e500d601a803118e5020e7a38b15040e00bc214847501e5017606380eb04c2006c14f890304f208e402e804b00ce097417288c71ead0176049801b03a2462c1a7832107060bf4825810c803f06dc8238607002617142e3808500320034063801b053e035c0b981c10076052c037866d01020744643809d043a043c142915106520dbc072400d8c3e45748b9800d0702007a02ac08522b9006606180190216154404291ea8033030c00c8083021615440db90e3037a462c0ab9175206249f408382330205006600c918b0aa100660858093010606cc2a883d3036e08fc02e90e308b2411c00c909500aa0dc2041c11301ae042c0db8083032a03e482092ed0169044e085908301ae06dc041823503cd042e0138003800606ea07fc61704a103ce5bf871104c903967b283832315006607c801909b2055c2a840e3852a090206cc3892315032e1fd8467056101ae210806a818703940db409f83920972040c0810241008e097813d067a0d0c00380f5053e063420d8041037a130c94a808523d6008c0f68273040218240b8816905622f5c5f2806b16d9008e1308041000e0a7c0c6836716d209e411c80c3013e233c158838302ce0b8407e8bf505ce0c4c011409f800e0a7c0c6810f0392027c0e2806b1885030e5b48261000e0a7c1ac838317ea02440618d67066a35d2061c007053e06340658b0d066a3752048c8611c95008e0118b6105161aac33d86cd025600ce6f68de705f6375a011c10f0392027c0e2806b0e5d008609680230042002c01d8007057208442978537036e0dcc02084331769008e010800b00762dfc46183e907fa008c13f8091036e351c13f816d003649a414f818d00762a1401984ad0186354c1be8dc2818708740798cef1ea23dba019cc19053e12b406184ad04c20eac06e80330159030e14f83331b9235645868e5a815b45447fb8e4a804700840b6801b053e002c5bf83fd07fe0fa40b3816b1186119c234803b0c420eac20d845508ae05d40db808523ba306406e8029150a008c13086eb00fa08340f282fd085e077c2568033015a454406140ad87620ccc1db8e4f1242251a019c4ad008a1e946e1849101b1008e14f81d503520d74642802300663e340e54033950a0eac06e8c19095a0eac15d850b22a100a6219843101fa0042011c41b095a39640618e4b0fae10cc0ef862e804300ec12340118c42119c08f400b807600cc00883ab06be035c01480210036009c23a81b70606088c0118015047a3ed400580b52106049434882ae80230044019802701ae116c10c80b4807b00a406b40118066035c23a8011005200ec01380d70c420eac00d803d01ae019c81481dd200a02d2008c0330076035c0148021004e119c23a80ad1f86031c03a9029002102b601380d7036e0dfc111823d1f6a02d2019c12d08ea0d7c01d86210756001c0b6803305de05ac0b381b7015a06a419c80e3044a0ba407f928b037a0b4c17140ff82de06cc3cf814d0d1a04947bd8301061e10ea071c62108ea00cc177803b036e0d7c1d580ad035205ac096800702da03fc177812d000e034407140ff803a02140ea40e381c6012a068c16b06be06cc064912b205204941718318815b00ec0db830308ea00cc17783ab042a0e2c19780d101fe06cc056843a81ff0eac02581b706060e2c071c04f0155034601d81b707560c0c1c5847500660bbc0b5812d000e0d7c81480c905a649a201bc25d15661be4179403381a204b4003829f08ea0eac025825d01c6022c01b803301f709840e440e985b60a6a019c47501a20eac12e80370116019c042816d025a001c1af83670076188416a80e9219200cc16380b7037618441574033875643240e3803308ea097401b804b043a038c096800706be18840b580c722ea0754027807103523fdc8cf802b01f503a61d580670ee20bfc315874d0d0a0b5412e804b043a038c003829f031a06e4261815b01d2071c0ea8033161a12b406681a9207e374a074c109095a061201bc165226a00da068c47507b9033624584911459022e0db803b85660ecc02640298592083c3d5841b031a00a407486232106022c16280b3010a017410780ff05ee0334068803a819b0afc0d4403b83b600ec06680dd025a019c87a832503e20cec6e3813f1aad03fe0c68141005103a605980850052)) (q (ReplayFast.packedGroup 6 0x634042800302b62dd405f835b0062124414d40318c2a0a5c31680650e9610dc91589f0805f000c0158469004e005400d801302d61884042800d03aa0882015c0270006004c0d98085002a47ac0068fd909960bac370826b0055009e00180130366005400d800902ce188400680f505520ab489a90c91f020b8c0b0833d0686009c02f87a306c6049a013c31b1afe102c1754015801a006c001801302d6059c31080f5053e15440258469002a06cc282804f004e0aa40548153014e00ae18d80aa804f097400683e10391005600d804b04ba08740338013031a021414f81bd22ba00540e38b0d02a2060c6e684a91b9d0056006808522ba037400d855101d60974025829f01f6000c009816b010a0bfc3b887d70c561d0c3a683cb0d0a00aa004c003002605ac042802f018e457400480150aa2019c17f87710fae18ac3a1874d07961a140198027005700c403880c8804f0034025825d043a02143eb80030aa211a4009816b0c42063400d829f038e075458681a902a200ac0134033810a00bc00180c70026002400a806705fe003400d85510ee218ac3a686850e860f2c025825d043a1f5c16a846922ba0374075816b0c42063414f926900e200c40e381d5014a2c340d4803703060542018c0030026059c042815b021204740c48475004f02840134015810a00bc00180c7047e0026006838f00120052017c01b002609dc0188295005e06f4055800d010a000c8f5819300360d0c009827702d6188407a815b007e11a411081d503a6042489a90c9015211d40b0880504da16943a1874d07961a1401381850142070c25587d71e16345c7608ed101120352018c00d00260bac001802f08d205ac310808504860882017c04b009e09dc055402793da009c4118974804f000c0ad9027021d009601282d925cd00962fd857d1f221d543248fd109220a7200fc2ff0ab2000c0ad8987088627e411685568017000c009915d001a3e0408a800b01a20c9407f80cd05a20b64509401d847e000a00bc00d000e0acc0098017088a078c00e83171f02117c1ee903b0045007600382c9001a0acc0098003018e2a140f1833104c20a7c06e801d04f208e417580210e0607240fa401d800e0b2400682b30006031c0f18261021e09cc11180191ed20d5c7a34019801a037400180070566004c0b3818d150a0a7c15785d1052a0b7c0108b7f0e06028c1f481c902020df46c6401781ea000c049800d00ea01ec1a4834d06a20e14064838f03da0dac10d8016800f001c00d820f0025005600682b300260304198826104f208ac2a1823922ba052c00682b30026001c14f818d0006024c0f1816705c20bac196801501ba027c0254015a2ba043c0ac800d053e000c04983430bde0f1c03e8f8105ae0e0c11481e103b20bb400a8091015e02ec125860d0519005660c800d16d2052c00c8b610a4e07bc255850b01590026001823b002a024c07c817b04720bac01780c1031a1e7c2a1826100360a7c8ae80eb055a002400e801f09560c7c19a8eb4803f38fc19a8e2e803b04dc725400985ce000c06580eb001a002400e8b6104ba0a2c1a181bf0bde0f1c355880506ce1b3401980451fee07bc77783f31d790076075800d0033072406f80db188601ac6354013807a000c00980f925da41040a74013807a035c00980b52106006c14f800d150a02740e0866d043a0064130801d0392036c12b401d801a035c33680b5210601bc17b805b1b8e036c02280ac8033004c00180d7016a027401e8093038219b410e8069018a355c02d8dc7019e123c09f4013800600f484780c71f6a026c04c803d00061df40068379044201a4033400f8006051c8ee4003810a000c8ae81bb004d000e0018039004e001c07a80130376039c007823116fe0f641e38317068e1052007c00d00260cf4159800f02e2078a009c00d000600e401380070566109c05b80f100421fb4158823100820ff4191813101c60492007c00d004e001c16482b3010a150c00181bb012a075411c819b03c5000e01381bb00aa003c00c8109002618ac3a686850316000c00e8013003e021400382ad1ca638e4124810e803f000c00e8019000e004c04282ad01ea007c01281b909ea183405484d50c5e38c44058e5a804b12a4228844f001a001c15689e9010a0aa415982c901ea0a7c00f81b901b64324012834300ce028c71b82690fad009606d8031174a38f40b0824922663a0a009c00700060074009817f001a03d400182ad010a12b42558e151c46383c0df834304920dd470e880b1c55004e0038019000600740dd800d05660ab415481b9226a43240a980f70152078c40280070372003407a86211e6607cc01a81610a86075c13080c103fa01f41948025003d003e003801903760034001801d01ea003c13080c1037244d4864815301ee0ab415480850152457440280130c423e0479981f302c2150c0eb81fd00fa0ca400f826d007600962558025009232a201dcc6105e631ac1a1860d18dd009600680df0956070c7fb87b1042e05fc63a401f801a012c46283430ad612ac0124013801a0acc18e920f0025003e0dd8003000e0b2400682b3001e007400f8117081600d489582ff010a099c156805309560b0201acf3303e602f41718097025201d4039851d070d007e00682b301d1003e00780e8803300341598a0f0922) (ReplayFast.packedGroup 4 0xa5400683390c4203d411c838f063642e411281a902463d1c8ae81ed0a3a050c08c8110800b00041a8800d0006004c0f1816b0c42006c0428469118606a40ea8005001305545da81a1005100160de915d002d00060f1801b0012000c00981670c42021407a800d002a00040de879f000a0ab419e8343044205c407787a306c60c2c80f811c800b00540098001037a0024006801b010a1e7c00280030026059c31082af003a08840e6827a800b18842e385d105f20882000c027000a0004157801a800b000c009800d0056005400d800902d6059c04280f506d608141c1853f22e9000600680150686009c0098003036600bc18d833104c200ac233808523d6034c00d8009031a03d414f85c7054e0004018800522ea01dc0f684ef01721054019806d049d00ce019821f181d00ce009818d001a0a2c3538665019a02fa002c01b053e00340428003002a47ac00981b3004e0d0c0c682a7000200c41f0802b08ce11a4017831b05c217bc173837904560cc413080d300121dac1718f6b10964a440ff808f041a0f1c1b3828b000a1aac6ca8c950d9a0cdc17d8ff7008633ea018c0d3012202ec13a8671008607ea002c00d003603d41538369051e0f84069829f05161aac018824f0a1a01e4227844d0c1a00146914031801a0a2c35386650026))) (q (q (ReplayFast.packedGroup 3 0x8ba005c00d0002078c0028387002a000c46183850c42021400583310512003c00b400b801a00040f18013003600141c380150042000c461846702d6059c3108445010a03d400582e1002210c42178fc701721e540ef915d071a0d74192810f003207843b882ff004a03b4524401181fa4a540d0400b801a00040f18013003600141c380150042000c4618445010a03d4016829500220abc2f28aed0c2207ac192810f001607843b882ff0b4a1764076874b003e27ec4f8897f0aa6282a00ac735020900160f18001088a006c00980850006056c27a8351000a0bac03180150ee20bfc3eb85d7115a16b41b08056802b) (ReplayFast.packedGroup 2 0x78c002801300163e04007c3170379002e0018001118600141a68013088a40ec1ee845f16fe003401140058006004c0f181670002006c0c68085001a0a7c0028387002a230c010800b1a8e0f74542807f07fa03743818c19001e00440c18e5f1ede0c42008cc8f136e3122007cdaf1b1a34e46cf821f008a)) (q (ReplayFast.packedGroup 1 0x141a6800305d60a5400482af039e07ac19e86e501de117a004c2eb052a188407a8b73011a47840074003800200141a681e30026006c00180090002) (ReplayFast.packedGroup 0 0x96800705920034159801b01ea0034009800103c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24946 : (runProg 6 (evenMask 217) (s24946,get4 s24946 0) p24946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h27 h46 h47 h48 h64 h78 h91 h94 h96 h103 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5453 u27 27) u91 91),Z956,Z956⟩,⟨Z2175,(R Z6638 u46 46),Z2175,Z2175⟩,⟨(R u57 Z3010 57),(R (R Z7295 u80 80) u88 88),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4851 u78 78) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z5655 u103 103),Z1186,Z1186⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z6818 u88 88) u92 92),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3451,(R (R Z7470 u46 46) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z427 65),Z5020,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1744,(R Z5832 u124 124),Z1744,Z1744⟩,⟨Z2677,Z6964,Z2677,Z2677⟩,⟨Z3759,(R (R Z7772 u46 46) u95 95),Z3759,Z3759⟩⟩,⟨⟨Z657,(R (R Z5218 u27 27) u91 91),Z657,Z657⟩,⟨Z1959,(R Z6298 u80 80),Z1959,Z1959⟩,⟨(R u117 Z2833 117),(R (R Z7107 u88 88) u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z5471 u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z2196 47),(R Z6722 u95 95),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7379 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z248,(R Z4878 u78 78),Z248,Z248⟩,⟨Z1302,(R Z5709 u103 103),Z1302,Z1302⟩,⟨(R u47 Z2419 47),Z6857,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3505,(R Z7520 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z5058 u27 27) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2718 u124 124),(R Z7012 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3823,Z7821,Z3823,Z3823⟩⟩,⟨⟨Z716,Z5275,Z716,Z716⟩,⟨(R u47 Z1982 47),(R (R Z6336 u46 46) u80 80),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 Z2902 128),Z7150,(R u128 Z2902 128),(R u128 Z2902 128)⟩,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4763 u78 78),Z88,Z88⟩,⟨(R u117 Z1069 117),(R (R Z5498 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2240 u111 111),Z6746,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R (R Z7412 u80 80) u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z315,(R (R Z4922 u27 27) u91 91),Z315,Z315⟩,⟨(R Z1472 u30 30),(R (R Z5744 u103 103) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,(R Z6892 u95 95),Z2576,Z2576⟩,⟨Z3596,(R Z7600 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5100 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1851 68),Z6082,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),Z7055,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3868⟩,⟨⟨(R u48 Z762 48),(R (R Z5322 u27 27) u91 91),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z2068,Z6430,Z2068,Z2068⟩,⟨(R u121 Z2935 121),(R Z7189 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R Z5538 u103 103),Z1129,Z1129⟩,⟨Z2295,(R (R Z6782 u80 80) u92 92),Z2295,Z2295⟩,⟨Z3376,(R (R Z7439 u80 80) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4961 u27 27) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5777,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2637,(R Z6928 u46 46),Z2637,Z2637⟩,⟨Z3684,(R (R Z7669 u46 46) u88 88),Z3684,Z3684⟩⟩,⟨⟨Z609,Z5181,Z609,Z609⟩,⟨(R u117 Z1907 117),(R Z6176 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2783 117),(R (R Z7078 u46 46) u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R (R Z4061 u27 27) u91 91)⟩,⟨⟨Z888,Z5388,Z888,Z888⟩,⟨(R u121 Z2123 121),(R Z6514 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R (R Z7229 u88 88) u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4544 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4678,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R (R (R Z5458 u27 27) u91 91) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2179,Z6656,Z2179,Z2179⟩,⟨(R u121 Z3039 121),(R Z7302 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4857 u78 78) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1205,(R Z5661 u103 103),Z1205,Z1205⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z6824 u88 88),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3469,(R Z7477 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z440,Z5027,Z440,Z440⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨Z2681,(R (R Z6973 u88 88) u95 95),Z2681,Z2681⟩,⟨Z3775,(R (R Z7787 u46 46) u95 95),Z3775,Z3775⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5233,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1964,(R (R Z6314 u80 80) u95 95),Z1964,Z1964⟩,⟨(R u117 Z2847 117),(R (R Z7114 u46 46) u88 88),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4734 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5478 u27 27) u91 91) u124 124),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2213,(R Z6727 u46 46),Z2213,Z2213⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7388 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z254,(R Z4882 u78 78),Z254,Z254⟩,⟨(R u94 Z1320 94),(R Z5716 u103 103),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6864,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3546,Z7552,Z3546,Z3546⟩⟩,⟨⟨(R Z517 u27 27),Z5071,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1818,(R Z5984 u88 88),Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z7020,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3829,Z7835,Z3829,Z3829⟩⟩,⟨⟨(R u47 Z721 47),Z5291,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z2000,(R Z6358 u92 92),Z2000,Z2000⟩,⟨(R u57 Z2920 57),Z7156,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4776 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5502 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2245,Z6758,Z2245,Z2245⟩,⟨Z3331,(R Z7421 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4937 u27 27) u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5748 u103 103),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2601,Z6899,Z2601,Z2601⟩,⟨Z3611,(R (R Z7638 u88 88) u92 92),Z3611,Z3611⟩⟩,⟨⟨(R u4 Z560 4),(R Z5135 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1859 68),(R Z6112 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),Z7062,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3876⟩,⟨⟨Z811,(R (R Z5326 u27 27) u91 91),Z811,Z811⟩,⟨(R Z2079 u103 103),(R Z6462 u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2939 121),(R Z7194 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4498⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1135,(R Z5548 u124 124),Z1135,Z1135⟩,⟨Z2330,(R Z6787 u80 80),Z2330,Z2330⟩,⟨Z3386,(R (R Z7454 u80 80) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4965 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u1 Z1663 1),(R Z5783 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R (R Z6934 u80 80) u88 88),Z2648,Z2648⟩,⟨Z3710,(R (R Z7678 u46 46) u88 88),Z3710,Z3710⟩⟩,⟨⟨Z639,(R (R Z5193 u27 27) u91 91),Z639,Z639⟩,⟨Z1931,Z6214,Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R Z7084 u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4108⟩,⟨⟨Z897,Z5404,Z897,Z897⟩,⟨Z2136,(R Z6570 u95 95),Z2136,Z2136⟩,⟨(R u57 Z2956 57),(R Z7242 u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4551 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5462 u27 27) u91 91) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2184,(R Z6674 u46 46),Z2184,Z2184⟩,⟨(R Z3074 u64 64),(R Z7316 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4867 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5693,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z6834 u92 92),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3488,(R Z7490 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z462,Z5042,Z462,Z462⟩,⟨Z1763,(R Z5861 u124 124),Z1763,Z1763⟩,⟨Z2696,(R Z6985 u92 92),Z2696,Z2696⟩,⟨Z3784,(R Z7799 u46 46),Z3784,Z3784⟩⟩,⟨⟨Z707,(R Z5258 u103 103),Z707,Z707⟩,⟨Z1969,(R Z6322 u80 80),Z1969,Z1969⟩,⟨(R Z2880 u64 64),(R (R Z7124 u46 46) u92 92),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4743 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5484 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2224,(R Z6736 u88 88),Z2224,Z2224⟩,⟨(R u128 (R u94 Z3197 94) 128),(R (R Z7400 u80 80) u92 92),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4894 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1409,(R Z5723 u103 103),Z1409,Z1409⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6870 u46 46),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3570,(R (R Z7567 u88 88) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z532,(R (R Z5088 u27 27) u91 91),Z532,Z532⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R Z7032 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3837⟩,⟨⟨(R u47 Z725 47),Z5301,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u48 Z2035 48),Z6379,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2927 57),(R Z7163 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4358 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4782 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u94 Z1107 94),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u48 Z2261 48),(R Z6767 u88 88),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3352,(R (R Z7428 u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z335 4),(R Z4949 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5752 u103 103),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2608,(R Z6908 u95 95),Z2608,Z2608⟩,⟨Z3635,(R (R Z7655 u88 88) u95 95),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z566 4),(R Z5147 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1864 68),(R Z6134 u95 95),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z7069 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3880⟩,⟨⟨(R u65 Z845 65),(R Z5368 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2083,(R Z6472 u88 88),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R (R Z7198 u46 46) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4511⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,Z5564,Z1146,Z1146⟩,⟨Z2346,Z6798,Z2346,Z2346⟩,⟨Z3417,(R (R Z7459 u80 80) u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z392 1),(R Z4999 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,(R Z5787 u124 124),Z1706,Z1706⟩,⟨Z2661,(R Z6939 u80 80),Z2661,Z2661⟩,⟨Z3732,(R (R (R Z7701 u46 46) u92 92) u95 95),Z3732,Z3732⟩⟩,⟨⟨Z645,Z5206,Z645,Z645⟩,⟨(R Z1948 u46 46),Z6238,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7091 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4134⟩,⟨⟨Z914,(R (R Z5426 u27 27) u91 91),Z914,Z914⟩,⟨(R Z2161 u46 46),Z6602,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2980 121),(R Z7263 u95 95),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4701,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z5467 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2188,(R Z6716 u80 80),Z2188,Z2188⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7349 u46 46) u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4873 u78 78) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),Z5701,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2414 47),(R Z6851 u95 95),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3496,(R (R Z7508 u46 46) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z482,(R Z5048 u124 124),Z482,Z482⟩,⟨Z1788,(R Z5867 u124 124),Z1788,Z1788⟩,⟨(R Z2714 u124 124),(R (R Z7005 u46 46) u95 95),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3801,Z7810,Z3801,Z3801⟩⟩,⟨⟨(R u47 Z712 47),(R Z5264 u103 103),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1973,(R Z6328 u80 80),Z1973,Z1973⟩,⟨Z2891,(R (R Z7141 u46 46) u95 95),Z2891,Z2891⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4749 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5494 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2236 u111 111),Z6741,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7406 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z302,(R (R Z4902 u78 78) u124 124),Z302,Z302⟩,⟨Z1447,(R Z5730 u103 103),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6887,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3585,(R Z7576 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5093 u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1836 4),Z6046,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z7047,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3859⟩,⟨⟨(R (R (R Z754 u80 80) u95 95) u111 111),(R Z5310 u124 124),(R (R (R Z754 u80 80) u95 95) u111 111),(R (R (R Z754 u80 80) u95 95) u111 111)⟩,⟨(R u48 Z2044 48),Z6394,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2931 121),(R Z7179 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4795 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u94 Z1120 94),Z5528,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6775 u46 46),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3359,(R (R (R Z7435 u80 80) u92 92) u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4955 u27 27) u91 91) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1568,(R Z5765 u124 124),Z1568,Z1568⟩,⟨Z2613,(R Z6913 u46 46),Z2613,Z2613⟩,⟨Z3647,(R Z7662 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5171,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u53 Z1885 53),Z6148,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z7074 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3984 u78 78)⟩,⟨⟨Z864,Z5384,Z864,Z864⟩,⟨(R u121 Z2115 121),(R Z6486 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2948 57),(R Z7216 u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4824 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5576,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2382,(R Z6806 u88 88),Z2382,Z2382⟩,⟨Z3424,(R (R Z7464 u46 46) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R Z5008 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,(R Z5815 u124 124),Z1734,Z1734⟩,⟨Z2668,(R Z6944 u80 80),Z2668,Z2668⟩,⟨Z3741,(R (R Z7719 u46 46) u92 92),Z3741,Z3741⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5213 u27 27) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1952,Z6274,Z1952,Z1952⟩,⟨(R u53 Z2818 53),(R Z7098 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4169⟩,⟨⟨(R Z938 u27 27),(R (R Z5430 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2166,(R Z6614 u46 46),Z2166,Z2166⟩,⟨Z2999,(R Z7274 u46 46),Z2999,Z2999⟩,Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4629,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R (R (R Z5454 u27 27) u91 91) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2176,Z6646,Z2176,Z2176⟩,⟨(R u57 Z3013 57),(R (R Z7296 u80 80) u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4854 u78 78) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1189,(R Z5657 u103 103),Z1189,Z1189⟩,⟨(R u48 (R u47 Z2402 47) 48),(R (R Z6820 u88 88) u95 95),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3452,(R Z7472 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z428 65),Z5021,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,(R Z5836 u124 124),Z1746,Z1746⟩,⟨Z2678,Z6965,Z2678,Z2678⟩,⟨Z3762,(R (R Z7778 u46 46) u95 95),Z3762,Z3762⟩⟩,⟨⟨Z663,(R (R (R Z5219 u27 27) u91 91) u124 124),Z663,Z663⟩,⟨Z1961,(R (R Z6302 u80 80) u88 88),Z1961,Z1961⟩,⟨(R u117 Z2836 117),(R (R Z7109 u88 88) u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4722 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z5472 u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7383,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z249,(R Z4879 u78 78),Z249,Z249⟩,⟨Z1308,(R Z5712 u103 103),Z1308,Z1308⟩,⟨(R u47 Z2420 47),(R Z6859 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3531,(R Z7533 u95 95),Z3531,Z3531⟩⟩,⟨⟨Z493,Z5061,Z493,Z493⟩,⟨Z1815,(R Z5970 u80 80),Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7014,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3826,Z7825,Z3826,Z3826⟩⟩,⟨⟨Z717,Z5283,Z717,Z717⟩,⟨(R u47 Z1985 47),(R Z6342 u80 80),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R Z2908 u88 88),Z7152,(R Z2908 u88 88),(R Z2908 u88 88)⟩,(R (R (R Z4326 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R (R Z5499 u27 27) u91 91),Z1070,Z1070⟩,⟨(R Z2241 u111 111),(R Z6749 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7414 u80 80) u95 95),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z321,(R Z4926 u103 103),Z321,Z321⟩,⟨(R u94 Z1479 94),(R Z5745 u103 103),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2581,Z6895,Z2581,Z2581⟩,⟨Z3606,(R (R Z7601 u46 46) u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5101 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1853 68),(R Z6086 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z7056 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3873⟩,⟨⟨(R u48 Z771 48),(R (R Z5323 u27 27) u91 91),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z2072,(R Z6434 u46 46),Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R (R Z7190 u80 80) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4474⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,(R (R Z5539 u103 103) u124 124),Z1130,Z1130⟩,⟨(R Z2320 u46 46),(R (R Z6784 u80 80) u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,(R (R (R Z7440 u46 46) u80 80) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4962 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1577 u32 32),(R Z5780 u124 124),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2645,Z6930,Z2645,Z2645⟩,⟨Z3691,(R Z7673 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z615,Z5182,Z615,Z615⟩,⟨(R u117 Z1914 117),Z6182,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z7080 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4080 u103 103)⟩,⟨⟨Z890,Z5393,Z890,Z890⟩,⟨(R u121 Z2125 121),(R (R Z6518 u46 46) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z7232 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4546 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4682 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5459 u27 27) u91 91) u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2180,(R Z6658 u46 46),Z2180,Z2180⟩,⟨Z3060,(R (R Z7303 u46 46) u80 80),Z3060,Z3060⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4858 u78 78) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),(R Z5662 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 (R u47 Z2406 47) 48),(R (R Z6825 u46 46) u88 88),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3470,(R (R Z7479 u46 46) u80 80),Z3470,Z3470⟩⟩,⟨⟨Z452,Z5028,Z452,Z452⟩,⟨Z1760,Z5858,Z1760,Z1760⟩,⟨Z2683,(R Z6976 u88 88),Z2683,Z2683⟩,⟨Z3776,(R Z7789 u95 95),Z3776,Z3776⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5247 u103 103),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1965,(R (R Z6316 u80 80) u95 95),Z1965,Z1965⟩,⟨(R Z2857 u103 103),(R Z7116 u88 88),(R Z2857 u103 103),(R Z2857 u103 103)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5479 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2217,(R Z6733 u80 80),Z2217,Z2217⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7390,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z264,(R Z4889 u78 78),Z264,Z264⟩,⟨Z1322,(R Z5717 u103 103),Z1322,Z1322⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z6865 u46 46),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3547,(R Z7553 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R Z518 u27 27),(R Z5077 u103 103),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u4 Z1822 4),(R Z5994 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z7022,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3830,(R Z7838 u46 46),Z3830,Z3830⟩⟩,⟨⟨Z722,Z5298,Z722,Z722⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z7158,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4779 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5503 u27 27) u91 91) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2248 48),Z6759,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z332 u103 103),Z4940,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5749 u103 103),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2602,Z6901,Z2602,Z2602⟩,⟨Z3613,(R (R (R Z7639 u46 46) u88 88) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z561 4),(R Z5142 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1860 68),(R Z6122 u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7064 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3877⟩,⟨⟨(R u1 Z814 1),(R Z5352 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6469 u88 88),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2941 121),(R Z7195 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1137,Z5549,Z1137,Z1137⟩,⟨(R Z2342 u111 111),(R Z6788 u80 80),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3388,(R (R Z7455 u80 80) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4977,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u65 Z1689 65),Z5784,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6935 u80 80) u92 92),Z2649,Z2649⟩,⟨Z3713,(R Z7680 u88 88),Z3713,Z3713⟩⟩,⟨⟨Z640,(R Z5197 u103 103),Z640,Z640⟩,⟨Z1937,(R Z6218 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2789 117),(R Z7086 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4120⟩,⟨⟨Z899,(R Z5405 u124 124),Z899,Z899⟩,⟨Z2151,(R Z6578 u95 95),Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z7243 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4552 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5463 u27 27) u91 91) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2185,Z6682,Z2185,Z2185⟩,⟨(R Z3078 u64 64),(R (R Z7332 u88 88) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4868 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R Z5695 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R (R Z6835 u46 46) u92 92),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3489,(R (R Z7501 u88 88) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z464,(R Z5044 u124 124),Z464,Z464⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2699,(R Z6986 u92 92),Z2699,Z2699⟩,⟨Z3786,Z7801,Z3786,Z3786⟩⟩,⟨⟨(R u47 Z709 47),(R Z5259 u103 103),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1970,(R Z6324 u80 80),Z1970,Z1970⟩,⟨(R Z2881 u64 64),(R Z7126 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4238⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4745 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5485 u27 27) u91 91) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2225,(R Z6737 u92 92),Z2225,Z2225⟩,⟨(R u128 (R u94 Z3199 94) 128),(R (R Z7402 u80 80) u95 95),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4895 u78 78) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5724 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6872,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,(R Z7572 u88 88),Z3581,Z3581⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5090 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1831 4),(R Z6014 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z7038 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3840⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨(R u48 Z2038 48),Z6380,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2928 57),(R Z7168 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4783 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1108,Z1108⟩,⟨Z2266,(R Z6768 u92 92),Z2266,Z2266⟩,⟨Z3353,(R (R Z7429 u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z339 4),Z4951,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5757,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2609,Z6910,Z2609,Z2609⟩,⟨Z3641,(R (R (R Z7656 u46 46) u88 88) u95 95),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z574 68),Z5156,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z7070 u80 80) u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5369 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z6474 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R Z7200 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4815 u78 78) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1167,Z5565,Z1167,Z1167⟩,⟨(R Z2347 u111 111),Z6800,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3418,(R Z7461 u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z398 1),(R Z5003 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,Z5795,Z1712,Z1712⟩,⟨Z2665,(R Z6940 u80 80),Z2665,Z2665⟩,⟨Z3733,(R Z7706 u92 92),Z3733,Z3733⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5208 u27 27) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1949 u46 46),(R Z6246 u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2809 53),Z7093,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4142⟩,⟨⟨Z915,(R (R Z5427 u27 27) u91 91),Z915,Z915⟩,⟨(R Z2162 u46 46),Z6606,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2981 121),Z7265,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4705,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5468 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7366 u46 46) u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4874 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z5703,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2415 47),(R (R Z6852 u46 46) u95 95),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3498,(R Z7510 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z487 u78 78),Z5053,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1789,(R Z5869 u124 124),Z1789,Z1789⟩,⟨Z2715,(R Z7007 u95 95),Z2715,Z2715⟩,⟨Z3803,(R Z7813 u46 46),Z3803,Z3803⟩⟩,⟨⟨Z713,(R (R Z5265 u103 103) u124 124),Z713,Z713⟩,⟨Z1974,(R Z6330 u80 80),Z1974,Z1974⟩,⟨(R u128 Z2893 128),(R Z7143 u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4750 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5495 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2237 u111 111),Z6742,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u128 Z3242 128),(R (R Z7407 u46 46) u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z303,Z4905,Z303,Z303⟩,⟨(R Z1469 u30 30),(R Z5731 u103 103),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6888,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,(R Z7582 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5094 u27 27) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1837 4),(R Z6054 u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z7048,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3860⟩,⟨⟨(R (R (R Z755 u80 80) u95 95) u111 111),(R (R (R Z5316 u27 27) u91 91) u103 103),(R (R (R Z755 u80 80) u95 95) u111 111),(R (R (R Z755 u80 80) u95 95) u111 111)⟩,⟨(R u48 Z2047 48),(R Z6402 u88 88),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2932 121),Z7182,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4406⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4796 u78 78) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1121,Z5530,Z1121,Z1121⟩,⟨(R (R Z2291 u112 112) u124 124),Z6777,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3372,(R (R Z7436 u80 80) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4957 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1569,Z5766,Z1569,Z1569⟩,⟨Z2623,(R Z6917 u80 80),Z2623,Z2623⟩,⟨Z3651,(R (R Z7663 u46 46) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z599,Z5178,Z599,Z599⟩,⟨(R u53 Z1887 53),(R Z6154 u46 46),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2763 53),(R Z7075 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4029 u78 78)⟩,⟨⟨Z882,Z5385,Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z6502 u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2949 57),Z7220,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4538 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4825 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1178 u88 88),(R Z5585 u124 124),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2391,(R Z6809 u95 95),Z2391,Z2391⟩,⟨Z3425,(R Z7466 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5009 u103 103) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,Z5823,Z1735,Z1735⟩,⟨Z2671,(R Z6950 u95 95),Z2671,Z2671⟩,⟨Z3754,(R Z7721 u92 92),Z3754,Z3754⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5214 u27 27) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1954,(R Z6278 u46 46),Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z7101,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4174⟩,⟨⟨Z940,(R (R Z5449 u27 27) u91 91),Z940,Z940⟩,⟨Z2169,Z6622,Z2169,Z2169⟩,⟨(R u57 Z3000 57),(R Z7279 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4610 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4634,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R (R (R Z5455 u27 27) u91 91) u103 103),Z966,Z966⟩,⟨Z2177,Z6653,Z2177,Z2177⟩,⟨(R u121 Z3036 121),(R (R Z7298 u80 80) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4855 u78 78) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1198,(R Z5658 u103 103),Z1198,Z1198⟩,⟨(R u48 (R u47 Z2403 47) 48),(R Z6821 u88 88),(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3456,(R Z7474 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z430 65),Z5024,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1749,(R Z5854 u124 124),Z1749,Z1749⟩,⟨Z2679,Z6966,Z2679,Z2679⟩,⟨Z3763,(R Z7782 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5220 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1962,(R (R Z6304 u80 80) u88 88),Z1962,Z1962⟩,⟨(R u117 Z2843 117),(R Z7112 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4726 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R Z5476 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z2207 47),Z6724,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3158,(R Z7384 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z250,(R (R Z4880 u78 78) u124 124),Z250,Z250⟩,⟨(R Z1313 u30 30),(R (R Z5714 u103 103) u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u47 Z2421 47),Z6861,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3534,(R Z7534 u95 95),Z3534,Z3534⟩⟩,⟨⟨(R Z514 u27 27),Z5068,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1816 u103 103),Z5974,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2732 53),Z7017,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3827,(R Z7828 u46 46),Z3827,Z3827⟩⟩,⟨⟨(R u47 Z718 47),Z5288,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u47 Z1986 47),(R Z6344 u80 80),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2916 57),Z7153,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4327 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4773 u78 78) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1076,Z1076⟩,⟨Z2242,(R Z6752 u88 88),Z2242,Z2242⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),(R Z7417 u80 80),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨Z328,Z4935,Z328,Z328⟩,⟨(R u94 Z1481 94),(R Z5746 u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2582,Z6896,Z2582,Z2582⟩,⟨Z3609,(R Z7619 u46 46),Z3609,Z3609⟩⟩,⟨⟨(R u4 Z555 4),Z5114,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),Z6106,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7057 u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3874⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6442,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R (R Z7191 u80 80) u92 92),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4490⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1132,(R Z5540 u103 103),Z1132,Z1132⟩,⟨Z2326,(R Z6785 u80 80),Z2326,Z2326⟩,⟨Z3382,(R (R Z7442 u80 80) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5781,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2646,(R Z6932 u80 80),Z2646,Z2646⟩,⟨Z3692,(R (R Z7674 u46 46) u88 88),Z3692,Z3692⟩⟩,⟨⟨Z637,Z5189,Z637,Z637⟩,⟨(R u117 Z1917 117),Z6206,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),Z7082,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4088⟩,⟨⟨Z892,(R Z5394 u124 124),Z892,Z892⟩,⟨(R u121 Z2126 121),(R (R Z6520 u46 46) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R (R Z7239 u92 92) u95 95),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4548 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4683 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5460 u27 27) u91 91) u103 103),Z970,Z970⟩,⟨Z2181,(R Z6660 u46 46),Z2181,Z2181⟩,⟨Z3072,(R Z7305 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z206 65),(R Z4863 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),Z5676,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 (R u47 Z2407 47) 48),(R Z6827 u88 88),(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,⟨Z3471,(R Z7481 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z459,Z5034,Z459,Z459⟩,⟨Z1761,Z5859,Z1761,Z1761⟩,⟨Z2684,(R (R Z6978 u46 46) u88 88),Z2684,Z2684⟩,⟨Z3778,(R (R Z7792 u46 46) u95 95),Z3778,Z3778⟩⟩,⟨⟨Z705,Z5254,Z705,Z705⟩,⟨Z1966,(R Z6318 u80 80),Z1966,Z1966⟩,⟨Z2859,(R Z7122 u92 92),Z2859,Z2859⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4740 u78 78) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z5480 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2219,Z6734,Z2219,Z2219⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7393 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z270,(R Z4890 u78 78),Z270,Z270⟩,⟨(R u94 Z1331 94),(R Z5721 u103 103),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6867,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3548,Z7555,Z3548,Z3548⟩⟩,⟨⟨Z523,Z5080,Z523,Z523⟩,⟨(R u4 Z1825 4),Z5998,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),(R Z7023 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3831⟩,⟨⟨(R u47 Z723 47),Z5299,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u48 Z2032 48),Z6377,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2922 57),(R Z7159 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4780 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z5504 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2254 48),(R Z6760 u46 46),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,(R (R (R Z7425 u80 80) u88 88) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z333 u103 103),(R Z4941 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5750 u103 103) u124 124),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2606,(R Z6902 u80 80),Z2606,Z2606⟩,⟨Z3620,(R (R Z7641 u88 88) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5145 u103 103) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1862 68),(R Z6124 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z7066,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3878⟩,⟨⟨(R u65 Z840 65),Z5359,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6470 u88 88),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2942 121),(R Z7196 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4506⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1138,Z5557,Z1138,Z1138⟩,⟨(R Z2344 u111 111),(R (R Z6789 u46 46) u80 80),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3412,(R (R Z7456 u80 80) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z387,Z4978,Z387,Z387⟩,⟨(R u65 Z1692 65),Z5785,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z6937 u80 80) u95 95),Z2658,Z2658⟩,⟨Z3719,(R (R Z7699 u92 92) u95 95),Z3719,Z3719⟩⟩,⟨⟨Z641,Z5203,Z641,Z641⟩,⟨(R Z1945 u46 46),(R Z6220 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2805,Z7087,Z2805,Z2805⟩,Z4122⟩,⟨⟨Z911,(R (R Z5419 u27 27) u91 91),Z911,Z911⟩,⟨(R Z2157 u46 46),(R Z6582 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2978 121),(R Z7246 u92 92),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5464 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2186,(R Z6694 u46 46),Z2186,Z2186⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7338 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4871 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z5696,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 (R u47 Z2411 47) 48),(R Z6848 u95 95),(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,⟨Z3491,(R Z7506 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z466,Z5045,Z466,Z466⟩,⟨Z1782,Z5865,Z1782,Z1782⟩,⟨Z2704,(R Z7003 u95 95),Z2704,Z2704⟩,⟨Z3787,Z7803,Z3787,Z3787⟩⟩,⟨⟨Z710,(R Z5260 u103 103),Z710,Z710⟩,⟨Z1971,(R Z6325 u80 80),Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z7137 u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4746 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5486 u27 27) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2230,(R Z6739 u95 95),Z2230,Z2230⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7403 u80 80),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4896 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5726 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6874 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R Z7573 u88 88),Z3582,Z3582⟩⟩,⟨⟨Z541,(R (R (R Z5091 u27 27) u91 91) u103 103),Z541,Z541⟩,⟨(R u4 Z1833 4),(R Z6016 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),(R Z7042 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3854⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R Z5304 u124 124),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨(R u48 Z2039 48),(R Z6386 u46 46),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2929 57),(R Z7173 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4365 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4788 u78 78) u103 103),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u94 Z1110 94),(R (R Z5508 u27 27) u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2270,(R Z6770 u95 95),Z2270,Z2270⟩,⟨Z3355,(R (R (R Z7430 u46 46) u80 80) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4952 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5759,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2610,Z6911,Z2610,Z2610⟩,⟨Z3642,(R (R Z7658 u88 88) u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z581 68),(R Z5169 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u53 Z1874 53),Z6142,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z7071 u80 80) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z5370 u103 103) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),(R (R Z6478 u46 46) u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,(R Z7203 u88 88),Z2946,Z2946⟩,(R Z4530 u103 103)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4822 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,(R Z5574 u124 124),Z1174,Z1174⟩,⟨Z2379,Z6801,Z2379,Z2379⟩,⟨Z3420,(R Z7462 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z404 1),(R Z5004 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1726,Z5802,Z1726,Z1726⟩,⟨Z2666,(R Z6941 u80 80),Z2666,Z2666⟩,⟨Z3737,(R Z7710 u92 92),Z3737,Z3737⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5210 u27 27) u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1950 u46 46),Z6262,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2810 53),(R Z7095 u88 88),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4146 u103 103)⟩,⟨⟨Z916,(R (R (R Z5428 u27 27) u91 91) u124 124),Z916,Z916⟩,⟨Z2163,Z6608,Z2163,Z2163⟩,⟨(R u121 Z2982 121),Z7272,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5469 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2191,(R Z6719 u88 88),Z2191,Z2191⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7372,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z228,(R Z4875 u78 78),Z228,Z228⟩,⟨(R Z1282 u91 91),Z5704,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2416 47),(R Z6854 u95 95),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3501,(R Z7516 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z488 u78 78),(R Z5054 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨(R Z2716 u124 124),Z7009,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3806,Z7818,Z3806,Z3806⟩⟩,⟨⟨(R u47 Z714 47),(R Z5266 u103 103),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1975,(R Z6332 u80 80),Z1975,Z1975⟩,⟨(R u128 Z2896 128),Z7145,(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z4293⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2238 u111 111),Z6743,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z7409 u80 80),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨Z304,(R (R Z4906 u27 27) u91 91),Z304,Z304⟩,⟨(R Z1470 u30 30),(R (R Z5740 u103 103) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6889 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R Z7583 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z546,(R (R Z5097 u27 27) u91 91),Z546,Z546⟩,⟨(R u4 Z1838 4),Z6074,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z7049 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩,⟨⟨(R (R (R Z756 u80 80) u95 95) u111 111),(R (R Z5317 u27 27) u91 91),(R (R (R Z756 u80 80) u95 95) u111 111),(R (R (R Z756 u80 80) u95 95) u111 111)⟩,⟨(R u48 Z2050 48),Z6422,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2933 121),(R Z7184 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4797 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u94 Z1122 94),Z5531,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6780 u80 80),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3373,(R (R Z7437 u80 80) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4958 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1573,Z5774,Z1573,Z1573⟩,⟨Z2634,(R Z6920 u88 88),Z2634,Z2634⟩,⟨Z3675,(R Z7665 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z602,Z5179,Z602,Z602⟩,⟨(R u117 Z1903 117),(R Z6156 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2780 117),(R Z7076 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4042 u78 78)⟩,⟨⟨Z885,Z5386,Z885,Z885⟩,⟨(R u121 Z2119 121),(R Z6510 u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2950 57),Z7221,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4838 u78 78) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5653 u103 103),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2397 u78 78) u112 112),Z6812,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3427,(R Z7468 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),(R Z5010 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1738,Z5827,Z1738,Z1738⟩,⟨Z2672,Z6952,Z2672,Z2672⟩,⟨Z3756,(R (R Z7728 u46 46) u92 92),Z3756,Z3756⟩⟩,⟨⟨Z653,(R (R Z5216 u27 27) u91 91),Z653,Z653⟩,⟨Z1955,(R Z6280 u46 46),Z1955,Z1955⟩,⟨(R u53 Z2821 53),(R Z7103 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4178 u124 124)⟩,⟨⟨Z944,(R (R Z5450 u27 27) u91 91),Z944,Z944⟩,⟨Z2173,Z6632,Z2173,Z2173⟩,⟨(R u57 Z3001 57),(R Z7288 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4612 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5456 u27 27) u91 91) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2178,Z6654,Z2178,Z2178⟩,⟨(R u121 Z3037 121),(R Z7301 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1203 u32 32),(R (R Z5660 u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),(R Z6823 u88 88),(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3458,(R (R Z7475 u46 46) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z431 65),Z5025,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1750,Z5855,Z1750,Z1750⟩,⟨Z2680,(R Z6967 u46 46),Z2680,Z2680⟩,⟨Z3764,(R (R Z7783 u46 46) u95 95),Z3764,Z3764⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5221 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1963,(R (R Z6306 u80 80) u92 92),Z1963,Z1963⟩,⟨(R u117 Z2845 117),(R Z7113 u88 88),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5477 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z2208 47),Z6726,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7386,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z251,(R Z4881 u78 78),Z251,Z251⟩,⟨(R u94 Z1319 94),(R Z5715 u103 103),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u47 Z2427 47),Z6863,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3545,(R (R Z7535 u46 46) u95 95),Z3545,Z3545⟩⟩,⟨⟨Z515,(R Z5070 u124 124),Z515,Z515⟩,⟨(R Z1817 u103 103),(R Z5982 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2736 53),(R Z7018 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3828,(R Z7833 u46 46),Z3828,Z3828⟩⟩,⟨⟨(R u47 Z720 47),(R Z5289 u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u47 Z1995 47),(R Z6354 u88 88),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2918 57),(R Z7154 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4328 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4775 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R (R Z5501 u27 27) u91 91),Z1082,Z1082⟩,⟨(R u48 Z2243 48),(R Z6755 u95 95),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,(R (R Z7419 u46 46) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z329 u103 103),Z4936,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1499 u95 95),(R (R Z5747 u103 103) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2585,(R Z6897 u46 46),Z2585,Z2585⟩,⟨Z3610,(R (R Z7637 u88 88) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u4 Z557 4),(R Z5127 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1857 68),(R Z6110 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R Z7059 u95 95),Z2753,Z2753⟩,Z3875⟩,⟨⟨(R Z779 u32 32),(R (R Z5325 u27 27) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z6450 u88 88) u92 92),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),(R (R Z7193 u80 80) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4493⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4805 u27 27) u78 78) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,(R Z5541 u103 103),Z1134,Z1134⟩,⟨Z2328,(R Z6786 u80 80),Z2328,Z2328⟩,⟨Z3385,(R (R Z7453 u80 80) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4964 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1659,Z5782,Z1659,Z1659⟩,⟨Z2647,(R Z6933 u80 80),Z2647,Z2647⟩,⟨Z3694,(R Z7676 u88 88),Z3694,Z3694⟩⟩,⟨⟨Z638,Z5192,Z638,Z638⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z7083 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4092⟩,⟨⟨Z894,Z5403,Z894,Z894⟩,⟨(R u121 Z2128 121),(R Z6526 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z7240 u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4550 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5461 u27 27) u91 91) u103 103) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2183,Z6666,Z2183,Z2183⟩,⟨(R Z3073 u64 64),Z7315,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4866 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5684 u124 124),Z1235,Z1235⟩,⟨(R u48 (R u47 Z2408 47) 48),(R Z6833 u92 92),(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3472,(R (R Z7484 u46 46) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z461,Z5035,Z461,Z461⟩,⟨Z1762,(R Z5860 u124 124),Z1762,Z1762⟩,⟨Z2693,(R Z6980 u88 88),Z2693,Z2693⟩,⟨Z3780,Z7797,Z3780,Z3780⟩⟩,⟨⟨Z706,Z5257,Z706,Z706⟩,⟨Z1968,(R Z6320 u80 80),Z1968,Z1968⟩,⟨Z2878,(R Z7123 u92 92),Z2878,Z2878⟩,Z4233⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4742 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z5483 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2223,Z6735,Z2223,Z2223⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7399 u80 80) u88 88),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4891 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1338 u92 92),(R (R Z5722 u103 103) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2472 48),Z6869,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3550,(R Z7562 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z526,Z5087,Z526,Z526⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z7025,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3832⟩,⟨⟨(R u47 Z724 47),(R Z5300 u124 124),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z2033,Z6378,Z2033,Z2033⟩,⟨(R u57 Z2926 57),Z7161,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4354 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4781 u78 78) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5505 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2259 48),Z6766,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R (R Z7426 u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z5751 u103 103) u124 124),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨Z2607,(R Z6905 u88 88),Z2607,Z2607⟩,⟨Z3633,(R (R Z7654 u88 88) u95 95),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z564 4),(R Z5146 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1863 68),(R Z6126 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R Z7068 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3879⟩,⟨⟨(R u65 Z843 65),(R Z5364 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2082 u112 112),(R Z6471 u88 88),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2943 121),(R Z7197 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4510⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1143,Z5558,Z1143,Z1143⟩,⟨(R Z2345 u111 111),(R Z6791 u80 80),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3413,(R (R (R Z7457 u46 46) u80 80) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R Z4991 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z5786 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6938 u80 80),Z2660,Z2660⟩,⟨Z3729,(R (R Z7700 u92 92) u95 95),Z3729,Z3729⟩⟩,⟨⟨Z644,(R Z5205 u124 124),Z644,Z644⟩,⟨(R Z1946 u46 46),(R Z6234 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,Z7089,Z2806,Z2806⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨Z913,(R (R (R Z5420 u27 27) u91 91) u103 103),Z913,Z913⟩,⟨(R Z2159 u46 46),(R Z6594 u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),(R Z7259 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4697 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5465 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2187,Z6713,Z2187,Z2187⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7339 u46 46) u88 88),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4872 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5699 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2412 47),(R Z6850 u95 95),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3495,(R Z7507 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z476,Z5046,Z476,Z476⟩,⟨Z1787,(R Z5866 u124 124),Z1787,Z1787⟩,⟨(R Z2713 u124 124),(R Z7004 u95 95),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3789,Z7806,Z3789,Z3789⟩⟩,⟨⟨Z711,(R Z5263 u103 103),Z711,Z711⟩,⟨Z1972,(R Z6326 u80 80),Z1972,Z1972⟩,⟨(R u128 Z2890 128),(R Z7139 u95 95),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z4246⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4748 u78 78) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z5487 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨Z3211,(R Z7405 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z301,(R (R Z4898 u78 78) u124 124),Z301,Z301⟩,⟨(R Z1420 u32 32),(R (R Z5729 u103 103) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6879 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3583,(R (R Z7574 u46 46) u88 88),Z3583,Z3583⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5092 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1834 4),(R Z6042 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z7044 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3858⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5305,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u48 Z2041 48),(R Z6388 u46 46),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2930 121),(R Z7176 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4794 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u94 Z1119 94),(R Z5521 u103 103),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2272,Z6773,Z2272,Z2272⟩,⟨Z3357,(R (R Z7432 u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4954 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1567,Z5760,Z1567,Z1567⟩,⟨Z2611,Z6912,Z2611,Z2611⟩,⟨Z3644,(R Z7661 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z587 68),Z5170,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1879 53),Z6146,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R (R Z7073 u80 80) u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z859,(R Z5371 u103 103),Z859,Z859⟩,⟨(R u121 Z2112 121),(R (R Z6480 u46 46) u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z7204 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4533 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4823 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5575,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2380,(R Z6802 u46 46),Z2380,Z2380⟩,⟨Z3422,(R Z7463 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R Z5007 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,(R Z5811 u124 124),Z1729,Z1729⟩,⟨Z2667,(R (R Z6942 u46 46) u80 80),Z2667,Z2667⟩,⟨Z3738,(R Z7718 u92 92),Z3738,Z3738⟩⟩,⟨⟨(R Z648 u78 78),(R (R (R Z5211 u27 27) u91 91) u103 103),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1951,Z6272,Z1951,Z1951⟩,⟨(R u53 Z2817 53),(R Z7096 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4166⟩,⟨⟨Z917,(R (R Z5429 u27 27) u91 91),Z917,Z917⟩,⟨Z2164,Z6610,Z2164,Z2164⟩,⟨(R Z2998 u124 124),Z7273,(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4714,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5470 u27 27) u91 91) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z2194 47),(R Z6720 u92 92),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7373 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z242,(R Z4877 u78 78),Z242,Z242⟩,⟨Z1288,(R Z5708 u103 103),Z1288,Z1288⟩,⟨(R u47 Z2418 47),Z6856,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3503,(R (R Z7518 u46 46) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z491 u78 78),(R Z5055 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1813 u103 103),Z5964,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2717 u124 124),Z7010,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3809,(R Z7819 u46 46),Z3809,Z3809⟩⟩,⟨⟨(R u47 Z715 47),(R Z5267 u103 103),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1976,(R (R Z6334 u46 46) u80 80),Z1976,Z1976⟩,⟨(R u128 Z2899 128),Z7146,(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4760 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5497 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2239,(R Z6744 u46 46),Z2239,Z2239⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7411 u80 80) u88 88),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z306,Z4920,Z306,Z306⟩,⟨(R Z1471 u30 30),(R Z5742 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,(R Z6890 u92 92),Z2560,Z2560⟩,⟨Z3591,(R Z7586 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5098 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1848 68),Z6077,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z7051,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3866⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z5318 u27 27) u91 91),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z2053,Z6425,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7186,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4411 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4798 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1125 u88 88),(R Z5533 u103 103),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z6781 u80 80) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3375,(R (R Z7438 u80 80) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4960 u27 27) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5776 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2635,(R Z6923 u95 95),Z2635,Z2635⟩,⟨Z3677,(R Z7667 u88 88),Z3677,Z3677⟩⟩,⟨⟨Z603,(R Z5180 u124 124),Z603,Z603⟩,⟨(R u117 Z1905 117),(R Z6174 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),(R Z7077 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4046 u78 78)⟩,⟨⟨Z887,(R Z5387 u124 124),Z887,Z887⟩,⟨(R u121 Z2121 121),(R Z6512 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R (R Z7227 u88 88) u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨Z175,(R Z4848 u78 78),Z175,Z175⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5654 u103 103),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6814 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3428,(R Z7469 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),(R Z5011 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1743,(R Z5829 u124 124),Z1743,Z1743⟩,⟨Z2673,Z6953,Z2673,Z2673⟩,⟨Z3757,(R Z7769 u95 95),Z3757,Z3757⟩⟩,⟨⟨Z654,(R (R Z5217 u27 27) u91 91),Z654,Z654⟩,⟨Z1957,(R Z6294 u80 80),Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z7105,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4182⟩,⟨⟨Z950,(R (R Z5452 u27 27) u91 91),Z950,Z950⟩,⟨Z2174,Z6634,Z2174,Z2174⟩,⟨(R u57 Z3002 57),(R Z7294 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24946 ok24946)
