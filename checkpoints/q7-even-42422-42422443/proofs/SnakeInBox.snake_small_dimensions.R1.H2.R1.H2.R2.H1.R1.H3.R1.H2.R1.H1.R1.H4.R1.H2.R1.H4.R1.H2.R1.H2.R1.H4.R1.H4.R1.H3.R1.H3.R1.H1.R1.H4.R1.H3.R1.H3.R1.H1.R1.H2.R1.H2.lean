import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s27749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 9371783754641110941742) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 138003608895536) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 1035930177802911802) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8486511179185817124916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945547) (lf 6936696424625011425292) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023543) (lf 990900782289698876) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1008901980485435420) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 963882477960216652) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960776175764) (lf 122055320649742) (lf 120960776175764) (lf 120960776175764)) (lf 3178761)) (node (node (lf 15944730714125) (lf 139646433361948) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658617006051033448476) (lf 1035951066443415642) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 193520556703776) (lf 999917874464882708) (lf 193520556703776) (lf 193520556703776)) (lf 3162431))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 95665028546606) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 114355853721662) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 999917875270189088) (lf 16980484269) (lf 16980484269))) (node (node (lf 80999653353768227677749252) (lf 117655261069319) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 8265060181606887161914) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 999895883695128588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023639) (lf 14899970110) (lf 2023639) (lf 2023639))) (node (node (lf 12147925139) (lf 963872580610506780) (lf 12147925139) (lf 12147925139)) (node (lf 16577257623) (lf 1117004865827897420) (lf 16577257623) (lf 16577257623)) (node (lf 118211661586583) (lf 7231817312605183361044) (lf 118211661586583) (lf 118211661586583)) (lf 3227925)) (node (node (lf 10403111055) (lf 837764094731173932) (lf 10403111055) (lf 10403111055)) (node (lf 1548465) (lf 9150621011627589025888) (lf 1548465) (lf 1548465)) (node (lf 15906414757) (lf 999907978994302998) (lf 15906414757) (lf 15906414757)) (lf 3457357))) (node (node (node (lf 319495) (lf 102258473926663) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 7527109350565335220276) (lf 11611234443) (lf 11611234443)) (node (lf 927853687049044106) (lf 5682236762817187397644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 999895885439959078) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863934074886) (lf 138553498574944) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914660876304) (lf 9150548933142830039098) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858316945) (lf 990910674673270796) (lf 114912858316945) (lf 114912858316945)) (lf 1007675)) (node (node (lf 2214797335) (lf 963883575726948380) (lf 2214797335) (lf 2214797335)) (node (lf 1515701) (lf 9150593980134220103758) (lf 1515701) (lf 1515701)) (node (lf 14564384969) (lf 990879888884105236) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 1319057) (lf 963864885774172204) (lf 1319057) (lf 1319057)) (node (lf 11953832472922519257092) (lf 139654889193584) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1108016365787996326) (lf 990882088310046746) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342681))) (node (node (node (lf 1187975) (lf 1035922479140667399) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 9371864822732938641460) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 990873291277369356) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 122060556075056) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 918828887084204060) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1135033562417643578) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 999883789201260558) (lf 14430134467) (lf 14430134467)) (lf 17114718431)) (node (node (lf 12416458905) (lf 126450683035676) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 138552827134038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 990893083023835156) (lf 16980386013) (lf 16980386013)) (lf 3244337)) (node (node (lf 99517413531813) (lf 1144008871808729132) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497987) (lf 1130506870898262042) (lf 118210990497987) (lf 118210990497987)) (node (lf 16712016041) (lf 999913476820959258) (lf 16712016041) (lf 16712016041)) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 1135019267960963118) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 103360737296444) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 7231970441589584003104) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 138550947823621) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 9371954894725486215220) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945487) (lf 7674566187574735667212) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800679) (lf 990910677894496316) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 138550142418972) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1008918473160212556) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788998) (lf 990910674807488526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293449)) (node (node (lf 33537319477269) (lf 8264925065921484406828) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 1144037459110920282) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961617) (lf 990879889018322966) (lf 123709890961617) (lf 123709890961617)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1008901981559586862) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 120960238510160) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 6789194542823244169252) (lf 8523751535) (lf 8523751535))) (node (node (lf 95117487743115) (lf 138552827101191) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 1135019268766269498) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843434569) (lf 999900281741705228) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872496543863466164280) (lf 999917878491414608) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1252013892092182534) (lf 1116994970222805020) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1107986675349635222) (lf 9372062994310682837068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 990876590349172756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)) (node (node (lf 87971266216078) (lf 9371783753541599313964) (lf 87971266216078) (lf 87971266216078)) (node (lf 1450145) (lf 138553498402912) (lf 1450145) (lf 1450145)) (node (lf 15839297700) (lf 122060555862038) (lf 15839297700) (lf 15839297700)) (lf 3440975))) (node (node (node (lf 1368199) (lf 9060433948) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 8486340042399976734772) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 990869992742436876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 999913477626265638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222795) (lf 138553901244518) (lf 11745222795) (lf 11745222795)) (node (lf 11879686313) (lf 1035930175722438714) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 1044956069225103372) (lf 123709085556881) (lf 123709085556881)) (lf 16980484317)) (node (node (lf 3825410069) (lf 113257214492700) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 1135033563759820878) (lf 1515673) (lf 1515673)) (node (lf 136903762043081) (lf 738671706910261268) (lf 136903762043081) (lf 136903762043081)) (lf 3227943)) (node (node (lf 11476967587) (lf 1008900880974168108) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1130506869958737932) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 990888685379911706) (lf 66528037642343) (lf 66528037642343)) (lf 3473755))) (node (node (node (lf 1187973) (lf 1144008871808172039) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 9371873829932193398836) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 999881590043754508) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 990895284463042616) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 1008900880973791260) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286643) (lf 1144016568390123578) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564352149) (lf 7674584203072756809742) (lf 14564352149) (lf 14564352149)) (lf 2089209)) (node (node (lf 1269787) (lf 139646433181724) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9150593984532266614870) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321431) (lf 7969840197942238478356) (lf 15101321431) (lf 15101321431)) (lf 3178809)) (node (node (lf 6641602578041397330052) (lf 8264952088618760306734) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1130506871300915232) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 6789140497428692369440) (lf 892971) (lf 892971)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 963865983809404974) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 936852083230507068) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 999902482107170848) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 112157702848519) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 138550545612852) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 8560009903114404757516) (lf 122609439662223) (lf 122609439662223)) (node (lf 16712130791) (lf 1044957171957956668) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 98962086723612) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 138552156045388) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104419007622332438) (lf 7969669061156398088212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301)) (node (node (lf 10478020867438799962124) (lf 8264952087519248678956) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091053) (lf 1144040757645852762) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 999895884366217238) (lf 15101272273) (lf 15101272273)) (lf 3260741))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 1035923579323858990) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 138003609157712) (lf 5302214667) (lf 5302214667)) (node (lf 7449927759) (lf 7674674287159932289060) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 7516930055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365777) (lf 927843785336537146) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 990895281510252556) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905775456473) (lf 122060556402776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429659287) (lf 963882476215304220) (lf 14429659287) (lf 14429659287)) (node (lf 66524279119913) (lf 1135024767666667598) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348809) (lf 6493974571253223391252) (lf 53332287348809) (lf 53332287348809)) (lf 3293463)) (node (node (lf 122056126677134) (lf 9150503889449974857772) (lf 122056126677134) (lf 122056126677134)) (node (lf 5033746499) (lf 1144052858850623584) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563297027211302) (lf 6936696432321592819738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342673))) (node (node (node (lf 335879) (lf 136348502523932) (lf 335879) (lf 335879)) (node (lf 26941055131661) (lf 9371783757939645825076) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531337228) (lf 6493920523659648335884) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 990895283926171696) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 139646433361927) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1144016568389943354) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 7674512145478718750734) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089087)) (node (node (lf 5973155865) (lf 117653784674332) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 1144027563506401358) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 6789194534027151147028) (lf 16711884953) (lf 16711884953)) (lf 3375405)) (node (node (lf 1351717) (lf 1144008871808548908) (lf 1351717) (lf 1351717)) (node (lf 1679557) (lf 138003608616974) (lf 1679557) (lf 1679557)) (node (lf 13282160193960348811304) (lf 7674692296060883664922) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457))) (node (node (node (lf 1253521) (lf 98963563118597) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 9150548929844295155764) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 6936669403027247153164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023635) (lf 999913478834225208) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 138550008184860) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 7896134317226884448332) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836805) (lf 999890386271125518) (lf 14832836805) (lf 14832836805)) (lf 2040033)) (node (node (lf 50031738707987) (lf 138553498271772) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486385306) (lf 9150621006130030886998) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14967038159) (lf 882786895388983316) (lf 14967038159) (lf 14967038159)) (lf 3309881)) (node (node (lf 10847144904496058220550) (lf 7600896323561772761134) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127008023109831) (lf 936838889090973732) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 990883188224344096) (lf 909355) (lf 909355)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1135024765519183918) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 138003474776124) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 999906880153747488) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 138552290615374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1144052855897833524) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 6936768482219049484300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783959) (lf 122059749982270) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 138550545121308) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 9371954907919625748556) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 6493947549655459119124) (lf 122610110881943) (lf 122610110881943)) (lf 3244303)) (node (node (lf 14966595739) (lf 9371756731943835041836) (lf 14966595739) (lf 14966595739)) (node (lf 174826577149998) (lf 138555109081178) (lf 174826577149998) (lf 174826577149998)) (node (lf 811043) (lf 999902481436082198) (lf 811043) (lf 811043)) (lf 3211591))) (node (node (node (lf 1613957) (lf 139646903238663) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 1144009971320356910) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 16846143708) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 936838887815757860) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401540) (lf 139647037456474) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 963872580879171642) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 999906878811570188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 136904835801273)) (node (node (lf 14429642899) (lf 112157702848540) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262892568) (lf 138552290263118) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66526963769369) (lf 7231844334202947633172) (lf 66526963769369) (lf 66526963769369)) (lf 3211553)) (node (node (lf 1297054836503805968) (lf 927836088755142700) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624729795) (lf 1135043460975231078) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3490135))) (node (node (node (lf 598033) (lf 16912539676) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 8265060178308352278580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 990906279042613296) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 139654889267326) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 1135030263882711098) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 7305586271203111387150) (lf 6107619411) (lf 6107619411)) (lf 1720444884832075838)) (node (node (lf 14563877015) (lf 1117010363385823260) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 1008923970718351446) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558312547387064346) (lf 999895884231999508) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3522861)) (node (node (lf 11342749859) (lf 9371954890327439704108) (lf 11342749859) (lf 11342749859)) (node (lf 98530627489893313900199942) (lf 1130494776001740822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 120956614328346) (lf 15638257833) (lf 15638257833)) (lf 3490145))) (node (node (node (lf 1646745) (lf 1144013269854748677) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 98963563429940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551622) (lf 990876589812301836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1728691) (lf 936852081955291196) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 918829986595848220) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1135020369485873228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 120960776290500) (lf 999900281875922958) (lf 120960776290500) (lf 120960776290500)) (lf 3416479)) (node (node (lf 102264984453258) (lf 138553900974108) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504365) (lf 1144031961552912470) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 999906879348441108) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 11745435815) (lf 8486340039101441851438) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093574) (lf 846773493613166640) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 990888685782564896) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408241))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 7896125293534955274286) (lf 15503581351) (lf 15503581351)) (node (lf 5973286983) (lf 846777891659677752) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 990893083829141536) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 1035930177937129530) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 1008905280094470196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945543) (lf 720652910354235404) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523817079) (lf 7969930291925018607676) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 1035923578652311580) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 9150548943038434689100) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 990900779202691086) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 33537051025429) (lf 138555109081116) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 123152819290202) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 122060555845652) (lf 123710025212113) (lf 123710025212113)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1116988373153300526) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 16846143550) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 122060555943968) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 1117010364258517078) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 8486421110491804434490) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 6936804511016068513804) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 990900782826569796) (lf 2039929) (lf 2039929))) (node (node (lf 12147957909) (lf 1008908577555300380) (lf 12147957909) (lf 12147957909)) (node (lf 101167016493206) (lf 138552156225612) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076798002144061571270) (lf 7305604288900155785236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 14966546583) (lf 8264979109117012951084) (lf 14966546583) (lf 14966546583)) (node (lf 1548449) (lf 1135033564967780448) (lf 1548449) (lf 1548449)) (node (lf 15839592644) (lf 990906277297782806) (lf 15839592644) (lf 15839592644)) (lf 3490125))) (node (node (node (lf 581639) (lf 112155286536197) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 7600896326860307644468) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 5903597691702104670220) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 999902482509824038) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745239183) (lf 138553498591328) (lf 11745239183) (lf 11745239183)) (node (lf 11879702701) (lf 1135024766324490298) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 999917873928011788) (lf 123709085573321) (lf 123709085573321)) (lf 2072827)) (node (node (lf 3825410071) (lf 113255738097692) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1135030265224888398) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 999887088138846228) (lf 16711885015) (lf 16711885015)) (lf 3309861)) (node (node (lf 1843361) (lf 9150548925446248644652) (lf 1843361) (lf 1843361)) (node (lf 1459205866317692932) (lf 1144052860461236344) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108013067185733798) (lf 999889287564787738) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359067))) (node (node (node (lf 1253511) (lf 94565516541959) (lf 1253511) (lf 1253511)) (node (lf 103915728511147) (lf 8265069185507607035956) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 999880490532110348) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1044957171152650288) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 927836086473162780) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 9371981919621785370682) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 6493974567954688507918) (lf 14430134419) (lf 14430134419)) (lf 1148555360443678942)) (node (node (lf 14563942553) (lf 7516930076) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 1144031961552732246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 999900282278576148) (lf 16980353229) (lf 16980353229)) (lf 3260721)) (node (node (lf 11611218085) (lf 1135043457082916908) (lf 11611218085) (lf 11611218085)) (node (lf 127007083520195) (lf 138003474497562) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129196200) (lf 990910675612794906) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3473779) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 927837188266770478) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 882808887701962812) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 7674692299359418548256) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 138550948438074) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1035926877858742324) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439695047) (lf 7969714092754625363980) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 999917877149237308) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 1144009971319816220) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571364) (lf 1035940071327088716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104419557713788950) (lf 122060555796494) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326217)) (node (node (lf 33537319477261) (lf 6862999537914772619308) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021037) (lf 126451354222682) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305049) (lf 999887088273063958) (lf 15101305049) (lf 15101305049)) (lf 3178821))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 9150593962542034059310) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 120960238706768) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 6936768495413189017636) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 138552827502678) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 9371864826031473524794) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192783) (lf 846753699920838668) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496543863466033208) (lf 122060556337232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10256777027746147745798) (lf 138550947823644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135252279607446) (lf 1144052857508446284) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061472918) (lf 999883789603913748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211543)) (node (node (lf 122056529363094) (lf 7896125292435443646508) (lf 122056529363094) (lf 122056529363094)) (node (lf 103366442483872) (lf 1144037459111051360) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892455) (lf 1044957169407819798) (lf 1892455) (lf 1892455)) (lf 3457359))) (node (node (node (lf 1630343) (lf 123154362794012) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 837768494254080052) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 5682263784414951669772) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722695761) (lf 8560226090190170095654) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 136348368306288) (lf 13892706443) (lf 13892706443)) (node (lf 11879686289) (lf 102262098313274) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 5903624714399380570126) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980484285)) (node (node (lf 5972893717) (lf 1117005965339246620) (lf 5972893717) (lf 5972893717)) (node (lf 2039993) (lf 9371981930616901648462) (lf 2039993) (lf 2039993)) (node (lf 136903762043033) (lf 7674584206371291693076) (lf 136903762043033) (lf 136903762043033)) (lf 3260711)) (node (node (lf 12013838499) (lf 94565516918828) (lf 12013838499) (lf 12013838499)) (node (lf 1614019) (lf 138003474382860) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 999895884634652698) (lf 62129454243881) (lf 62129454243881)) (lf 3490139))) (node (node (node (lf 1253509) (lf 95665028186119) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 963869282344288308) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 5903651734897633214476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 999902483717783608) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1035922479140667420) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 1135043458022441018) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832787653) (lf 999889286759481358) (lf 14832787653) (lf 14832787653)) (lf 2089185)) (node (node (lf 50029725442067) (lf 1035951066443415580) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916399583387) (lf 1135030265761759318) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 990895282047123476) (lf 15101321423) (lf 15101321423)) (lf 3211577)) (node (node (lf 1368103) (lf 810743597954924590) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 138003474546720) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 6936714450018637217824) (lf 909411) (lf 909411)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 8265105211006091182126) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 972880880249536572) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8560136014899087638560) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 138552156397644) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1144013269855240244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 6936714439023520940044) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 122058944577598) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1008905279020367900) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163456660) (lf 1144026463994593356) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110882003) (lf 990874391325884436) (lf 122610110882003) (lf 122610110882003)) (lf 3260685)) (node (node (lf 10478020865789331144716) (lf 810742498443296812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100905971885) (lf 136347495825498) (lf 139100905971885) (lf 139100905971885)) (node (lf 8302034753247350751392) (lf 990893083158052886) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293509))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 3020251171) (lf 1135033561612337198) (lf 3020251171) (lf 3020251171)) (node (lf 6107521091) (lf 138003475005528) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 846766894060372004) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 136348368306266) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688749) (lf 9150512904345811009594) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 999902480764993548) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712016089) (lf 1044956074325377112) (lf 16712016089) (lf 16712016089))) (node (node (lf 14429659287) (lf 112156226453532) (lf 14429659287) (lf 14429659287)) (node (lf 66524279119897) (lf 1008919572671840334) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 6789122476433113088020) (lf 66526963769431) (lf 66526963769431)) (lf 3326231)) (node (node (lf 1318945) (lf 1135019267826745388) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1117019159479058534) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 720660606935629850) (lf 131407277777063) (lf 131407277777063)) (lf 3408215))) (node (node (node (lf 598023) (lf 16911663109) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 7600977391653600460852) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 6789068428839538032652) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 999902483180912688) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 138555109187704) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 8486511182484352008250) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 990873291411587086) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1720444884832141422)) (node (node (lf 10268893333) (lf 1008923970718318620) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 1135043459364618318) (lf 16711622825) (lf 16711622825)) (node (lf 9150593986187843141784) (lf 6936768486617095995412) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3391789)) (node (node (lf 88253503491431971867082756) (lf 1008900882047959084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 846758100450377748) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 7969840201240773361690) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408225))) (node (node (node (lf 1384593) (lf 98963563118599) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 1135024765921837108) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 693631312589963276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 990910677626060856) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 1144008871808172060) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 927853679464792140) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836757) (lf 7674638246268285353998) (lf 14832836757) (lf 14832836757)) (lf 139654890193120)) (node (node (lf 50031738707979) (lf 1144037459110920220) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1135033564296691798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587351) (lf 936830091722735636) (lf 17114587351) (lf 17114587351)) (lf 3359035)) (node (node (lf 10847144907794593103878) (lf 7896044228741662457902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 936838890701586468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 6936768493214165762080) (lf 811083) (lf 811083)) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 9371909855430677545006) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 122058407960636) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 990906277968871456) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 1008923970718318597) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 7600977394952135344186) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 7674638245168773726220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2089207) (lf 1044949469739221054) (lf 2089207) (lf 2089207))) (node (node (lf 83417800140907063963435012) (lf 1144013269854748700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577405095) (lf 1035940071998275660) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 6789095454835348815892) (lf 135804250415303) (lf 135804250415303)) (lf 3293455)) (node (node (lf 10805764239) (lf 7527109346167288709164) (lf 10805764239) (lf 10805764239)) (node (lf 174830805049390) (lf 1144050653250650202) (lf 174830805049390) (lf 174830805049390)) (node (lf 15906709701) (lf 120956345892886) (lf 15906709701) (lf 15906709701)) (lf 3342663))) (node (node (node (lf 1105927) (lf 95666437472284) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1135043457217134638) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 138004280344680) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 990906278237306916) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 123154228707424) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 8265105217603160948794) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461298454544) (lf 7969930265536739541004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1121531562716496056)) (node (node (lf 1761431) (lf 1117004865827602460) (lf 1761431) (lf 1761431)) (node (lf 11511308765289616048152) (lf 1144027563506221134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691792317210438467608) (lf 7305631310497920057364) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244321)) (node (node (lf 10625756950164750401552) (lf 1135020367338389548) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 1144052859253276774) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7969714100451206758426) (lf 131407143297191) (lf 131407143297191)) (lf 3178841))) (node (node (node (lf 335897) (lf 139646432673797) (lf 335897) (lf 335897)) (node (lf 90673421184014633310388236) (lf 918833287546896436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121509793849485) (lf 7305577262904345001996) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 999913478297354288) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 783720896249823260) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9371954898024021098554) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 999881590177972238) (lf 1761491) (lf 1761491)) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 138552827101212) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 1035945568885227606) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558312547386998810) (lf 828743699457835028) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3457327)) (node (node (lf 99517413499043) (lf 1035922479812231212) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 846759199962005526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 7674728324857902694426) (lf 136904835915977) (lf 136904835915977)) (lf 3514795))) (node (node (node (lf 1646761) (lf 1144013269854748679) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1116991671688183860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551566) (lf 8559982881516640485388) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 137455463973042) (lf 120958896029756) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 7674638256168252850316) (lf 927837185984806940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 9371873843126332932172) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960776290452) (lf 990895281644470286) (lf 120960776290452) (lf 120960776290452)) (lf 3449251)) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064504349) (lf 1135043459901489238) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 990906277163565076) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 15503532199) (lf 837765195719196718) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 936845486160740400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 999895885037305888) (lf 1958125) (lf 1958125)) (lf 3441009))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 918829987535618094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1130506872911527992) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 999900283083882528) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 102262098051077) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 7231844329804901122060) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147495) (lf 990906279847919676) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 95665028186140) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1135024767532449868) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587207) (lf 999907978457432078) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 33537051025421) (lf 1144050653250650140) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 1117015860944044122) (lf 12685107373) (lf 12685107373)) (node (lf 15101321437) (lf 1044956069761974292) (lf 15101321437) (lf 15101321437)) (lf 3309887))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 138550142779438) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 138003609059396) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 1044956070567280672) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 138552827101189) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 918836586081779770) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750412365) (lf 7674674273965792755724) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500640313) (lf 122060556238916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 1035930175722176540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135252279705766) (lf 1144026463994773580) (lf 135252279705766) (lf 135252279705766)) (node (lf 8191327264458147414166) (lf 7674539170375017906196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293461)) (node (node (lf 14966546575) (lf 837764096207568940) (lf 14966546575) (lf 14966546575)) (node (lf 1515697) (lf 9371981940512506298464) (lf 1515697) (lf 1515697)) (node (lf 15839592612) (lf 999913476552523798) (lf 15839592612) (lf 15839592612)) (lf 3359055))) (node (node (node (lf 1171591) (lf 112155286536199) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 7896044232040197341236) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 6493893502061884063756) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 120957419634726) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 126451354222599) (lf 13892722831) (lf 13892722831)) (node (lf 11879702697) (lf 9371909862027747311674) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 8560262104693537964044) (lf 123709085573265) (lf 123709085573265)) (lf 2089211)) (node (node (lf 5972893719) (lf 1008919572671741980) (lf 5972893719) (lf 5972893719)) (node (lf 16711622837) (lf 9371954909019137376334) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 8560009907512451268628) (lf 14564384921) (lf 14564384921)) (lf 3162407)) (node (node (lf 2617548835) (lf 1135024765384966188) (lf 2617548835) (lf 2617548835)) (node (lf 1459208065542299652) (lf 138001326563388) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1108016365720617126) (lf 999890387076431898) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835))) (node (node (node (lf 1384583) (lf 1116987273641295879) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 927840486801653812) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 8559955859918876213260) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 846777889176649784) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 963864884028997660) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1116994970223247418) (lf 12550824083) (lf 12550824083)) (node (lf 14832836819) (lf 7674566188674247294990) (lf 14832836819) (lf 14832836819)) (lf 17114833145)) (node (node (lf 14564139161) (lf 136347495645212) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 8486511197877514797142) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 846758097967349780) (lf 138553499295948) (lf 138553499295948)) (lf 3309873)) (node (node (lf 12148088997) (lf 9372062976718496792620) (lf 12148088997) (lf 12148088997)) (node (lf 118211393167559) (lf 138003608715290) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 122060555894810) (lf 909421) (lf 909421)) (lf 3506535)))) (node (node (node (node (lf 286731) (lf 3506547) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1135020367472607278) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1130511271226540092) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 7969840204539308245024) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 138550948454458) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 1135033562014990388) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 990879888347234316) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 122060556173372) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 918833285130780700) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571348) (lf 112157702963276) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103367511405016791359471638) (lf 1044956069359321102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178765)) (node (node (lf 33537050976269) (lf 7896017206044386557996) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 1117019159478976602) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 999889287296352278) (lf 15101305041) (lf 15101305041)) (lf 3195205))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1135030263077404718) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 138003474939984) (lf 5167996939) (lf 5167996939)) (node (lf 7584210991) (lf 999895885305741348) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835723) (lf 123154362794074) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 8265069188806141919290) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 7674692288364302270476) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130793) (lf 1044956073788506192) (lf 16712130793) (lf 16712130793))) (node (node (lf 1252047977019793414) (lf 1144016568389681180) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 135251876954262) (lf 963883577471844430) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798001593970114710) (lf 8559982885914686996500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927)) (node (node (lf 122056529363086) (lf 918828888023990316) (lf 122056529363086) (lf 122056529363086)) (node (lf 1597507) (lf 1135043460572577888) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 6493974574551758274586) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369))) (node (node (node (lf 139271) (lf 7516422151) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 9150422829054728552500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 5903624713299868942348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 6936804530807277813808) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892968591) (lf 136348502524016) (lf 13892968591) (lf 13892968591)) (node (lf 797232803100295312) (lf 1116994970223067194) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8265082710607389065360) (lf 6936642382528994508814) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980353213)) (node (node (lf 3825475609) (lf 138552290164764) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 1117005965339525198) (lf 16711622825) (lf 16711622825)) (node (lf 15101272217) (lf 8560027921910960783380) (lf 15101272217) (lf 15101272217)) (lf 3309863)) (node (node (lf 11476983971) (lf 1116987273641672748) (lf 11476983971) (lf 11476983971)) (node (lf 13758963909) (lf 138003608600588) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642313) (lf 990893083426488346) (lf 66528037642313) (lf 66528037642313)) (lf 3539291))) (node (node (node (lf 1384581) (lf 1116988373152940037) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 8265105214304626065460) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 6493947545257412608012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395718072385586) (lf 122058139222072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 94565516541980) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 9372062984415078187066) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787605) (lf 7305658328797149446158) (lf 14832787605) (lf 14832787605)) (lf 2072825)) (node (node (lf 32437539397643) (lf 123152819290140) (lf 32437539397643) (lf 32437539397643)) (node (lf 1126003273486450858) (lf 9371954913417183887446) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114603743) (lf 999902481301864468) (lf 17114603743) (lf 17114603743)) (lf 3227961)) (node (node (lf 10846892702916925472774) (lf 1135006073821233198) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127007486173379) (lf 138003608764448) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007727) (lf 990882088712699936) (lf 1007727) (lf 1007727)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 963865985285799982) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1130522266342981692) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 120957016981536) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476885643) (lf 1144026464598868044) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1135043457619787828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491791) (lf 7231862344203410636812) (lf 131406606491791) (lf 131406606491791)) (node (lf 2040055) (lf 120959567183934) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 98963563118620) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 9150593979034708475980) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881991) (lf 999881590580625428) (lf 122610110881991) (lf 122610110881991)) (lf 3162383)) (node (node (lf 10805797015) (lf 9150395803058917769260) (lf 10805797015) (lf 10805797015)) (node (lf 1135011022429913260) (lf 16912351322) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 999900282412793878) (lf 843875) (lf 843875)) (lf 3342661))) (node (node (node (lf 1220741) (lf 98964972404743) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1116988373153480750) (lf 3959791659) (lf 3959791659)) (node (lf 6107521035) (lf 138003609223256) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 7674692301558441803812) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 16912523354) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 1135020368277913658) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 8560136003903971360780) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712016057) (lf 127558248792168) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237139) (lf 1008918473160097820) (lf 1237139) (lf 1237139)) (node (lf 1405154423310975000) (lf 113257214591054) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348761) (lf 6936696429023057936404) (lf 53332287348761) (lf 53332287348761)) (lf 3375389)) (node (node (lf 53328528777241) (lf 9371864818334892130348) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 138553901056102) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7231844337501482516506) (lf 135805324288199) (lf 135805324288199)) (lf 3424599))) (node (node (node (lf 204817) (lf 16912523292) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 7896125296833490157620) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301387) (lf 6936642381429482881036) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488242360368) (lf 120958090723376) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731791) (lf 139654889193477) (lf 2214731791) (lf 2214731791)) (node (lf 1482931) (lf 1008908578629353530) (lf 1482931) (lf 1482931)) (node (lf 1008921229187940496) (lf 999880490666328078) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 14093884496544902529086)) (node (node (lf 10805780631) (lf 1035945568885194780) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 9372062995410194464846) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 7674638249566820237332) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 10773096719422698307588) (lf 9150593961442522431532) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151028807) (lf 138003474448404) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016103) (lf 990895282449776666) (lf 16712016103) (lf 16712016103)) (lf 3440993))) (node (node (node (lf 1646737) (lf 98965107114036) (lf 1646737) (lf 1646737)) (node (lf 130304812884133) (lf 9371909858729212428340) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 7231817308207136849932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 122060556140600) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 810743593928343580) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 927853680941187148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 990888684574605326) (lf 14564237461) (lf 14564237461)) (lf 3162371)) (node (node (lf 12550627475) (lf 126451354222620) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 1117010363386036310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587343) (lf 120956211675156) (lf 17114587343) (lf 17114587343)) (lf 3391803)) (node (node (lf 96218610196643) (lf 837765194242801710) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486430125394151096454) (lf 846767996055027750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 7674638256163890004000) (lf 811051) (lf 811051)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 1008901980485795886) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 138003608993852) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 999913477223612448) (lf 1941677) (lf 1941677))) (node (node (lf 24740957921293) (lf 1008923970718318599) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 7896125300132025040954) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 7969786150348663422988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 120960775290942) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 918836583665713180) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16577405079) (lf 1135033563625603148) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 6936669407425293664276) (lf 119311441649815) (lf 119311441649815)) (lf 3326223)) (node (node (lf 14966595735) (lf 7600896322462261133356) (lf 14966595735) (lf 14966595735)) (node (lf 12685090977) (lf 139654889193562) (lf 12685090977) (lf 12685090977)) (node (lf 15906709669) (lf 122055857520662) (lf 15906709669) (lf 15906709669)) (lf 3375437))) (node (node (node (lf 122887) (lf 95666571690012) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9372062977818008420398) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 138004280361064) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 999913477492047908) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961448974183116652550) (lf 1117015861816655968) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 8486466146488078221370) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858317001) (lf 990906276626694156) (lf 114912858317001) (lf 114912858317001)) (lf 1040507)) (node (node (lf 1253401) (lf 138552155930652) (lf 1253401) (lf 1253401)) (node (lf 1405189058262794264) (lf 8486511193479468286030) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900403601495359512) (lf 7674566191972782178324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3277089)) (node (node (lf 1297089471455625232) (lf 963864884297777196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 945866985711370435) (lf 138555109081200) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805189808295) (lf 990879889286758426) (lf 135805189808295) (lf 135805189808295)) (lf 3211609))) (node (node (node (lf 598057) (lf 139646432673799) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651596) (lf 9150503893848021368884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 8560226095687728234544) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 810742494416699420) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 1035930176393625658) (lf 1532083) (lf 1532083)) (node (lf 1728707) (lf 5903651735997144842254) (lf 1728707) (lf 1728707)) (lf 17114783983)) (node (node (lf 12416393365) (lf 1144031961552699420) (lf 12416393365) (lf 12416393365)) (node (lf 34638576050203) (lf 117655261102166) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 7674674278363839266836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178801)) (node (node (lf 11611185315) (lf 1116987273641852972) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 138003608682518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 7674737332057157451802) (lf 136904835915945) (lf 136904835915945)) (lf 3359079))) (node (node (node (lf 7379454317793767374980) (lf 1144013270459334708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 138550545432628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758518798) (lf 6493974566855176880140) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8121131061) (lf 122058407657532) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 963865983540641820) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 963882476483821644) (lf 103915996995749) (lf 103915996995749)) (node (lf 118761350267028) (lf 999902480899211278) (lf 118761350267028) (lf 118761350267028)) (lf 3514795)) (node (node (lf 18143888236557) (lf 136347495825436) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 9372062999808240975958) (lf 33539064438813) (lf 33539064438813)) (node (lf 193520556769360) (lf 999913476418306068) (lf 193520556769360) (lf 193520556769360)) (lf 3522875)) (node (node (lf 11745419427) (lf 9150422825756193669166) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 936845487771353136) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 6936804522011184791584) (lf 2056429) (lf 2056429)) (lf 3457393))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 918829989012013102) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 138003608961080) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 846764695037116448) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 102262098051079) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1135030263480057908) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606508239) (lf 7305631306099873546252) (lf 131406606508239) (lf 131406606508239)) (node (lf 8121147479) (lf 999913479102660668) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1116988373152940060) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 9371909871923351961676) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 990906276760911886) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 18143888187405) (lf 139654889193500) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 138553498271834) (lf 16980091067) (lf 16980091067)) (node (lf 15101321433) (lf 999883789738131478) (lf 15101321433) (lf 15101321433)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1144009971320176686) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 138003609075782) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1044957170078908448) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017453136398098436) (lf 138552827486294) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071953480082866318) (lf 9150503897146556252218) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843434573) (lf 990893082486964236) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872496543863466164312) (lf 990910679236673616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 102262098051100) (lf 1237015) (lf 1237015)) (node (lf 135252279705750) (lf 1135043459230400588) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798002144061571222) (lf 7969687075554907602964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326229)) (node (node (lf 14966513807) (lf 1135009372221947948) (lf 14966513807) (lf 14966513807)) (node (lf 1515681) (lf 1117015860944175200) (lf 1515681) (lf 1515681)) (node (lf 15570862244) (lf 999917874599100438) (lf 15570862244) (lf 15570862244)) (lf 3408207))) (node (node (node (lf 1237127) (lf 112159246352412) (lf 1237127) (lf 1237127)) (node (lf 11745452171) (lf 8264979113515059462196) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 7674485122781442850828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 122056931262502) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198713999) (lf 138553901228134) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 1008908577555562554) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 122060555780108) (lf 123709085556937) (lf 123709085556937)) (lf 2056379)) (node (node (lf 2214797333) (lf 1035941170838618140) (lf 2214797333) (lf 2214797333)) (node (lf 1515689) (lf 1035941171509903438) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 6493992585651732906004) (lf 123709622509721) (lf 123709622509721)) (lf 3211559)) (node (node (lf 11208532131) (lf 9371909854331165917228) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 846753702403866636) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 7674638252865355120666) (lf 1908841) (lf 1908841)) (lf 3440987))) (node (node (node (lf 1646727) (lf 138550008913964) (lf 1646727) (lf 1646727)) (node (lf 103915460059301) (lf 1135020367875260468) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 990874390789013516) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7674692312553558081592) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 94564040146972) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 138550948266042) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 990879888481452046) (lf 14564352197) (lf 14564352197)) (lf 2089213)) (node (node (lf 7969822190145161576596) (lf 16912171036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 1008923971792142422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025162959) (lf 7674692292762348781588) (lf 123710025162959) (lf 123710025162959)) (lf 3424565)) (node (node (lf 12148121765) (lf 1144052855360962604) (lf 12148121765) (lf 12148121765)) (node (lf 127007486189767) (lf 846764697520144416) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 1044956070164627482) (lf 893003) (lf 893003)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3195253) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9371873826633658515502) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 891816086956720188) (lf 7047094345) (lf 7047094345)) (node (lf 1126030764565676202) (lf 990895282852429856) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10403045515) (lf 963882479503720524) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 1116991671688364084) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439694991) (lf 999887087601975308) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114800375) (lf 1044956072446328892) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 927840484519739420) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 1117004865827717196) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419557713690646) (lf 6936651393026784149524) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195149)) (node (node (lf 10478020867438799962132) (lf 810742496966901804) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16980091061) (lf 138553900974170) (lf 16980091061) (lf 16980091061)) (node (lf 15101304993) (lf 999890386807996438) (lf 15101304993) (lf 15101304993)) (lf 3227973))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 9371954891426951331886) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 122059750137936) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 828752495550857252) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552868493) (lf 7516930053) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365801) (lf 8486430117691059191866) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 7969840193544191967244) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130777) (lf 1044957173300133968) (lf 16712130777) (lf 16712130777))) (node (node (lf 1253527) (lf 927853678659469340) (lf 1253527) (lf 1253527)) (node (lf 1515577) (lf 9150548944137946316878) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 6051252713483388846100) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 122056529330318) (lf 8265060173910305767468) (lf 122056529330318) (lf 122056529330318)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 6789122479731647971354) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753))) (node (node (node (lf 204807) (lf 9060614172) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 1135009372758818868) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 6051198665889813790732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992464) (lf 999900284157624368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 16912523376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 138550948085818) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 7231790287708884205582) (lf 941365585509941392) (lf 941365585509941392)) (lf 1139548160517701820)) (node (node (lf 5972959257) (lf 1144027563506122780) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 138552290443342) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 7674593213570546450452) (lf 16711885001) (lf 16711885001)) (lf 3326247)) (node (node (lf 12013854883) (lf 138550008561708) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 846754801915494414) (lf 1646789) (lf 1646789)) (node (lf 66528037642281) (lf 999900282681229338) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 1646725) (lf 138550143131694) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 963869283820683316) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 6789095450437302304780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 990906279579484216) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 1116987273641295900) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 1144052856300486714) (lf 33538930286613) (lf 33538930286613)) (node (lf 14161584277) (lf 990883187016384526) (lf 14161584277) (lf 14161584277)) (lf 2072801)) (node (node (lf 50031738724379) (lf 1117015860944044060) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 1035945569556414550) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579599) (lf 8560136008302017871892) (lf 140202699579599) (lf 140202699579599)) (lf 3277113)) (node (node (lf 88859811084653856798556166) (lf 7527109347266800336942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 846766896543399972) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 7674593220167616217120) (lf 909387) (lf 909387)) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 9150548926545760272430) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 120958896332860) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 990899680899006496) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 113257214492679) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 9372062981116543303732) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 990882087370522636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 120960238354494) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 1116991671687872540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 1135030265090670668) (lf 12416606359) (lf 12416606359)) (node (lf 135804653084887) (lf 5903651739295679725588) (lf 135804653084887) (lf 135804653084887)) (lf 3211535)) (node (node (lf 10805797007) (lf 1135006073687015468) (lf 10805797007) (lf 10805797007)) (node (lf 69823216705583) (lf 139646433362010) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 990895282181341206) (lf 811075) (lf 811075)) (lf 3162439))) (node (node (node (lf 1351813) (lf 8926396423) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 138550142959662) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 14899970147) (lf 13893214411) (lf 13893214411)) (node (lf 8523735087) (lf 999902482375606308) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891447050372) (lf 16912539738) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688721) (lf 9371873833230728282170) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 120955674804236) (lf 62128917192721) (lf 62128917192721)) (lf 16711884985)) (node (node (lf 14429642899) (lf 1035940071326973980) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058262892584) (lf 1117005965339344974) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66526963769417) (lf 720657308400746516) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 53328528777233) (lf 8265069181109560524844) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 1144040757645934694) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 7305631313796454940698) (lf 135805324288167) (lf 135805324288167)) (lf 3473751))) (node (node (node (lf 335889) (lf 16911663111) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 918833286070501428) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 666609714825691148) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 122057602351152) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473615) (lf 139654889250942) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 9150593969139103825978) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 5903633721598635327502) (lf 1728595) (lf 1728595)) (lf 1720444884832141374)) (node (node (lf 12416393367) (lf 117655261069340) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1144052857642664014) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064394) (lf 990888684977258516) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3506477)) (node (node (lf 10773132748219717271556) (lf 1135030262943186988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630687948871) (lf 138003608666132) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 999902481704517658) (lf 15638257865) (lf 15638257865)) (lf 3473761))) (node (node (node (lf 1384601) (lf 138550545784884) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 1008905279020679220) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 7969687071156861091852) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1044957171689521208) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 837765192095219740) (lf 14027071633) (lf 14027071633)) (node (lf 93091568007182266614972436) (lf 9150512914241415659596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832672917) (lf 999895883829346318) (lf 14832672917) (lf 14832672917)) (lf 3195139)) (node (node (lf 12550627467) (lf 1117019159478976540) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 138552827314262) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446862) (lf 122055723302932) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3440955)) (node (node (lf 11342766243) (lf 8264979110216524578862) (lf 11342766243) (lf 11342766243)) (node (lf 8486466154191170060422) (lf 1130506871703568422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7969786161343779700768) (lf 614443) (lf 614443)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 1035923578652672046) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1044938474623098940) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 990910676015448096) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 1008923973335646294) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 918836584605384762) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 990888684440387596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023655) (lf 122060286918718) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 927843783054671900) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12013854871) (lf 9371981929517390020684) (lf 12013854871) (lf 12013854871)) (node (lf 135804250415255) (lf 693635710636474388) (lf 135804250415255) (lf 135804250415255)) (lf 3195157)) (node (node (lf 14966595727) (lf 7896044227642150830124) (lf 14966595727) (lf 14966595727)) (node (lf 1548473) (lf 1035951067114553440) (lf 1548473) (lf 1548473)) (node (lf 15637979301) (lf 999906879482658838) (lf 15637979301) (lf 15637979301)) (lf 3391821))) (node (node (node (lf 188423) (lf 102258473926661) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1144052855495180334) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 5460875833932270125068) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 990888686185218086) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593089371192508422) (lf 1117015861950873696) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 963872582355566650) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 999913475881435148) (lf 123709085573325) (lf 123709085573325)) (lf 1007707)) (node (node (lf 1677910037) (lf 1144026463994478620) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1008919573745631310) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272279) (lf 7969714097152671875092) (lf 15101272279) (lf 15101272279)) (lf 3195173)) (node (node (lf 1319065) (lf 8265105209906579554348) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1144050653250650224) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 999887088541499418) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3277145))) (node (node (node (lf 79791760605869320014184452) (lf 918828887084204039) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1135019268363616308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 7969660049559096819724) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 990910677089189936) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 837764092583575580) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 9150620990736868098106) (lf 1466531) (lf 1466531)) (node (lf 1728659) (lf 990876589946519566) (lf 1728659) (lf 1728659)) (lf 17114783967)) (node (node (lf 14563877013) (lf 123151745499164) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 1117010363385856086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 7969822183543728963604) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 12148056227) (lf 138550008741932) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 846761398985261082) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712016073) (lf 990906277566218266) (lf 16712016073) (lf 16712016073)) (lf 3408231))) (node (node (node (lf 1138699) (lf 1008908580172857402) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1144013269855060020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 6789122472035066576908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 204517216788532) (lf 7674728343549600366652) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 1543675923) (lf 95663551791132) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 8265105227498765598796) (lf 103915996995733) (lf 103915996995733)) (node (lf 120960373522580) (lf 120955809021966) (lf 120960373522580) (lf 120960373522580)) (lf 3383707)) (node (node (lf 33537319477275) (lf 16912351260) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 1144052858179534934) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769312) (lf 990910675210141716) (lf 193520556769312) (lf 193520556769312)) (lf 3309885)) (node (node (lf 127005338427555) (lf 1135009372356165678) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 138003474677808) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 7674674284960909033504) (lf 1941707) (lf 1941707)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p27749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5347964fd38eca1f3c38d4fd181fe04aa7e7c04700920cb2404c81b101219b27e6c7370e2b208438a4fcb90261cea7a3c68d0a123d1c2d6470f90461c3a7e4c0f500f90ca6023804906513f1e07b807c8e0f017c38387be8f5b1c1440987ac8e83204c3a047cb8a86149a36dc68b09b215643e587db0ef620c41b185f10db53d0631b868b1e813f161dd83b309f13f0e17282e31ed53f063be87890f991ed640d87b48fdb18a434587ec9d971b040b78eca9f7f1e243be47e38ffe1f8a36ac6bd0daa19941af4fbd8ca23eee15682a49f7313642ac4fb78bfa17ec75c4fb589b2155a7d9c7d10b011e9641487a49e9316547a44fb18d1218bc3694faf848a3d927d6c3d70b593eae1718ee109f13ea61228f849517185c04f8a8a9f4f0f442394f4385ba3d0a7d2c43708d53e8e20f807c9f431cf47cfc70700bd3e7639d876d90261db27cdc2270bc51dc63e787709f3313642854f978c521b4a3f8c7f10bf13e5625386529f271b1c12283709f233dac3074f8f819a12727c6c3d108d53df67be87b49f1720a43e146d98d7a1b627c4c3f11d793bb631a86d88fb31b1c77646fd8dfa1f62768c6c71da13e1e12581771ec93e161c38edc9d8f1b1c7634f8389ba137c0144f81827606aa7bfc6a102760cb20fac1f5055514ae09d85258a5619c42924f7d903620b27bdc43f087a00a27bcc6bd0d1218bc36a45b18b2a16c27bbc63d07e21a742e24f758442086c2d247ed9d8a1b4a37fc6ff0fda17e27b9c6fd0f950dd636383749ee310bc31a86bd0cb2197436984d10aad3dbe41287c49edb08fc76e4f6b887610e401444d189a21f127b4c6510b8e16927b3cf4d10593d9636382dd06e93d8e34586d28f431ffc3d04f618c2a129c214809f08993d7e76187f69ebb188c7894f5b8c523d6635e86d49eaf18642d248278dfe209a7aac0cd048a0a9a413c8270da53d4e350813b064d3d461938f4f8cf214b27a6c81b0fc10a4e11b82929e9708c415982928fdf1fbc2fc4f4987ae16c27a3c7e30ffe1eda798c6db1e620a4a7a2c5f90f921ffc3f84f438c0e180c1b64f418d7e08dc1cb816f1deb3bd436d4f3f82de3bda79ec5e90bee194c143847a9e7717ec2d246d38d7a1b4a766c5a51d9a16a279cc4db0cf51bee35e86fa9e6f12ac2be4f338aae113479987c29e6b209c799c8290f391bee3f086fb105a1b4a3adc7ff0eb50a5635e8237072e0a5436d8f318eb61ffc4174f2f8d2a0d2c35d4f2d867a017c3b787078fea1c1a795c2e10cf60444193429b87660fd2136c0490b660a6c10240b1806609b40584f298e3e208c39c410b8216042433d4f2785ae0db2792c2d5064d3c8e01a82d505c2049275ec69f1d79144e28985170cf53c8601a815d00f93c7e2dd860e9e3b071c18681e89e37012c1dc843707e53c66024823b047a081278bc21d043609ea245c48b07720fca78ac1cd04993c4e363823f0c1d3c4631e8f0f886e183a786c049043e01f2785c10702493c2610a83349daf041c0ae812480030844006800104a6074c76b82bc9e0f105424184d29e0b012c20c807c9e0700cc77d4f018d8a1a5c33d4eff84e63b9277dc107060e0492779cee50166188c13d4ee5806602c276bc75f0e7f208c39f479790421e5a76ac4c700f93b2e1b2866b0ab93b261a9835500f93b06211807c97171914250477390521dca0c9c19317153afe0df812f035d1be6771857c89a31be441544cb899601d42684b47827606c2545c4a5085211324edc4a50b0125d6363823f070a0dc20c9cbb512ea064c0b78ec115b9064e5db89750d7a3bcc56e819306ee0df45da89db0d86188437686cf17661a0c545882b0df21f1476a4a8b8d7a1b4c75f86250c6a28c45a382c304760334153419392ea3b2437f87350fa220543ce87510d7a064c4ed8235176a1bb45d986830eea0d94167865f0cd60b442ac8a8b071e1f141a08ed70df20c2c156882b03a23b2c12c47758d7a1dd43bd86f90dfa20ac3e586d30bde156a76bc6c30d063b5c77286170856027c226857b03213b5e2bf86ab03662dbe19783aa9637185c76b41939dee28c4161823b1df6026c0c88193036604645da86c30c420e4413d83ab0d9e1bb41978bb30d063bfc355852f0af614cc5b784db0ac613f458d83bf0856112a77fc67d03ce2a2a77ec38d07553bee5da8ef98c420e4413f4ef78d7a0e5c31b82370db23bd676d83629de73b045da4ee59636158c30f86ce9d93209c3e186bd1dca3bcc36985ef1d92156c0b78adc9de71a04341868b17662dbc2a184db1de304ec2934eef85ae0c42776c3710c021b3a775c72d10261c62774c6a10cf53b9635e8ee7168e15c45b7868b09b23b92773c6bd0c6a10bc36986630aad3b9636985ef0aad3b562ad842b1da93b8e76187d09dc30f240144edf87a216a276ec6c705ba0db276dc82b1db320943ba4ed7813e097a76ac56316353b4e168835e9da30b74122836c9d9f12942be4ecd883e178a765c5e50da53b2636386bd0da60b742f786370ab628c40b4824506e93b061c382dd0d8e3b041b64ec785ba0dba762c5f910561fbe41287ee9d8720a44134ec1976a1b1c1b781690c021afc760855b08562c6c2b186ce9d83091451887c50df220ac75f86e7176d3afe31b86d30d061bb45d94ebd8c7e080c2e24ebb87720fea75cc69b0dc53ade21483d708f1) (q (ReplayFast.packedGroup 6 0x14f2854d00706d9429e34586d6a14b080c19650a38cc617bc2ab50a195621294552509f83a20efc2d44ecb8c6e3b2a84ec3870c023b7284dc5f706cd42661a0909785aa0c3284ac69521270b74363867aa1230e14826508f85aa19ea846c6851011422e16f8204a1130b541a2830aa10f08ec1535085855a06cc1d550838476183a840c3a7064d41fe0f38310a0fb296c2528a64a0f70da433d507989a2156a83bc5f30aad41d632186e2946318dc51846db82de1b6a505c637141541ce0f385a49e3b18e478e507184960dc2837c42f08562bd2836c24520853e867d081b8a0d72a441bd8ae6a0d32a441bf89dea0cf136c27d5065878e13e2831c3ed0051418603884d4a0bf0b5c186505d8d321b8a80ed01d0dc5416e13a860ea0b3079c82bc61d0b51415611a905385a20d92828c23506c5413e322860ea09b08fc1b6504b85ae19ea3d6c40f04321eb425c5049847e410a823c24904963e0a822c08b1dc9410e1c18f26a08317547e8503f9d86155c2f786d2a07b171c1e985bea0773dcc2ac50398a5e1a9a81bc1cb03d140d61d983f28cdb1ee433650338c761a5c20b84250b7d40c626d84f8a05f08447f8502d8f1a0f02815cf6f0aad40a61e0878700bd409e40c86a7204b1e4440a43cd8c360f342d15023900e20aa810cf730cd9407e30c85a2a03b181c1b8501b8a121ed43e347658eca1c0a80cc15d0249405e122836ca02b17ec2d1500387a213f47f9c10b02493fc63818765057d3f9e1e884f89fc7004438b4f8d897e10dc30d855f1f193f5e30d8f8c858f0b1c162807c9fa3186c1e885a28b0712942c14fc98f561f227dcc5150aa53ed626c8fad8856155a7d5c42f0aad3d2e16582c900f93d1e215855a9e7b14cc3534f33846e0d9a798c22b0bc51ea63d487b50a113c7611887f08933181424c4efb87660fda779c2e51f553bc60158fd68fdb1af43f64ed38c723cf2765c6bd1e613ade35f8f3290530b847f848258b2a3d1a411c42b1d951b6e36086da904300dc78e481b80663bca40cc68d1f590a5631b82948b0718c475b445588aa160a409c595200520463508ef0901f06247f3480d8d823b4a405c03f1fa11ebe2ca87ae845308a47e4480585ba3f8a3ffc6bd1f711ff63498ff28feb1afc7da47dd8c5a3d2a0fac24303e91f6e0ae8efa86c71b041b1411b805a046a2d6c5950b59075601781d483af00bc0eb41d3805e074a1e0c03107810f0e01883c2814b00ac05240a180560282051c02b0145029e01580a6825700fc095412d807e04b2094c03f0251047e016811e817b00f405e40bf807a02fa060c03d018107be02081ee83e301040f841ed808207b20f9c04103e50f1601883c4823b00b408e43db80860f6a1eec04307b90f6602183d887bf010c1ef46d78d7a1b5a2d7c5950b5d1d4e41287528f3f20943cf470990521c223c8c8290fb91e3e3fa87908e971fd43a547138fea1c4a3b1c7f50ec51e26409878e8e93204c3a4472d90261cb2390c8130e411d663c487588f731f6c3dc47a38fb61e8a3f8c7ff0fe11fae3ff87fc8f2b206c40c476790361d9a3c3c7870f291fa63c387ea8f831e1c3e047b18f0e1ec23cdc7870f351f3e3e787e88f0b1f3c3c2477f8f9e1dfa3b2c7cf0ec91d363e7874c8e871f3c3a147f390461fca008c82300211e36411878c8deb208437a478190421e023a2c8210e8919fe408867e8fe7203c33f466d901a19b2385c80b0cd91c26402866c8bf31fcc2fc405f8e16017a381c70900bd1c06381805e8def1c0402f40118dee004277ac3970c6e1af40b782371de91df63be8789202720cc7ac47c5905620943e2855c9ddb1af4776435f8d820d7a1b3c6c106cd0d86360836086cb1b041b2455b8d7e156a2abc6bf0aad156635f85588abb1afc2ae500180964002136c21d04d902c607880b08537012c14d4f558c8a3d52808c6351ec53c9e3638f268917012c2454ed7806a3b5a785c0351e153c0e0ae8f02840b012410243f780960fda1fdc04b07f50fd602583f487e7012c1f943f980960fe275dc04b1d751b8e36286e29d731b1475c40b7806602da059c0330165049601a8124819f011406740b5806602d205cc033017107a601b81e886db1b1c1b6436f8d8e0dba1b8c6c706e10dce36383728d9f1b0c36746f58dea0042807c0e51e594036049860ea0170fdc804c3bb0cf5401e12582490cf6401627084e30051160e24085830999400e31785aea0030ee41fa4fff8d7e1af45ce4ffd8852129423d4ffb8d121a2c5b94ef18ad23bc2519c6370c5e28ca7fcc4db09f932de65b8d75030e38527fbc417083a0ef27fac17b030e31e27f9c54b0a513fc67e78023021a08141964cdd9b06061c6634ccb99ba310c0c08cca869f1a541a7812f064d3f963be87891fc93fbe34a8fe28eab1ffc3aa82589fdb1ffc3aa4feb9b5a34c40c08c7c9da708dc76947ab8ffe1eaa7f4cfe7190206046d84fe782f6061c6384fe590663de27efc2d51fbd3f5e02f8fd7014d3f8e1a583248f871f0c41487d10af91f863f0881b0f513f862a185229fbf0d2c18747af8c5e16b225dc4bb037a1ebc3fa873c8e0b204c382805e8f5b1eb402f4fdd82ae01f23ddc7bb0e5320843944fdb8fc61f227ecc6c51fb13f260b08fc8900f2094403866c9f973f2c396471f90461c7a7ecc577184d3f5e38787029fab) (ReplayFast.packedGroup 6 0x20406980bea443105c1f9521f810e039c059521d844e3c1290dc4e921ed486600a801b00f9485e009801900f94856349869107ed484e02183af20514846211858d09a9483e31e85c0a23b051c88e520d822a05e2905c08b011a183a904c2910179468e10d91a2a40f0a2c05e51d7805a475a902c0e71dc9480e26d852ca40300cc077807ca2031084880479987821e343cc44938c821b8a1c9c39308ad0a7624684930c1d0a5e14b829d0c1d47fe283812aa3fb0404178811aa3f7009c1f68204a3f301dc03c85b90bc547de20c85b9200147d63818771066947ce1098334a3e3008406751ef845a08942d251ed89b6150c27e51eba17604728f4c091052e033a8f3c1bb1e5204728f2c413092240d2760c0f91d81478e14c8205003e033a8f0c03108123e7a625c0850179203e4078c4b02fe31528efc14d0671477617781490235476e09f91d981fe04a28ebcf9f0e4604728e4d1c9037147561b68178a3a7118405951d18032018405951cf810e033a160c64d058147363f8877906c91eee09587bb0a75469e0a991a6a3971c5405e51c98e6e1ca409451c7803a04928e2c16f238713642ac51c18842444c2694fe5883603cc22f84d4901b0e5c7f2880ca37f018c78551bd83360c9a8ddc765057946e610e8204a36f10bc2ad51b5884646ce07c84d2a36319042ba8eb8a35f18a43418f588e0f1c1c29d51ad8e061dc478451ab8bf6180415351a98c3a168a8d3c105024946961c18ec68f7f1e3c3df51a3838e07a28d0c0f11dc9437e26c90dea33f0b7434f8326a33b0b8c8cdc24906d946660ad8124a32f16a411385a2a32b057c785513ba27615fa8c9c047008a06c28c8c8271029430626d90c0a31f1a7479c518d89fa119427d518b8d2a0c9a40cc595103110b62168904a2e71b9c48450278c5616542e49026a2cb190475c516187e21a74291509d8946171c327442d921210b43768906885b24243778901070e1b9c48586830c524274369882f0f4245842e385a3085a46241df88f9096245928b0c6290dde24048bb917311f210b48b051898c3e45ca216c6110c2a10b28c3c4ab085e11e28c2c23f070a3b728c1c1e723030e34185517f8dde2422295c5710a5545f616a917b8d420c9a216c6ef12021b9c485862922e623e4258861322ee193c32985c70b9e168c1df842d22ea1e72216c44908a210b48bcc0dd057a0284387875ea2ef1fdc8bacec322a145ce2b186cea2e340942d6516f8d521e543fd470b8fe21c2a8b6d0c71eb120ee484883b0dde24028b5c5d50d7545a61eb9011105e1eac23c516789b6204241dc83b12114556362869b211d20ee41d86e7121520ee482890922be241c30c91550cb218a430984b11f2e20bc3f5864f0b8e20ec2d25165889210ac47f51638c52184c8b0c4b10c9d457e3768908a2bb08d41af5155a2aa23e28adc23511b545662e382ad0ca14556484861f0dda241c41d8ede907b171c7e8483b8cba20ec41e867d121223d4361861903ce077c46d915511ee0e2416b86cf0ac623fc47c842b0aae3dcc4188fb112063c9c1258f8322af1a7c33d51559212186433e88f50cb608d41c7834105aa3d4c367890511fa158c30a88ff11f21fb621587eca2a71a6c19251518c52453e34186d2a29b09ec14082cb0165452e1e383bca2930c24280514783ce187413d50e1a1c220b28a2c5c71e5d450e27b831290071d64401514189f244fe33886baa27b1a541a28f24a2773b8c36951399ebe1b4a89bc3d109fd41ce30e9072a26b3d7c327513383262e7a898c4cb09aa03b425046b18d6219ea897c2f103a5044634f82df04020c92087c111021e19ea896c243225707fc894c63f054911d62fd860508dd11b623a85ff08d9449e234845b0c1d449608d83350ee21c92891c2a12105448630e85a48a3716d428d83f6a23f18043068470a23b04040bd811c8d73109435c4f0f883216e430d8f0f07e9127e3cd87328933126424f4da1808600fc6d0511b8c761b8a88cc5e3222f01dc2a9511581f21352889c0710aa5444607984d2a21f04a400781eca21b17ec3028470a107188c841510b82c6154a884c07b00e6134a35cc6b90bc5441e16a90e49e9f1a8409d8f4f1efd441634f863f04061702231c5ff0c1a09ea22bc6210d9d0cae22b84630c1d0c8e19586730645440e273867aa203164426a4369822602241b481788e431c8438c50ff822619ea87ec63d0d3e170287dc0ff023943e61808124a1ef0c7418b867aa1eb0c7c33d50f38202060408e50f1811202ca877c7430e4943b604080bf01461c5e3878716a1d70b8401446d58fe21de441786d4a1d33d6476d835ea1cf022c07980b2a1733dec85c50e58d2a0c927d1c0391f452f66020803f17b1438e0438ee4a1c31e5435450df8d0e14cc28450dd9f0613f286dc6bf0d7a2e6a86cc66506bd435e06b80d51be9435604280bea1a7038c06c8ce2999f00b40188ccea1a31a7c2e250cf838a07c2866cdf91cbf397c2bd8e58a197401429350c98cf2149a77dc4131df5431e3ca882ca18b1b64861cee30b01412e363904aa1831b1c16e8ee8a17f08fc1b850bd81de02e285dc71f0e5542e631e860ea16f039c05c50b58c6e3d62859c4a5160142c616e8326a15f0e1c763471381421c4c391444f8856113a29ecf9f0a7942b631b8a28a1571a0c36b453d8f7e))) (q (q (ReplayFast.packedGroup 6 0x4341a38326a55f1a6c1c192451d8e068c9575353846e0d920f2c1e5061d46b610a91aca56b08ec16192c0a56307a495892b4a3c708748f15351843a0b329a7d34f14b143ae16f90eaa69f2a0c2538a62a69b1a6433d534ba20a25aa9a4c6cd19814d1e9918cae9d8b18bc7625345816e4a841258f6483cb07940ef8204a6870334151507790123dbc83b53418e2a030299fc21b04094cf60d781ab011e033a99dc43708dd4ce62b98eb8892715d424952f5a4c64bd299bc18d18d51d6697287590f994cd666090ed1a114cce0f482df06594cc631d85bea65b1a64321932ca65f18642d4532d8ae61b8a995c039006e16a2994c6990a45382609d8573035d32066408e0b088e3822993c7a108914c962ca8631085e1fc208bc13909c6045a846c5952119401e3509006a647482c05b52e9a5d20d92968c56b25a14c8631e85bea63f128c2c9531d83fe45621a2c695068a1aea98dc40f0e094c660c08c8ca5a312fc96853178ce61aea98ac61b0b494c4e31c87f08e97012402585c48e5f07b43a5872e88cf189c233531180f60812987c1c704094c3631385c90d0a16ba985cfcd03754c2630d85a28237040408d53078b921a1435452ef8b2a4bba92cc4a724b1495e92b87f6a60b1a142d6530383d616ba980c5950c621fc21e4c02707924aaa97fc55d0bee0d8a979c62b25e54bf60498440a5f7495c3a852f9811205e297bc8030ca54bd687f8178a5e7129c32752f182f637322f9c55d0be62022977c68d10114bb601b803304f14bae3218eb8a5d319a43f852e7a40a06b2972c09f0c2e0972971cd6b1962061c70752e1831a383a1dac3b508814b7e217855c9f2b18ac7ca44678b92194222cc45908ce183a96ec7eb0ca54b6e6e68e0302fa329a96cc1890316319296bc42b0ab94b5690580b2a5a70e2c7b652d1886e3e3a967c0f101714b362fd860508d5493e9278372a59718b43284ee18c36168c77085a4a59337e46ab817b1b914b1e02583ef00514b1610f82049e8b3d142ae52c381e649028b8d1710d511e463c887f6a583080c89450a58d3e429295fc097011211c295ec27f243e0a8a95dc27f243e421a95cc047008a06ba95bc4191e754ad62f185a49e77465c2f185a28b67468c2d98f3aa5634aac03d841f25614ace7ba8204a56307a42d252af9dba181c75c50258d0a189c2e485af204a1aa2956c56b019a06b2770c1df1dc14aae2d4919703d14aa680a85bea54f1f8c2d84f8f8c8a3e3a952cbc725422f7a2fcc42b0bf21fc47df87c9104540ae7b184d9205620aa951cf730ab54a8604480b6a2b318fc15291590b814a7e1228f26a53b031424c529b87da125a76ac62308e513262648ed4a53343848d751cd8d8247327dec63f220a080c2e38fbca52f3af4882929588320fca92dc6bd0c6e08dc1cb87f10ef21f241b3866b0ab945be8b78650a29b007c11e914ca2bb0b441bc915ca1531b1c8544ef38cf23bca762c6bd1d8916362c6925a8f7f10243df51e7828e479a909c3ff24250cee0a1833aa24b052489250278d1a409a803c6c7200d402e025900a9d6f10ac75b51698c6a45a235cc22d0d71446621291189043086c4104fc7808e3f1a8c0c341230147f60a491fc8b6708842d951ff828a47fa8f1c0eb23c543b606990eca25f084c89752898d2e4a2293bc41924ed49461c49250a47b10ec91e401582420052883c345220d206631888188a37109428d50d781b2435a869c0e521a5204e3448812901704fc40547af8d121eba402c69510091f6e01a87da857f035c15f91cba3961d7247bc42d11ed48160439204a3d303ac8f451cf81ce473a88dc697223540d620990348537104c14d52938c8a03341554ec58b2a3b147bc42d985b60b62948c16f0ab54a3e3388324a51b3f041b2528b89a23d628c1c2d50682460a944c57322354a1e11181e8a50b103407286f6a50703cc05c528189de19ea93fc03f028a1c1293ec1c503a949ee07580cf23d2403293cc5710a4949de2dc83f4a4eb17fc24e478980621e24382927380120f02938c0f1248149be303860d094148ce3879232a4db03cc23090f0a4d702248788ee51eba05e2934c5fb0c0e09ea933c7630e79499607680cea46f03cc91b4ec184563b02931c097012a183a930c0f904560b3292fc0f709a90b6616c8028a4bb03b4266525b8996158c3794fc782aa3f1a3dfc7bf078149662148448a3030b548c051138e2a1ca405f800b02510aa603a911285470aa430382a2a4af165431386fea4ab175488252538c321b3a928cf27249f1804367524d84760b0c8d5827ea47f1a5491f524b90661b6291dd23b08d549261d9867b05c600a2923c2dd247d49161a08f24a4870dec1b0524181123b9291fc34b064d48f60568241013148ee3118ee508d9476607f91d8a47304fc87d523788be02d219dc33b0e6204a291ac3f3241e0fda87fc11521fd48ce04092329dbf186c76f523381a6028a918c41700f91e6e3cd805ea3e71a8486551d381e6474a86ec2f123e50a0e3928771067509e613c86010505005600e801b002a008c86e520182c648028abc023040a0b848ab45b38b66178a3dfc7bf0a7548be8d481e8a45b03bc23280b2a45703bc059522988be1332913c083014515be34c856f09254896116807ca3d7050c10c8129067a1cc63b88730a3b304fc8f591d8a447) (ReplayFast.packedGroup 6 0x1b2c7b4480989b22022a10cbad117e22f41c3919d1f0a3b1c0bb860102ea00a4a108a85230a508aa10c2dd0dce2ebc5719420a8470b9c1e592aaa8432da45c286c705ae508426c94231ee620c483693131455508e1c491891f5a2c52a10c6890d162e848c78b68a83f156c2158563162950767df88330da5506e2d887e108fd50660e8811905f1505e0d5808f035d505601b8035061d504e16a8ae287b714247cc83db093e04a2a08c3d321bd503e2b98eb69e7b1a1c79e540d83920932a05c60d08d550262e383d326614e669cc858101c2036c12e539981ca037c12e536f824e1ed47cc503f9f1640fa25dc14f01c612ea989c6370da54a2e3458958a1b31b6436b85f121b1489611b93128dab1af431a84290da91ede3db8510896b12d422880dd0ca544ee31486d8a0c718f4100849d092e032c831513582764e62870c24525810fae1f5852c9d6f410c30386e295c70d047a94ae1872e0a4a56fd28b0ffd2b7634190e122a1283e315862d141d2b4e8a884b10df12b2620b83f6957b1a4c35d4aaf8c5244d47cb4aa38fa61f447b78ec31f5a198c36b4a49884648920fbcae103ee1bbc56946e58c2e027c75b41f795be2abc0fb8abd15ba1b9455187d08dcb2b745648a4909622b840fb8abd1f6a3dcc2be883126fe1b9256fca4915c207dc55e84a515923ed47b98f8b10621f44808857d0dcb2b8c29986e515bd2a8e761937f23622b8a524ca491d862b8437686e715be2b8c8a88adc94932a8c57081f7157a20542b186ed27ca1b9c56f8a4915c61a0c299867d1ee320f435349f98d2a1aea492c12f06920c9a441c0cd1f1e2e2c26183f6910310bc1f2c635205507de0fb916715a507dea048ae315c207dc4fc888115be1a0c3698ac909b60f945518563105a1e547b8903887cb1a0c21783e515b922063768ae087cb184c25886d3105e20ac41887a11ede1bf4226855b0b0205f449241f7955e46c4571813b0d4215c44fc8881110607dc7a78f7f07d619e417082df0052149c06581af03660f940e18ad287cb14bc89d41f7a3622b8c09d86a10ae227e4440888307ca087c0fb8f530cf20b84293852d0a5e0fac01480cb035e06cc0e18ad3227744ec2a18adea2771a0c89d43e591062204295813b0d4215c4102801f00460b7c90186a102760c9c44188810ae20f949b781af018a0d2403e536f8d4204ec193857102c201f40748179036114ae09d86a10ae219140668b47035e4dbca0581fd03f25034865852b0a4e02541f28679054e08a4193540d82c601f420b84210931502e2b88f4f1efe4a4c1f5824721d54dbe066864501ee03d49b751678a7e459aa04c6e715c1501e1bb91888f97136c3e549f995ba18a43168ae3265a27e2a02c01f004605e2887c0cd09351cb63968749221d500e04080bca8030e2c22b53ff8856185c04f844d080e113a9fec15b1e150dce05b92a104960dca9fdc01d27f301c409250218d7e3ed426c9020a09f091482753f789b23eaa7a3c16f1e8d4fd60b791b6a2933b7c1e89148a7e710ac3f852e1830e4b821e4c61b07914e7e2b3939e8b631a242d85249809649229d9c2c327654fc6215844ca7df4cf407581aea7db0dec1be8998a7d7337471143b581260ed28adc23722b54cc634b9330a7d31f1c3e688091f7e17d41b253e78c2a171c9ed53dd80f24f729f2c61f27bd1436021803f0a194f8e30c932aa7c303345c553df871e1b3a9eec071099d4f6e31584ab0c9d4f66313864ea7af0efc9eac5c7203d4f4e11b835e9f2b184c7ca53998d3a4e6284dced91ede426a9e8c0c501f54f3e3338faca79b12ac32953cb8962184c32953c989463f5a9e3c6290c9d4f1630989b2a78712ac5915267a4ce06e281ccfd107a2171c81c84f8a78305941d547bb828a1eea256c4ad08f1490e0b79242a137426c2ae53bf8c0a11ca8a1c1e7228641629ded09f16351556333855527771b0411a86150fe14ee6317913294a712c452953b7883a13fa95dc23b25754ed69da899306f623b29dac37906fa24529d9c23b04f54ec606682c30c8a421a9d7c5330af94ab60e192aca75b29f41c689cea7573efc419877b1ee613647ac93a98bde15729d3c42b27394e9653e816f12314e8e14d84fca743172440c539f89b6458629f9160a73b199c2ae539b82de4b5a2f9c16f0be54e661f8852c94cb18d4532539784c209ac307531f8d4e193c297931ea6bb40147b5935d00514e5630582a6a54f01c4953539386fa4b929c8c16f14ed4b1e96385c4a71f01c4166538d87d60ef29c5c6290c6a2cfa9c4c047008a06a2610cc210fe14da69b491aea54f04c40df933ca07b10a4327903d08f11ede95387b6a70f108c88a531d84864c723bec77d06cd4e162e485aca7071ffc9c0c4d11ec54dfe3148f62a6fb498c0bc50778d7e1b4c416907710554ba61be82350c2a4ba29bdcedb235d4c8634f9320a6f302249155377872e46ba4c8c37b06fa2642874c3970c6e08dc87453758c2a184c4d7537390121f1c2ab5371819a19149b7cf8f0c1a0a9a385c6bd0b2a18bc385536d85aa0d04192536b848e0aaa9b4c82b1db245729b3c63908521bfa989c42f26254d9606681ae9f973f2c096536383a2096a9b0c60704fd4d7e0fe8324a6bb4b1c8a5535b8c6a1b4a9acced906c916c631785b0a6af0e5c85a53559da2467410248299052)) (q (ReplayFast.packedGroup 6 0x65c6c344538082363c01e8cdb053236441dc921f052b01046c7820325d6031c021862310d216c4430426f8082363c01e8cdb053236441dc826f05290ee6063803d19b6093c12b8c690c3642da14ac03d19b601046c782991b220a14026804f00a2499a137c0c7007a336c0c58c691b5211a490f40c7807a336c0208d8f1b422f741378075052a0a7c15080c708a6183a14ac26f00e601046c78da10772073414a85bd04090ee66ce803d19b609bc0768da500e601d40208d8f1b422f7414e8fe3040a16e478f911b1b560ee4050886b07e623441cb90c1110d0a5601e8cdb04de03ac6c88d9d01da36940738c6900e601046c78da10c0e18340e68eb9040a16e46d580a110d623441cb9245110e3c4c43191a304aa3632137c03d19b601046c78da100762f7413783e9090a123414e8da5039a1efc41a85b907e236ac44b80a1107221ac41b88a120c601f43458295110e467c0ba8161035520e66d0803d19b62f740208d8f04de0fa441a829d039a225c8d883ed0b7a1efc048803b107201f48758924814302843268d90912f01046c781fb106b36840208d8f04de2f7401e8cdb07d20a740e684851b4a010c102821d044246c46c88dab0c9a23142d888d08f7f01ec1f3820487d3033c010801f0122024c78f931107e909be01e8cdb0082363c6d08bdd053e0a64150829d1b22183c8fb8dab04de36841dc8427112e114c1f492971d750fa601e804100860fa499688c511a218c4a0d4453a3ee4414800426f807a336c0208d8f1b4200240278bdd0c9a369420a8485099e134c22185790b22369c137829f0542183c78d84530a061efc6cf426f890a47c406785bb0876098e048860e814300f466d80411b1e36845ee80eb043a0a6416680a123c63c640208d8f043a00f466d80eb05320b345ee8da10142478c1318d99012247f46c6803b0b7616f493d924523f60e946ca832705da20d487540a18082363c01e8cdb0532087407582cd01420e946ca41d3882a121426740a184e231a41378d99007a336c1278003009a01440e987410e2202840c583a91b1547f6130826b23c547c60768415090a47c41fa41d38082363c6d0800717ba093c8fe91e304c609840e951fd849e09bc13581d39b32363417681d2a3c70a6414e91e30b7649ea877d12f21de47f2a27c28b0579471e0398077238e3b928e4c14123915136274867a8e5f1cbc094544b8e021c3c0be9226a3af05ec08091d6a89300340f65447845a3e8aa22d30b1895510e10a91248f77040c3dd5441845a3c82a1fc74d0e3550f63748576a8771614a1bc6cd0ac91c5e38b80a0a46748cc39c542d851a0afaa11c4210aa550862309282a83f26fc04f8afea83b0d048d350dd829243729d5c76906694bde0709267a4ce0af296fc5430d754a8e39b81b8a4eb2a64921c98706f62bba918d2171dc9487611082049697189c3158b4aa37312c44ec5169a3720c92807c215201d453621084d2a13725ec4c285c91301415606d8147030e06e2829c52907a616c2828c4db0a512e165c2882a8b633ec47b385b09fc7009c10083f49fb717ec93a4f8f8c3a17542d24ee9a1d63ba27a4cfb103ed2efe2149168977b18d48a74bb38c761a5c3a54ba7885e40aa4b7cf8f12de4f825c9c0372439003e08f800f03ad2d3630e81dd22992c86023804b0a592b967f180be951f1a8416f867a946b15c40d549dd809648c24bec437078e4e32413c8270f39232e5c988cb0dce2ef2465c9dd177a25f44658ae502de2efc5908559174e198c3ba49dd92fa232c572816f177e1f347b98fbf10623ec45a68bb3072e1a7c51a8203256a4db44ee8a8f276a41525d3c37707220e3c4ee9055151d2dd61689242919b0df482848cb977e2e9c5de82dd146a18dc46688cb1f0a42bc0b49383200e2dd2590c55b0856462459047f5885e1fd47ed88bc9e8f0b747d781a321492ebe26c92ee975b3dcc7a34ba79da20e1c5de4ba182d24e0a5c2cf6f236d2da60c38caa969b1b6436b8f791dda18dc3458bb3169a28d47c48b7486cf13649d5909b06ce20ac2f88f589683136496f4b158c2618b415992f725c92b5e76d8364950b3de44eacf67102525be20a83f688a311445c248bd8d1a3d22228cbad13aa0e444b7838f117a2da42288b15073e04ec19191a31dbd27565d69189162a25bc228c42b28422b5c0b78450887f10fc06584a0917b2eb454289d50c4222f47b9942115ae0e444b7816f283e1b3a542cba7285a2ebc314868b283a508456b823509b22eb445e8f7312de05bc9cd837d06ca507c58a82d127ca2a12571c16f20a528ae1598f94917f05bc8e64451a54622f2225c4510bce112a45ecbad170a25bca108ad715c62a141bd86e7175e508c1cb8a2b174e18a4a1b883110021dec45f88bd02de3d8c1b28b69045e17a42958fbd16822e84344935a95c71b9c5d78ba70c5220c416a8ae2a87308d41be8b1aa8471b9c5d78831284550de5d694370dce2ebaa1bd42115ae0b4454282cf174e20c43148ae395c63d8c5b454358b8a17041dc9294a8670f2c0f492ab0b4e17fc2f18419077950c6171824906e902c690580b0a85f0b741a08383061550b63738baca857186ca14c3d12555509e1e584fea84b0e1c8c454239dda1b6436b8fb1168218dc3458ba114563e245b453a99d863e2c26c93a91ec53d263188f489ed3) (ReplayFast.packedGroup 6 0xd9a56fc68b15bd336e35f922483ff15c40ff4311894e0c42652c6c7209d328e302943491270404449400585320012625c0d5189531b634d924498d313849c6497d89c225f2507c629141d2ff60699402822f0b8408b489989b62262001c03f00050b1616281f905452fee36092e897e708ec95e4bf181de49aa256c62b09592926341929891af00c490948d38c264962468c5b92015233e1349270918f190c84348c58d263ce2460cf23289922ee21b8fd6916b136c2a184fa9167495c32748a78bf617fc24d476584161d94a2748a3991a386c223c4471c2d226602580470a861a4c2944897829e05343554583809201140238323074a0a8a24acfb51f92160a0e2c1c521dd123e24a848f0c1d224e0c191dc912315a47a7488b800e43ac7bf4877800e3cac7c8486f85aa21a2435c007149121a63508f3890cf00aca25486381aa5112430c3af07fe0f0a1a6c34d21c9217e26d86931fc1215636382d7231d2136350813b0a5120461eb90de8fc301d403985e28e171a1c31583d70b921c1e2d687e108f118e6191908b064d07fe00386450d3a0fc42e293e1087e07fc7bd9005026e14b2308c6830d122e32267c62b0fd61eac253903c862310a43158478852b0394383428f851a0a2c722425999ea33bc1448cfe825712c47da8f8b0fa24eba037c61504620acc12c406d82de0d92034c021004a05e2026c145028639ca01cc2db062100de0a2812a806b12c42538aac80670e247774013800e011c7ee4007800e004a00bc5fb0c0e0a02009c01327c601344494013852a4f8c44c870b006600e400984a7094a1bac45d401380260acc40840138c2e08c4034801700da004c1668639085201bc14a8443099e4f8c5fe8bfb0fde1fe432988ce8067004c9f1886680274f8c467806900de0a5422184cf0026005c0678037094e00cc5f88bf319d238e4309828d051e3e549b387f68067004c0348017052a033c3088035006600dc4268cd110aa09e46b383a505da357242ac3a11ae60a346aa484d8c220bcc178884d1cce00cc65293e3074621540c38dfe909b00cc01b839f074a09e201cd3e30072235a41cc60d08dd0a5601c91b1052920469f188ce8c234f8c43b45f9830e05ec63641918d0e408201dc6bf0bf100e69f1801700d201b401c803b059900e6467870b006a00e40c882b310ce4bb41c68377070a21dc4458811106a234c34591ed114d0646467870b0c6e20e446986110fee3b0c8d783971ec60642308c611119d20e64678035007247b4453937f105e1fac308c0370072169c99585c70c220ee241bc2f305e2328a41ac2d121d1204634183770e1643a4168838d10ed1c2e00b93e310dd133629f881089771804237445382760c8a227c82f0fd64f1a1dcc6290ca1064645390c1111501ae0d282a2807700dc01c9056802f4f8c0358039002e00d48f688a70d1600ec41787eb0fc600dc46785a70b52175431485c70bf6180430888c70ca20644409403b80d600ec369419183d63eea01dc629119d005e41c8837000e21dc33e8839106e001c43b84cd116a20d4453845308560ee442686170af2005c44588b509b201ac21586170d063b447d7837702d221549d4809f0dca1cd43ce88152056113c20381910d4e18a431a84ba802f22d441a88a709b201ac3418017046a0b4438588c7252e15ac01d4835806a00e441a484d907200dc01c85a90c3a219a41cc6ef099920de22984cd00d600d401c88b30f7e228c41ac4db0a7e13f23dfc7410c52232a3afc6290e8310ac8154453899a114c9f188928e2f3b3c2decee3177916867d891328a8f198c7cb44cd80d61b449f186f2891b18a430984b122ee193a229c035006600e42af85010b2211b21dcc0370072171c2d3406b80d60a569f188d680d70ee437486eb092601ac01a803900de0a521dcc6eb0dce1ba4460889911a64cb44538533119e00dc01c84ab0afa1f5c2d385a90fd6171c30893da873b34fc64581811b750a5633886990aa613f213acde905e637f2137c67909fd074e33884fe832f19e427e40c79a824c646de40b598aa34d40be8d1c814305346af4053819a49bc94940518f0a0e6a027c08101a61c5ca01403b806e00e401d85a904061804949404d8c364caa01dc01712de17fc995400785aa0d04a0a4003818e186c001400581d64d42001c03d19b636840018da501da074a001c0031b56028401d4003800e00146348003018e00f466d80411b1e08842cd859d1b3e3634223885f04aa364407582cc8077001c0028c6910c6224404f884c800f18740634005818e187401e920519b5000e01e8cdb000631a407380068007000c1278197007a336c0208d8f053236440638009000a013c029805104aa36348d182e706060c242d08d951a2a367c78491250ed6027c81640078006093c01e90e319b5000e0cb80c7007a336c0018c6901ce021c13b82950169000e0cb803d19b601046c782991b220a140638007000601340278051057a45e43b0875f0eda1d0438780a5007634540c38d8b073a3654784912f05ce363413a91a28077368413784430082363c0fc820303fa00f466d803b006a0ee46d280ed090a01f426683f507f2151c01091f28773111c6d484f71b3d09be20a84131b4a111c6cf41978082363c01e8cdb05323644142800300a236641dc826f1b16114c6349179030a)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac22442fb85f63b5a80dc4d920364fda4edc9db1779112630987eb0f4211249eb864ea44b1a7c8474f5d9b223d72435c16101ee21aa90cc5c90a09484e26d854109f947f635f84b10856194c3fc8f6f279e1fba8fdc41b222947de0e481e88f7710343dd51f38cf213e28f8c14b029e0544699400f82920bc400751ef81e6106c91451dd8846134a8e5c57d0f5a15fa2dec5bd1e6d443e03b938e9bdf129c3724dcf8c8a443a6d9c6291cc9347e0b783651f821ffa639cd1f1b66061c6394d759c2a35d40bd8dd89b8733946f7828b1be934ae6e78d2b05e2370a7c8c2371f212c5611884b1162947264c08b971f222de28dcc1a9035603342bb51b589621b9269bc18102fa34da8c7c5951ac945e60df8166a25f03ac03e5125a82e05e2532c62914c943be11a8f90a1d71a4c7f950e5886e18f424d4047808e012419150e3a32606c40d580e900f9432e3e8857ea1871f243e687a11fda3efc22692e50c922fea85cc049044201f2853c34b1ea5381e0e0807c9a8733144158fb090fb1e847b786fd10f913160c6818b1a85130e26284c300f92da65b48c831c0e063469b4b6996d2062485350ab8c0217ec15550a18aee067c4534b3d896212944a449b7894e2cf45998b45136e42363178d64a00f25b449a84a712893e166598d6d030e384254dc07500f60b323e5c6930f9500d601a90a115a900d601a8aa109562a6a6b2c37d1ac93256018802f00563252779d23320a939960b793828db305bc36c4e33a42e48640bc4d65846a185c01d4cc59db23dbc0b792910ab217dc7794cbb85ae0e2492749db90621bf44ed4c9d8962430a5dbc37b10692e967198e6505e235925b4cb691ac921f621586130962401c2ad4825a04e172432e88248c6708dc1cb83628a0b1a1c7a68795211a16b428286a68b6b0dfc4d4442d870e1b9c43e906d05ae3e148c2942f215e0d0411786010c1a0924125925103a205a482f86ef23124304279812109da13dc1b9904b0d3e42ac2da842d11722e245cb8969144e27445b18b91005212c4159809f0a6617241de8cbb193a331420c9114885b10ac2168633147228bc0958a1a8c6710ac5d289e116f22edc30b84d90b2a18cc7a24ba588561afc30990b90566422c04f84b104b64bec5d250b993b204ac4e350ab8dda0e1c8c486ef0dce42ac594487d8dce432c43e8a7f070e1bbc8c48f1b21822a245308a9714ea04ac54950ab88861b9c85c906d234a4124376816913ca2e6c87188cb215628f285cd0cb0dce1bb454b489585ca05d41b745b5849618343518895005237f482583cb0b46465c1de85b50832178a216c981085a42e484588f2a1c7114446584b11651432e1738064a153445403390a89c6f35b41788e369c7b3a1c6be82f31c7901961c3919d0dda494c30c8f85230a42bc768824b255613ac1e590930d3e4acc958806523de00a40868322a17325cc4c084b1127d42de4f091b9136942ae215908aa153411c6ff9115079e407a853cd370316315a851c6130962195a7a2c6bf1e89422e30a86bf046218b415986530ff23dbc9ce87eea0c708c458a5061a5ba20ba827c61f0c42413c94186c91d09413e3648cb0a08f01e4830503d8c2612c49ec503b88120f0a4b7c96f0c1a36540fe9292a05b14cc79e85c90f593de61018f78a0434edc27d4a31890615da129c62f0c5228c2000c25301ae084414682bd0002472a803c58102fa4fc2802c4a70e151eb607186ab0d4e225c3d650018bde17ac9b946d9a076232236bc8c90dae1b647b990a28e5f1f243e68fbf17f51cb616a830a801b082c3968719017a002c006872e9f13034c9858bfc9ef318f486883ed019a0aac12382431d8200a409a90a4919b05bc46648c991921bb4418913b2156232a1b0c66b06c12326418913b11923de477686d90c6e28dc5a78f8916ed3de641890a6919320c485388310db220c47bc8b7310623de451988c90c6a14ac5a44fe391de245c8ae89289fc305448fa4fdd84364c3a7e4c39123113f1e1d191889eef249475f80cb1d8110fea0b8ec087e31a7c31e874b1eee0fc4100813b087e36942964fc382763af4101863f214a0fbc76080c926d53eee04f87a11fda4ef42254f919f6a05bc9464c4b838206fc03e41ed989650fc0f64f839df6126a7bfc2b325953dee35f93f29ed703e48da83cd09a53d9e092802303d13d2e6c783bc9e3f186c363860f1eba092c1e480289e3742546fe8edc9e0b00ac0188f049e270b946ca4f0d90323d9c8084f0983d62012782c4b108953bce33583649ddf1fac41e93da9a271e5479e4731828633fc3988f088f531a341eb8631085e13643d4847893bb05140a58d12800f001c4ee4ee9800e3ba2771c00720c53b86003935c9d93001c9634ec1800e43aa75dc007200d39160038ee08993001c2644e39800e3f1a16cc00705b1385e00392489bff001c7604dfd800e411a6f4c007217136ae00390ca9b4f001c8544da5800e4012163c007058d36860038f4a8453001c1144d9f800e3f0a6cec0071de536560038f7a9b23001c7b54d8f800e3e0a6c6c0071e19362e0038f048053001c014407d800e01f26c3c0071d91357e31b8ade8883025c2204d558d8a4d32295c0070a55347615491009a2b190c31d820499ff050c0944cf58d32503a441c56b110533be06b944e99d3040c8e443678d16) (ReplayFast.packedGroup 6 0x2cf4255892e8127139c963903317661b7c37083a307424a8c95e86c503521874688933104fa099c2cf860f0126336213ec61d0b5209f488183cb04823b02963c4e70b0e446436f86e107464a8c95e86c503523f448d4861d0b4a0f2c13392fd0c1d0fe620b83f8a57b0e1495bc6c50c3a4bd282dc26720b54a8e273858702b24a6671a8553083a46a2939c15f1fe54086975933c89cf1bac273827704e6446c88c85a489cf1bac88d911909ce13d48d444e78dd6446c88c83a1073e0e34810867109ce49ca810c6eb073e40842a9807702b21a6c88d90750c714a360bd8d7aa4e71b8c2fd860704fa44bc0e58322a2a7139c8aa511d830e312243bc2df10ed2d2e3148b4a9e970a8c15380490c1a090c1238e4a9c9b509c0144e2b9c5639341788d529e5309bc1934eb3a5d648e274dcaf708a1392e7a580289c6b1acc32a41cb82b219542a9807b083a44bc91781cb22a534d63598f9a9a5f3a6c1448e4a850f0944143804e84eb09d46978d3305da34d26aeceb31e5244726a5cd4b1aba359c1788e349a97357417782ed1a95475e30a93c49ccf299c5468a7d0f5229ca718c14723ad35767188d5d05e6399a676c043008200f46764f9b884a3e6a0e9d11b03a613fc37184db0bf644642d150d7a03e109486b526f805a00c40158c5899b33cec0ee84ff1766363a06fc5911a39037606f80dc989f010c66c4a53a69e12ac5294b8ba0662e2a24bcd95092d037e07080de81bb037c07280dd191100be016802f0056313a82ed11b0b4e16a488c85fb20b914560b2822524de195428a84db062a3552937d1a9225e4cca7dcc4171f7114560b286b90caa14542e2526b8c02502a91cc69b0c7148de04280bea42f2a6c8878552a3ff1a6c8d88c2781ce021c61351eb9bf21934712512fa352468a0e7c1cf0051435e2f18227265d31160708c449f3f3e7c62250d38ade1a6488d90d29f9705047e581b8a1a70a6c2964f9f81ca3e7a6fac10323d5335e01f8cd69bd7012410e807c84eb09d417782f11bd50f7e1ef852899af00f466b40a1a3e20282672c57b18bd338e62c8c9b880e0f0a623c045225d2e2e688933081bf037c06d80e31935037e63e80df1be9195e6ca8b8a81a7195c67180d318f9310e6238ce501be03646214ce59912034c6724c4781b6038c06a8c4699e70114073807c988b435c8698cf297af106c5eb465781b603546224655884a154a2f2c6570bca19525ebc0f317ad46f620f83b30baa0fd2389c0830e2511c62fe860908e11d2e31f874aa1772ecc0ef8d8ea10319cc3a583cb05b140a60228091039307246c74f9f81ae3392778c04b082601f2759c14703713ab6756857b1d65336601e8cd89c0f035c06e8c429b774d0439b4d11a06a0fcc618c3bb09fd309e83a80ce97cb0d4437940bf817e1c549514bdd8282053c6884bd7a42e48da19fc031067e1dac3b7878d24e63e7a398c28d0efd135607984d48a47040c39841558d360b54192400982aa00245f643c1873e0c9a004cbd70c1217f436386c30af230c42bd8c35187215942788443184a11bc2038009184e0ebc1e0878b0f0e1ca4393911d17ca02240bc810d23b62f72004cc31080e110c07186c70a460ca435986b7187a301c10c800917ca1c8e08692f88013051c88e91d70e4600243c783c08a472f7407f86c50d861bcc2918bdc97af30c45eb857b186a13cc61c4bd18aa6140c590c80b217648e2194c4170a3a05642a941558af230c40aa8329164219d430486030d860ea41d38bd10832107c24b8fd909f2159461a8c01180e309422180e5042a054446b4bd18d8a19bc36186bb0de52c861948c310d8615e41d483a7074630d46008c07183a1034072821502a230e42b28bd11642309a5e8c4430086235c61284f708ca2f5c5e6818d04ae3bc2590c57918620ca461a8c390d8605541d483a70aca110c603815118020854072840d0c12180c590849d17a20fcc81a803d075a30940189028964319dc33791bc865315e419486c50d86153c379432982aa19dc337857922161adc590832902c6381a590c6b7180e1acc61e8219186219dc3378b21032a066c5f28bd118460214192821d18021934a164b218d6e0a0a291c6b7180e1acc61e86a323d50a0e33b866f064d05560aa83a3183905566dd81950d8a1b0c2bc815507520e9c37986a31802301c5f28bd705de08544498149050505566dd857906ee148c0aa86750cde2c841d386c50cee19bc36181c1234e01f4185822725be1bca291c6c50cde1b0c29186f3074e152435d45238cea19bc21284190a4536ee33786772101055633a866f02aa058c2934711874e3d4a051c0df0dee1c1438a8711244612940514c8b991606146dd4dbf991e36fc0c28e109f9b37c41068e029c5f0bbc1798e2e8eff06e47e680bc8e4b4b3c772861b2415127e10c931a87bf068c29143818a0e47fc24f83de8237060c08d83590e4a1dfc1c05071a0e200a2933c619256e407a75dc2dd1d7539c67278e710c9a39da407c0b50316203a57bc8cb096212ac57b5079a0f2453a789d017194a46747894fe99d7a4a5c81a8027255531360c18185189902d67f480b4801b0a2c006525980e618e292bcd8f09f91f0e29987c327ed45e61e38028826304c48bc524f9b2211ba24ac8ff120223e447d88fd092a240a924c3cb0b4d48ce20d84d4a453)) (q (ReplayFast.packedGroup 6 0x188c13f459d8bf64efa2cdcc451f3d003606b800c81bf037c72e8e0e8b0f019c03185528a2b08547d040c7844e40da053c0a7018d0a3e2ee807c84b30a3c12c8a411ca913d69c48da0892b0a6419142fd85fa40da220d04b24e50f166bd8187197900168d88004876b0f141da8c510316354a1e2cdf318fa0634698400d828600321dac187031232621b9c6011071026621d809884ef34d476f409385ae0dca002c6eb04ee446c3748093000a0aa405c91171fa109de04980050dd21b142c386e1055202e4772808b224e161c374800501260aa405c82771dca10ec7eb42ab9c6a3f4213bc591238107966df80df81be32c40be8dd481bf05fc8b2400583ca037c0f280050dd20aa48a68277254611b213bd153000909be6c281871991079600281e509d245520f2c6eb03c9098e2208df883cb001484c81e5000a0e7c374807b0d361b8c9b682d509160c3a0f2c00521321b8436f86e9000a074ca1d839f07420e0c0f2826f19b2098a137c59b0b3a48ea0f2cb8b0d8a0fe47928159034e043c2a9841d26da0b547a581e484c7446471a81590dc21b140d4826309fe16a4814900d2175098e0d486e10dbe1b141da910304c642020e9c3a321310016375800502be38d427a86e9012601ec7b385a6800b1ba404980050dd63f44154914d22320f4434b861b1dbe11bc8d18ca2839735bc13b416598de17e40be8c5081bf162c2c8858718b9001637580050dd2446c88b80df02ca154c75c841d2029037e00281cb01be1ba404983ab25d6485a0e5c0050dd2442c1d3841d03a6072c82e41d3a21640cc03d8eb281bf50dc37483a3000a0aa481081590aa610740e940058dce159413786e70dc21b7c37480df01260f142738005034614541d59217034a068c13e807b05563ca4362852f2206336481b859b220a352c73342aba33a225412281770556012464840058dd200140ac8553083a49bc1fe83291c6a4cc413783c509ce09f406f8093034e310c2d185a70396468c1d290ab19da12546978dc3190a353c66882911ae532160a38d5d1f42085c6e3400584de0f1428a8093000a06a228ac6e10dbe1ba40b28e350aa6107428a85a6800b0eac0028322878b1b7c374910b074e067420e8f2884df1b9c2b2839f01261b9c1ca826f034e1b7c858426f873e024c37383950dbe0f141374c75a23a334a220cc9f030e355a137c3a301261b9c1ca86e10dd21b1463a826f06ea18042204c75883a154c0ac81a8888309bc27f84dd088250c41ba93890496363a220c36b0882183a62ed10d1d71316e6c891791c9531668ce889520e112ee1b78d9f09760dc2627c205220d313670d8e85031632f2523c5231ca129061488e3e91af060c6de42d985b20c32407ca410962291a179ce2b05e60bbc7144761a33a00a238fc03f189d1c4e32186412679122e0e38d1488ab32f40278d06815b47ac70d40a79fea34a40be8c608127024c2c584f1014e18ec88b91a8814f3ae404980a725ba116c056858b0dd201ec15484f109ca1b1436f86e10cf6449c841823d08aa05941708553000e019c72544558dd2024c2c5807b014e099436f84550756442c0ce90330c71115604980a709e209cc82b43c5834642c2053c6e901264a6405392cb0b1640cc2a9816509ca3c0431d84f10d8a0f149cb9056878b188c31d8bb30d2e1b14306887681fb34f40c68c88814f029c049858b253240cc37492bc816b203c05a8c4d266e345a053c0930b164a6481986e90aa6059409e910b00f60aa431d8bb30d2e13c427284f3049e1b1436683a1070a446c30e85a903ba336482d84550916159406e85c50886364407e9157050a1c4c3b081b90e721c3c38f878d014e047462c8c5d080e0f123b0cc5b0f1231bc10a87611bba235c6ed4c6f8bf234623c4cc6f030e346a3b0c7611a46235c69047618bf2061c15e8c750ec2101c3c44c5b82f605f462c8c5b18a64b646284713990a321c69c81810e2643ca69ccdad1b6a36bc96c8db6990f34c469d8d3325b234e2642cc85190e31fc63e92d9842a235a6b7d2d9196a061c6b752dd81264b2e2c586e70ac94ade0c4818b18b9445e359911880f701ec88b52a389ca455294cc0930b161ba4278911923514a360ac9238a4f7513417f9272a47709bc1875165831631e272ecc8d030a36f2049ce5d22ca024a87cc8f9096224027d3d3c11f713b5621b86231f4d39762ba8092851f0a3c12c410b886e3b52049c6e9012502be05680af2475024e36280932546161c36f861d021639749469298821713d408585a89cbb4a8c0498587074a0ea437086df21f241cc72e50f98c3a1b14161927b07521954031815903524adc87f9263233a324272ec61d0dc2161c3628fd1235216941e59397039611041da4d2f84fa12546978e5c8217057c08590f928994b1e8aa91a6a547446c95186eb012644648d4841d257b442c9e08552a5471bac30e83a505920b0c88d91191d9a41cc0e59238a51b05940b183aa9c9b359c0bd8dd09c27389474781891b0935162fd93609923363c72644e79922139c6a04c91a5c6062c0c48c6089cf4b8464642779c2635140c68c9081271b1427386df0126057c1c68ff28127139c2c382a90dc21b14049827704e6482c76f80b29a234b24688864d1bcf386c9468dde9a2338946f3817b1b090ed61da81a899b31b1497a427da00e) (ReplayFast.packedGroup 6 0x139c85d8eeb1c7e0e9412b82c09c7f124c71f50bba0460e940b3873ca047408c1d54e138aee11dc0d292a11fd643c41278eeb13a601d416590ab219a42ec15ecf831a0e0a3415e82171c261ad43794d079a0e15ec6734f839f06387a85dd2a121e23fac1658577049e11dc0d282c185821bca858d19d112a00a2855c3ab02ce3682849cd8323b236a2750d13f1d410d3626084bd1c4a1bcc70a82c7069942066c790649e2b37fc03e82231e2941ee8d191f7252538961d590570de536ee1098e250b3e37b26d1ce1f1a122f740dc828d1b751d8e32282a68e7b41743794493809a310c0dc87370e2a124c2bd8da32226341a249ccc124463422160c9d3219a0eac2cd86b51c4a085c160849319cd0b0610b8bdd03724bdc39e828d0ec60b046834c4981b6035462450758cde1aea838c67109f13cce1cb8f32a0bb47ec6ff91409d6b39d475a86a51d61416e495891906f223c2728c27d1ca1415e26084bd1b0d408e1a586f2a043388c0c48d82a02b4ed44d2837f1495404e30a88f0869b03e493082cd262e08741a64f6b9ed6132a806c6ad0cf53fd6835897e889f113c89d4feb81e643c2765cb4516a13ab616f86950cf5397e34a86389bef080c1914257a19a37dc12b8ecb191937de66082571cbe37da712cead1c493f4e88987369f3f2a6c88a4e779cee062c70f4f83831235fa7c0c41b082a0ef27bfc60f2416503270ac349068e01f24e9ce9d1d2e15ec70a49bf8d06464435449af93a627244df875f135d3df65638abb15421d7c56a4f318c524e042ae4f298c524e0a68bcb451755013668b804d1b113c5698b830a9dd73a24707857b1d093ace7598e229d9715ec65e4ec9847a00a2759ceab0af63ac2750d0f713f13a660a7857b1bbe48dc6834e7799824a846f14e67989a4a846ef4e5d94760e5c5754d15a7d6490468a4be384ce11d497a4bcb97c62fac0be8bca994335640c38ca09cb715cc99c813b0c763aca72ac6831d9531d663a8ce69ca32cf449c4e499632027c4ec4df19cb639241448e9896a32c942528b50838b36f47018d411bda07146f84e3f9a8247646c44e2b8802101c75147318e62388a714c217042a39da398c0d30e623982713c1f9064538765738a91106a28da70bcfbf2495381e1008028887f10fc1934df38d7a1a248118fb09bbb3b0c7734ddba07e1f42406c80d14591b5631a8617046a457436a8fbf0cc2404a6e1cae7072e28da686c13b27dd182630492f4968b370c5a284ab15f5332668690ed199101161d0804498bb1acc62e4dc389622d122ecceeb17f90bf60fd832284cf17f4304846e808b150c02286cd0de6370c34c86c5073e136c6aa856504ee186c76f85d9176618ec17e826710ed371e1d783ff07b9370e0228fd1286d36fe9029241036136de0a081b89b6b0acc4d4480d97622b64543880d174536b67608326948305d452040a1828e02826c9c6bf264936160a0812c99df18547bf429f841633ba104c209219d0246048829e9af71374a134c698d3642c25eec14717b91786104927c83c717840f1448b8436122a21ec43d18d10f6e33583da8ecb01043b24d7389ba50ca68dc571226912d630984b48e0f18c4383486781b6219a681c6c71c2d2f4634e8ec8968b2d142538b18808b0e7c02246dd872202e206ec043007a340a022c0dd008a1b742a183a31b261bcc3218641239e147a36ec0dd074601141c892050a3d037602280dd0a862f446c986f30c061b7493d4bd187461b0c93d85171a8d03761d180dd0ae201147c040dd874636140228d73014e09f406e80a70a8615042a28bd11a3635f25e8c0a70a3235ec5e88da29b274ce43794d8589b644da6b9cd730ae20e8c7c04d739ae616cc28f4d73884203dc269451f835214640d64493851a0af606b80c11fa60af2022c51f034a068404784930a86147c37983870a861bcc36184db011e01146abc0691dd116ce076914c89271a64249907522364964067451f8746147c6ab84db1aba150c2a081a30ae61bcc36186cb07220e3c87f937d0b660c8a28fc5170a3e06ba6b7c3691ea53576363907a9aaf04ec0d747319cea331c7508d0b029a02043984d5399ce43b46464d51809600a46c783b309fd0a7e14f8f149a9f3d6c7af83b89a8f0e3c69dd1a7035534e691291a69a6317ec30082a49a5f26b41598a049a5b389c6fd864d1c39348e69180e301c2396a691cdfb01ca387208ec1470239346e70e8d5d1bc1235e68d88d71a8205fc69448d79a36062446b4d1b9ad6383c0bd8dd49a33394c748864d1d0d345e0a681411b2534566f28d8302f6388a676ccc71bca05f4711450f8d161b4c7be850e983330640bf8be299b3011c6d04c7ba1ca31ea668d27109cd328e0a38d6089eb13d41d54447888e323264cd1a7035131ae86a922318d50f16849826f9bfa3d92056c26304de19341e280ac97ab2f2c5f5818717a9078e0f19120839f012c90783ed039d322689c8652990f3c8c1934c85912a46940924c7d92ea41141b84c7b886e44347c1846c98df041c0bc4c5d884a3cea629c4251e6131460ee85a8988b2b641bd8a8684df09bc7124839969210bc5c740d39072034a3c4c78902fa05ec62942f385e638aa5c5d1f70c1d29060bb82e3005105960b28fea85e70bcc6a882ed1a8d20e60708e068bf306040c18cb08b4f34b40c68c7a84ff))) (q (q (ReplayFast.packedGroup 6 0x58c1d486af000644f464384b91ada3a447358e871ca600b40a4840f201d0dbe1d18ec706de12ee88586f3083a407a1b7c6ed0752073c8c983a30382058c2a7807d06de34645d4436f897217540f09180839f058c71a81cf08423f4492f41cf82c638d40e7910b1f7210741b790a10b450dc66ca8e4a86df14bc002857520661c7a0e7c1631c6a07041d18199033e1bb437486af0aee1ec444a837106de092c63e8c850c0e183433c88c30936340c0e784bb0aca1c823d8c1631c6a0e8c0cc819d0dda1eec3ed86a30f611f6e7e885648f7744f425c47b19d1e37547348df51b2d1e165c4816f15b51cf631183948e432b2477d8c308e3f2d9c5c18b3f173e1a341eb901a84df09bc84a471d883247e485c44fb9b1e13ea1bacdfd06e913d68d1832d234640dc249c2250645124653d853314d511c603c807109a5111e62a88371925107e042942c818304040604339808600f4682432b8d2a423a0edc3230d2a42e435d40c185de510a000d253000102564a9896d126a1d7c4af400183b63b1c0ed80c100020cac76e80951bfa4194858432b9c463a348c292a1198e062c4b842579b1e419401441db81823a3400082570972175484c81230de60d440ed918106720d1488384f503c2176c102425781823a34060800112e2388c810818b020e4be466341b9811231ba060d2530181046e9c586d281830004060811b1d8e06e490280df12e6248c2bb81a7019a0cac23841b98baa383c744814f1baa33ec06a81bd0e6e1c5438e90d4823703040008975023615dc0d384910912095c25c8dd51d12365c74084471d09046e060800109261c7c2bb8135025e0d0439684f507561bcc08d81b90cea107c27c471fa34e12e446b8d6b1baa3a247078cfb1cf625cc491814b072e218a249c1a901830694060800103461c7c2bb8477092608741a0872d233e0eac191822326a91c7e2ea81a309261c7623b85768bab25c425ec9d706fa2b62060c0010346095c0b480c10aed12e66228970818346149d880c11459124e7448e0f029e383c6cb8cfb01aa3f4c0de44718912124474b8dd91d3a366c74a84478a0e1eea1b3c741162d0d362ea834486730b0c811432b872e2402160ce1507550af630e8c5083b70d040ed872c84d7443c1d540c195b22a1c5d882d1072e0302130c68716d9095e89e86f2843b275c4b8837f150d071634a924681832e1c1b38b6a817f09a41d540afa312115c05c4001a4a60002051c0f3015e4a0a017c8ef0a662392000c0c1005e3acc000821d0de50006000802f01823acc0d683ab01da5074280841b1c2900be2bb8257117603040d382570002408c0b3803d005e0e944e9857708ee02fc8d38153020a3c8c185811b259e037c15e8dbd1c36354c70f8e03191a021422384af02a200ac051928106423f3208dc2230586098413581db0de637a462740bf82ce0e94775847711ae02fc9678c43057a36f47018d4118d61c8444940bf874a11dc12782cb05920b0c05f82bd1b7a387c7018d4123e20bbc08d40bf849e059c0178477016609a41388265003e007403f8de9040a02fc0e242bd9886059c05f8e990102330212bc0c10aee408c12b84bd074a04bc66c834c84af408c37983a5208e417210ec12f1bfe3cba05fc0d5017e3a640a68e72837341d475041679a0e3422017cbeb005e30b2060d023000246e41d286f306461a5410e83270c72175498b40afa08a0caa026c0e319d100be2bd8c32800300040d18eb3005e06840268443015e50740a983ab1bfe27e437940af89ce331c7118d831de6342a026c1a103463acc663804d09ce50740a9873d075501367598e231d62342c0a780db010202fc23b84ca805f043404492c3230a05e2000c001005e0134083941702f2467484090b0809b00bc00082bd1d6500060178577034a059c0578001221a447c236847118f61bcc1d98413242a03049404001805e059c0d280af18863bac2bb847702d200041d2804d0372313437986a304ae39dc2bd8d07081a323466b8e03244600ac38c8f2d0eda084c7e683391bda071c173928684af041c0d293b10592095c8ce8177216242446ca931723e63f142cf80170935095e08394051b2a397c1918f2f0c7a16e424d41b9809a124c70d8c8d1aa6387c6738cd71c06103401580811146028c10c8dba8003274c7758169219a0eac12b87db1dae09e417388f11cce39dc2bd8d07000237b2057c02f02ce15dc0dc82bd07561bcc057801f097a130476a82c102463c52160d2871dbd02be08380ae857b06e41d590470e7906e65f28ed682cf041c0448179015e041c95090f120924fe2060c2fb262e3c3c19140af82f246748588d9d18b60f1c1b68a3124d500be0178e8d2042424a017c577034a11dc7098443015e139c6a993350af61bcc0178d0721da32f2017c4e7088615dc23b8d5318922f740dc873b266a28c426084bd1c4a415c38f81671bfe01f46648207044610440178704815f15dc7098437034a38fc060927101e20e949d880af0592059c77886f321ca397a060c5771c2638fc4e98eeb088611dc0d290cd0b360af41608f8306fa341c14680c10e361e141cc42c19b462774683828d01821c6438e87150f621cdc0dc8e1b1a82362420684b9005a0ae493f42bd875643344e98eeb057a0b0271fd2c3097a38941d290aa9c2715dc23b81a51c26) (ReplayFast.packedGroup 6 0x1312001c2cd0dce000a166c003000a2ea2130cef514ed09360d48489035502ce3418260815f40049c1402b8aee3452001c893000625cc04a83870a5e00ac2288893000625cc04a837712da18a43418923071e244c33e883512021b4c057882c812b462404a40af8f2a1a9c2e385c9269501ee05783912481000e44980b300f6000c1c387d8800701ec059802b11260aa400184f30f621b3463e407b800600ac1548893016601eca009241070e49448ca84e680f700ac15488930ac643c427984f1016605dc0ba858700f6000c36486cd233a4b4c20285771e260dc41668fa6816700ac44982a9000609341bb9189091e02cc36e80de8167224c015824d06ee123c8c486c30552161c00184f109e602d405980b9003e007412086210c12228c2bb448f912609341bb925311261b2401584f309e20aa41268377231243c43618003080a15dc32490d6849b146c3ac857711261b0c01582a90006229c24791890c3e0e442a9824d0f61154e15492051dca06a40ac855308421074966920a891f1cc436e80df049b057c2bb86c30d960e441c78125234e008c00e91b90352093424746dd8dba02ba453c6c30552161c27884f30ac61b3436480b5016602e400f801d0482228e6f490d68eb300ac449800303cb18240f2918927ca0e440d581ad234e48143d841e58552182439881ad243e351c0f2473191ae1b743d8460989e61b3439880b48a375014015889300f6000c3048577034a146c3ac918927ca0e440f48ede8eb30aa403d8d1d0eb246540af93df000e229a3acc2a921e25014361807b09ce0e441c786cb03d23d5c88c86498c7a1a7c97a451b8c1215dc0b488930056161c36686c90a362eac5b38b8309323de49dc93828a3715dc0d2802b1126158c68e82a921e213cc278806902d21b0c228800311464ec4322937525ea146c5b68adb17122c644ec8e49046a13643ac86e508564a943248f448a3726bc3149151105e20ac7b78ed90baa2fec2d184270a36126a451c9dd15b628bc58c88a319022f4c0c38bc693bb45444158f6f1db217543198a1d0ffe284a304c89300560aa400189dd0c1246249f28391232a3452304c9dd112600ac154800321e218249f5838f23292776449802b0552000c2b186cd21e21822451c6130c5a08dc01d8b89072e2da2449c6f300571ba4376802a90c7158c4af8741126900ae4b886ed005520de70d8ddf02fa32f2015c02b1761110636384408fb71a2c3448b648f7709a423747b1814e1b3405a45d595762a847da8ac6848727dc50e86db142500ae3ed800300564e2413741118c5242b2015c02b0aee1bb42a785510fb6000c9c485d502222b643d8816f170d04469c491b90c8a04449a180cd054e1abc3058243048e363c87a45d58dda17546d087ba8f631ec424c47db8dda1f6a3acc5630ab21d6458c47db97522ec45b587a982d21ea23ddc37709720d441d547b196d61ea63149383170d1cf69ab8edb1e6500ae374802a8e63158c90f81ac8c8f38dc73546099d1a13cc06745c398e634dc641817b18ad13166998c7f030236ba24acca11bf510169f586cd019f033c7c2436fa16a3b6c31940cf898a323c0c48c6280571acc00180cf06961a54202802b25721bb41b7842101f244546d08deb100a3fbc1d085d51e4625c47c284611a290dbe067800306de06b4015834b0d2a101495c80eb0dda153c6d08deb074248147f78f23016a25c21b7c00300564ae41b783a11e35101695c80770f510dbe34a834b019e000c95c87ba819f0d2c06741118aa2153c16340cf819e00ac00181ad23d23d940d581590d2a4ae437683a10a9e36849028110819f00ac1b7808f019d0dbe01583a100064ae40d78ebf021a0dbc2028ed1230a4d44402440582f202241d086950dda04442a78da086df00ac1d0869500064ae437680f105963c6c088c5d5183a23047c28970819f03ac0d08495019d00ae359834b0dda1abc3ed802b018a044407984c10aca000c1d5836f187249ea1b7d3eb0e6104463ed8003005603140d680750d5e0eac9e8929d1fb60dbc1b486c7070a0dac8058f11254100ae00186ed0d4600ac0d685b30f6100ae3ed80030d5e0eac95c852f106e128c07680f3099600ac363909502ee49ec2728d8f27d604444af89530c122512015c1af021a034403986af07564ae437686a300d250149108d91067200ac2e191ab10c60a8a015cfd9187a30045e68bed180e101410b802b1fa9170ea0285c30c8e081497a91070e79170e2df85c30bf6218e18f85fe906f000c37686a30f632ea43d88e71043238a473147db8fb63f44880443fa57210fa3d4c15926ca1ea224cc96d16ce12645d547db8aa2000c95c854f00fa081c37686a30f611eee034836f0342023c6d647b19752348c7388d2d029a0cf47ce81bc8f5305647bb863907da4c8238fcb67175644cc56a8a2915061a3441a4003874e000a304c7a912d517fe33d910309ca11ca155c28d05223902001c0030842058c155925e897707ec907449d838e363a0e7cd8f2129000e0b181cf1c6a000a24ccad517063d0451441cfa362073c002911b0a5e1c7a1b7c499082e01a491a8ac90b7612742ff860880070e8c1b78003112a46740bb84bb2216161c20b841d1c9617fc2d144bb86de000c0ca81c48007000c25d4721a03e1bca001c6ed0d460dbc0ca83a3039e)) (q (ReplayFast.packedGroup 6 0xd8451245b18d161af45338b3916a619f416884d90be50d8694b8ebd256a0084012806907760f241ca8fe9016e17f41b080b48007000c373803b12e113ee7b3850086e310ac7a2403b80761b9c00143619a7240646fb432d87e61f2204ac36125fd00ee5d4803b012a0cb45d1845100062e1c5b584d90d0e46c434d82dd16864e841eb87df0fca3dbc3dc84fb0a2205a409383c11d8d0cb600180950d2e2ecc16e8f871e020dc41968d8e8b0f410c6fe904a897320f4677432da23608040d1832c812b02540018ad9007611445c3816f1752230c5b586c523621a6c5a184fb0c5610bc3e487cd0fc63efc9d08bfb1746275c31d922522360fcc636936d162e069c0d18201247a363a04ac003007612e422891b116d62b645438b870d0e1364168867d02de039427d403b8dd2000e01d858712e6000c1c38094800700ec2c3800312e60e3c04a40038076244c4b9896d0c52161c4a9868b12be1b4c26c882d0dda161c01d897312a61a2c49182d10d7a000c228867d10c64bbc929896b06ee0bd441a890086df0e5c1b74587807625c2088c0e50ab900ee088803b085a04445d844fb96d62e1c5a08b428717331c3668cb2871318dc3a0421d87163b72088c03b043a161c27d8b6707124a7c08891a517422e0a27dc4fb007608742c38389253e46940bb918907123c9c11791a502d2467408886bd26ea26bc2d89383113e284c57f941f1b1e0acc21586c7285e48940e88b6525f6096a2d8d37507123c9c11786ed08a222b450e8b091b1e0acc04f86c7285e48940e88b8104b6200c23345af886e32922c3c21d00ca00ea2c1c2dd04de1a547e744fb843a4b4c01d421d96d62ea410e803b20da00ec27d821d0b060ddc1a080471e361bca2c1c6290d1628b44eb942f04621b4c30a82b303a21d54417421d843a2daa28dc3671da1087610e8ba900761ea47d7436787423d5210ecba909f60d9c10e81110d1628b4369882f1fda0a544eb436782220d9c5c344fba30a00ea267c6191f750fce30984ce83fb129c5df406d9ef225ba01dc06d000600ec56d8ad50dda11448a8882f10563fb43f18f6f0baa46241bb839107420e8c4d1829513ee158c43f8abb05ea07f40fb93a115590a56037826183a23b7a121d05909ee41fa08dc16f1a3e17c49c140b385a219f4072403b8a361144059806d000600ec5b687851712136408d8a89071e462458c92d70f923fb41c782d506820c2c0e891832872276208dc37b05a219f4072939b163246242b1839113b208d41b287770ece0f4476f94190a01039636093e8807701b401d838f24a600ec036838f2132462428d86c309da4894072837d230626ba072c06d071e0d0416a830b03a211448c189af01ca2d9c8998b830c5e3992072c2350c5203940b7938316ca463c57f40e596122c6c8ba87508077146c228806d01ca09ec4c8824304f62644059800304c20fcc01d918907420e8c2c181fd02360a544178a8314da2a0453187e3274107f6066864526860a9c0fe824704ae13ec09a810703510a5633e82d101661b0408d882f105a20ac3f187eb1db20a545b39133175e2e0a14ac7950cfa0b44360858702de0d942f485f510120a522c3cb5917024e84599403b932226bc11a85871506296453b8a810c524dd42ca803a8b0f02cc168867d0b0e2d9c68f8b828b0f1b0431493750b0e05bc1b287790eee3efc3f187eb0f2a20cc7b182948b0f18a45ac8b810b92141425ec82d22a10fce4c8811113d2262411a83f28487000c17a824287e70b4441a8a1d142605bc56b8f6284c320d4130434d82de2d0217ac69f1d7a44143a58f7908323f141f9427b8722115a072c0e5132209ec03685630a36114436486cd135e0d3411a82f5019a0be6162907b1d990bd64c88451016615dc2c6811b18363a1c415934f1db20b441b2816f170626dc584427b8d3e01b436482430e963de47f442438222090c1cb84bc81cb161c072837b150629b46d98a7681cb01b41c88621049e158c28d84510166000c1a6828504760b0c9d88ef904f615dc2c6921f03a2046c7438e8b1ca633f4416934f081a039401e876705a219f417a82f906620ccc01691ba869b02cc088871f097a0d3441a93908b0f01b42b1851b08a202cc95a8111097a0e5c85a882b1ede090c1bd8a6d14b229dc24cc4d92735090e28d84510166090c24c44bd943a39945094243897a098412145538b923c3228dc6ed00d913162ca908c897b3d6c4158ed9106a2dd450e448f8d3e080c9b643c587ae16c21a6c39726f618ca14ac89b113a2d942e49307261a119c3d793c70d4e08340a8840305290d16168921880db1bcc5d88ad917520d143ed80030c521b4c41787e3174601b479791070b8e4c0a036c34517462dac3ed8629000612e4543880d05a24514369882b1db220bc3f18f0d0b5e2d0c0f59293170e08bc036434595b20d14001834d09722dac4618a870d1620d45168f790aed0d161a58345097a460c25c43458d2a0f14001848f068a4db42e381eb17622ea45d187db0c521bec409448f891e0f14023800316d63cbc5d18bb10b8e3c345a193b1019a0e5475f82c50bbe0b1c03e81c12045123e34a83c50006123c1a2936d243a071c8c09089074650140d692051dbe1594676448f878a2032244c34b080b1a448b543c586961a44001916a86e31a6c1e242cd8f12) (ReplayFast.packedGroup 6 0x2dfc5bd8b7714e6271431486830cfa18548a8882f105a1fac3ca8fd11dbe50ac2af85c723464674a188cef263e0e840358a1883fb13640fe8bc1169e10bc808882b1ede15740b482e3a86250aa0fec6f105c62d5c5e181fd0f924fda0fec9e70c2a18ac7f687e30fd64e845dd829503fa28fa171c68b26fe20b44158f6f27ee1e5430d86f116a6299c33e855f1dbe50a481c91a3233a0b8c33883e5873e0c921b5c36b139e0dfc53e436b96c22e545ce8629167240444178fed0fc61fac4e78b990c2a4e845c78295144a07f61228fbc80c7000c0f391850de2018c821906d234a08bc0b48fff03fa2d845bd8b7723ae283c5988b7f085e2ef4417882b0fe23dbc9d38b0483fb07f426c836b085e15743e48f730fd620c48088bc113ce28fc5158b2a86d72d3c135cf2916ad07f659c81fd20222e720fec82f0fd6273c5128b1114562e52031c00303ce46140e18063268a07f47c980b5190a057413541fda30a0ddc0fe8b771f5e1d520fec3a106ee07f41b58bc109b21ea21b5c36b20de0f945a7436b89b218a47b1882b1ede3eb49fb8af883fb2e540fe90e10ee5018e00181e7230a1bc41b580630e3d07a6539837f1389018e8c2816900c613643c48f290f51018e8ce9185254205dc0ba86f1038616dc83491d7173a1a2c31487590da6161441784e70fd63c2c76b807700c60eac0f48029055a19442e392488eb305d48ce8177257200a43458629019e1b4c8d38f0b1dae1d6441781af00ee0eac12290170fd60a6433991591ae516de8c28b951da21dca1b5c1e702d2000c8c286f107420e7c1b585b70346069438f87770f1213643c2864b141e4e0c3d4c9e7165637bc5ab4777972a467c0fe464b8c7e0a9a2dbc1e706d60e841bb8003230a05a437885b70e3e1ddc3c487770f0a44ac507938313ce2cac5ab864b147d1dde5ca81fd22561dca2dbc1e70006461437885b70e3f2dec5bb8b7f16622c1438f89c48eab2cc450c8b050c9627122dbc1c325720e840bb817502d2461437887550eee16dc3c4cb4f178218d49c145b786d605a43c291292346363c0148d5d0b6e49223c2cb4b27062eec5958b57178610ac8024777972a0dac96081fd971e2e7459c81fd16211d560e1875902ee4ae40ba87548ee7273c5128b390c962c423aacd8f00521d541e584fc8eb3469c785807126791d562c591951921095e8c691bf04ad1d2e11a92e50ea23e2c3b988228933185411a816f093210ac04f90c28c9310ac6b2837d0c911cc630a82b304620972391ced30fe11c7e8a88f351ec11bee2ca8df2869b18ac5cd8b7d13ca05bc217872f0699079e00186ef03cd1b760b7842b0c92496a334ca051cca280a1b0c68706c1192e25390628c93196c08842938d0e2bec589836114c1079e14991b103ce0a4c0018aef0c924b445548ac3159e13647d68f73106212a47a4464983ce000c1498aef13fe18dc5618acf09b23d8c4158f6f1f5a3e3455441e7852646c400181e7052518ce0d78723035917f65e18bbb0b922f022f9c195231516b61bd837d132d12ee1f385db26410dc634885dd09750d8e33884fc83cf079c2b581c3255a4d9495c940500d204346ca8f791105079e7c686f10c92079c51f8a19144a28cc73241e7846e19240e185ad0be605bc0f38bc116fe2eec595862d0c2613642ca837083cf28cc7fd839702de08dc3198f59068220ac7b78ed9119a3ccc1b1866b06ee4e6c39681e7136517ce5ce8b95171e184458885f3072e184c2e482e70682353c15682b30bf919263248a3f143228940b793830c5228da324c5ad095a17cc319816f16fe2cac54c868709b2126492180b28c6705bc1cb86370d062edc56f8a728be72e745b08a7d0d162eda2a9c3970aa516b65bd8bc314762e6472e855382de357a284c6830d162b02254c69f0951014e34286270b924c342d681eb07a6014a1a2cb91068a29fa268c683176d12b634f856b03864ae416a936d248a249410081fb098604d46ca8ee289531d2c7bc41118cce198433481108527000c37584a916fe12a41498b3116e62b0c7d8863316c112a614984d117762d5c46a8aef17822e7411cc3d70c621a342ca84d9085e0d343e487c70f561f8c3da847f08f212b440c85090a22192c25485cb24fe336c6c98719047202f2268c4d1169e18d45738b9527020d32268c29300061bc42688ab503ee154c57544d180060a4c3788b4b0c9213448088f0d105617242f944d1971e2ee41a684d122a119267328b388527000c1498b7f16c22cc45bb8ac30de22dec8a8863390563dbc9fa42938526000a304c61320822c422fac65f0235175653e8bb714490d8626c816f01660d32149c6f106c20a4c5ab8aef17822e74315816f085e0d343e487cd1f7e2fec8c189e685270a4c55a8ae715d617548a842938d16070c2fa8293202220bc415875b1ede0d345ca869f26da080c0f5834105ce070c5128397046e39543ee82ad0bfb4eb41d54293969e1a7c9b683410c5207ac1018a0d072e3d64417875b05261f741568efd137517d65a99011105617ce7b7834d173116c654a8bb714750d86378836116ae2bbc54c8bc3248619f41688687173a13640b785b086c31a2c1b08ab50c6a1b4c2eacacf105613647b78faa8b6303941a643618b622d3c31a83608b6318a41b0c68b03861b4c416882b1ede16c41a68a7d176e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9244e288ab14320acc1a5826f100a071478d81a32346469c1d0836f9c9e38b41788d5884931bb453986ed230a4ec42db41e3849202a40f181f50dda0dbc5ca868b0dda41a470e8a370c6e12ec9c1436f8dda1a2c2fe84d50972293c4f693a506dd12e69bf882f0fd618a434585d51cca269c25c89fe8bfb1bb49bf882f0fd617f425d8f288bfb273c25c8a2487ef3f4484e88ba83c702a412493b10dda1a2c8c281e3057b3fd470e41e38c524ec437691850d1615747948e6502d20fdc82086ed111a0d2c0f18fd107a20af472f8d8f234e1acc27e410b87a23b7c139810a8be74b942f887408bab28945db8ace8b5b0b4408d44d589aa16b452744d586fe0dec4d342498dda09221e6c82f105621f44184249815207f41e6824916ee17549d884d48bab29cc2dbcb6114322b0c1bd8f3e84930f340fe80a90b6e09247fa8a91172a277c5918ae706cf0b448774249a6fe20ac7b7824914fa3ed452f4249a6fe20c437e882b1ede20bc3f5862904920dfc1b38fb5198a2aa21b3cb1109620d9c8b145b7a76216dc7fa8b951b861b6c57345b7a6fe20ac7b786290d1615747328fb5155115762ea8ace89ab475c3148b61138a2c14215809f236a12c42268663104d0f368c281fd0af2159416e8f87038a0d2c2c185f3016e469c0d193ea86cf15f42e382958a5e3cba054c0a90dda0f3414a8b7f0dda0d9c54c86ed173a1614261caef13ce12b6168823502de0d947e091c283eb0334322942b1dbe07d483d4367a33a50aa14ac6ed16fe1bb45e086ed072a0d9c3768395095a13543768585147e0a543a88f8b0985135637689e68987470c25dc1690b0512b63768b9c879b02a4376858503fa15e42b28b7f095a0f345cb8b1302ea12c465892831d0905d60ba89d0895b02a43768b7f072a0d9c0fe86ed01520ddc25683cd965613641e644ad944e10764e88b97162a2c4a1e6c9e7236a2f0212cc5df079902a637680a881cb05bc26c80c581ca470a054c0a903fa4ec41a586950af2096406281e306e3011c31c8c4b025e368481142598d2a065e2ef91a9083a1aea062d18507460e849d88a3f032e02a41a5869503c6011c31c91a7025e01f40628259040a50146ba92c9051a334c673817b19bd065e0fe8579230a159431180a927620d2c34a8371280a078c7e883d1256618e43598fef234e065a1b8c1fd0af215941a580470d2a4ec41fb81e31fa23b7c1e886390d6607748d39256815307f41a580470d2a15e431e84bb06e2312c05490231b42249433b82e105be36549cb8f8e81534104054449780d2011c0bc81351b5902a60fe8579230a4ec41d0849706e20d2c02384bb189618f434a8a3f015218742028f8f25ea46541398bd4815307f41b8834b008e12ec6258579015201f42a88488815318f406281a904b2469c09a8201014e365426a80a91aa2126a24bd0410ac90fde065923c87b313647984333816e4fec05c4331803e50aa192cdf91b9205f464f42eb9c064bc46b042d79ac2380c0c38ca683fb000c37781fc849706ac8d387b083fb02748d88062813b000c03181e703fa0272124c9cf138a1d044d941fd85ae15ac0e19043070641b484892b90c02092c12486f1112a00a41a084ad07562a6c1e58f3a82eb027c589409d8006018c0f38fff07ee4614378851b02ea28cc0fe809d16ee13647b1882b1ede3eb47c68b22813b02745398a9513da2a344cb937f0b92125a04eca331ff611dc17588a9114a2dec50c81e9138a2dcc33e861504620acc2ca85c9077245bc3fd87f906620ccc7a687950ea61fbc3d786a70e6210cc20183d9013a1e6a175c4d926fe20ac7b78fad05d63e3450442eb89b24dfc4158f6f1f5a20bc3f582eb064a185415984671f1a2c72192cf8d13650bae7c68b2683fb2d845ca8b9914fa28945c789cf0cfa17241bf8cef05d61fec335850482eb146c378817511962a4451b8683064a18dc8c841758ad6070c95c82dd0d3e24940ba85c70a3646140fe8a7313da265c9bf84979ebe33ba0fec51b0de2461424b8b7b1432271434181fc892f15ac0e192b905ba1a7c49281750b8e146c37891850d164dfc417882d0fd61e541928a3b19de278a192c67d064907f633e81fc85d70acc31686150cfa1a1c8b786510ff61fe417592ee87ef2a643788bc30cfa2dfc3438b9d09b23ffc5e0851b147e18b48c2858513ce185415981fd0bfa2eec328916f0b2a1fe43fb870905d71d4c175806e83fb0b742b581c325721a7c1928925103a05d43f581fc87db009c1fb43258ad6070c95c863d05ba1a7c49281750b8e1aa41978325064e07ec10085b9026a130c24b41758d3e3e1c990920f06d60f9c0fd8175026a438a1b5c69f2642483c1f68e0680c7000c375806284d71d0457c406b8d2218fc98e8f5c80c7079c00186f1230a018c0359043070641b48d2824b112a05a42db826b085e0dac5bb88cb178213643e28bbc86d710bc7ff8a0f06d62dec4e28b7f143218548a8882f10561c7c78e436b885e13642ae902b0f92279c46c836b147d09ae1358b4e8e3f3dbc9ce426b84d62cc22dbd043049641b45ca89cf173a2ce45b088b7144a4044417836b8fd639140fec5c719dd01ae00181e700c64614378836b00d641a40fe842f0c56161481581e88b0b2a641bf89e683fb299c1bf89ba80d7000c0f381c30de24614031836b03fa) (ReplayFast.packedGroup 6 0x2a68d88111015203940f181fd019a29d44c68a7114de29ac8a8882b079a2954a128a4506fa3312066c11b02ea187c0ec837f284a07d434180cd09762afc314861522a2064c41740cd857a033425482f883eb2d7c560816f1a863bdc5b884a9142d07664e189bd13824544415918906ee0e1c662899e82eb046c0fe817500ca076434181f509760e2455f41f596ba0af457e84a916b6172424641d996be232c5608b0302de18a4215872f0ab505d64e189bd138212e44d5411b938e10b45bc84d1158a0b4411a8b6302de0d943bc877b0fd62eb458389c71fa250ac76f85c703b233bc83d8a1a81cb044405480e503c6046c0fe817506ee1a2c0fa84d9047e40fc29987d10afe15f40bf84a31e524e0c3ff901510ea18dc3e3919d112a27ac3da8d952822373a0fac1f502eb0dec1bf837702ea02bc8c48260815f1a2c26c903f102a1f4435e85330cfa02ba130c7bf136105d603289a0823705d40fe80a9022203940f1868b08ee07d426c903f0fa2205411f85330afe15f408d8443284a0984525887310e217d43d642618d16136481f87d10a6615fc3a886291e523994815817d131617dc2f3826104bd046e0fe80e50d1602a408881e302ea07d426c903f0fa208fc299857f036a06dc2be879d0ea215e4032811b050a09bc3148e65101d09be4c98a4b10e621c452d82350e964ffc8178b1a847f13644ca88cb236a18a452e9425090107d64c78a7b092229e4314937f15a618544178a5703271fac174417583fa02a408880e503c6019411f867d0a661a2c23b8193088607d426c85ad02d640fc443888502e907d60fe868b07b607d413743db8cfa14cc345937f105a0d163ca8f70832707f4054811101ca078c032823f0cfa14cc345847702360a140c984d90b5a40fc3a887d1102a15fc2be86a70d5606dc0da840f043205ac4438885134a2a947f885f282d71a2c29984d9207e205435387d10afa103c2e4816a8327033433e86bd068a2b2c16884a9058a064c83d862f1f6220b428283678b8e3d5a1a2c5330d164dfc569882d0f2a1a9c2e484a9161508fe03288cb0c524dfc41787eb047e0d1481585e705d10d1641787eb0c52273430a82e98ac60fda11fd37f105e18a41a28e65139a2c3c11a84b1099d02be2bf86ab02fe0ba405741758fa220548e5416b8d16136481f87d10afe06d4314937f1e5240ac83b882d02d610cc3da83da81cb044405481fd08ee039422181e3085a05d454b887b10f229fc4cc8a510d0e14cc9f68cc502de08d43d987d3102e470c86f857f0afa1f3420081b7036a3efc1b2865f1e7a1aac3d685cf23e905d621684d103fa05d433e8533107a158c79e881f0dfa15f425188ba82eb2e6c57684ad13c90396054811103fa078c2168367047e10b41b3867d09a214cc34386c30af205d40728249018a2e5c589841d0962289c827864526464d1c68e8cac82eb05d406289a9013e2aaa062c4d901890396284842d06ce19f426886870af20aa405c82491a3a0b4428690b7046a146c0728b128a3712c48e4450d8d9a32f2284c42d0a11031616880c48a130d9c33e84d10a661a1c12482d10a1203940ba40c582de0312284c6c3269202dc05c91d1003e007404580730d9637a4958436796522a5c5cd8aed13ca0d9c268d3ed0b6912ee1bf823505a205bc3ba8364888b2b345db8a22843b05bc059411182223f2410e42bd957228442688b5e84df2b2c5db8a20843b09bc0888443015207f423b9185276208745398b7b0d062b0c5db8a18843b1a2c15e868b0c5208742ae8e65149d08769bf88310dfa20b43ca87b50c521a2c2ae821d09b23ca4732902b21be14cc9d7867d20ee1434285816b111210cc200857f0d56050c81683da84df04447e4918501522dfc54c927515de2f0c3438b9d09b205bc05991c2847b20f46894111815207f4088826f2762046c22288cb14de1a0c11e4445871211145388a6b14aa12e61e69150888b18a41bd84450d062edc5018a11079a453a222cb5f1606285c30986dc8713142455c8a9d079a3e5a08dc4450712046c53c855313d5046e345837b05a22edc08d8a2087132b2c552838913f511162bc862926fe20c437e8445090214cc9d78ad3101e399452b4481949a399453d4445a6fe20b43ca87b50c521a2c22285330cfa3cf456985c70b9212045db866889032a7c0fb90df07a64c82222c68b068a2edc7328a22868b2b343a08aa684df4b4c0e2423d957e2edc50a421d8b622baa088c0a903fa08740f193b1047a2df453a8b6316f22c1c5628a1b0cfa0dec168816f0856184c11b862d0222473211ec23d152e08fe53f8a930256298211ec24906f608f45898b2909b205bc34380b30ab108f612482d106f60e4431086c304f608f451c8237239108f6124826f0cfa14cc168837b0af212c4309812b144e08dc316823f0c7a08f468e82a909e213cc60892d51cfe359c65684450302473211ec8b91d06411c240823c847f04ac3608b91068a172411f423d8c7a1a7c30792f5047a374a240c4811d1508f6120823d21ce363c657867b03023c8c6b4426f85a20dec5cd8f91147909265688ae9155604ac576423f8ff640f210ec23f043a078e05481fd038b15e437940a983c61bb45bb86ed03c602a412481e9038a2d84561816f1a863bdc5b984a91431071628d86ed03c629cc05481e30dda)) (q (ReplayFast.packedGroup 6 0x386c3668e0a815315e42658e1b1c3e14cc57b407b895616043e987d11ede3772035d03f2195018e64e937e8057018c01586ef007500ae2bc80630dda01ac054802b16be29c459788cb085e18ac03d86e72312158c2bb837707220e1c61b89c31582185411a82d1117d01ee03186ed0056232c03580a90af2132c03d8b03165e12ac5af85790aee2df475583cd0d9a3b9c7438f8b018a3eca015c0630af21bb405480b30dce46242b1857707220e1c1d1839f00563acc23891091c463ad421191111dbe3d9c66e40b380c602a403586e7016503364de809f15f902ce05785790aee15e42658eab0d9a3a1c05980c50b021f447618bbd023503160bf818b0312378465f8d7d21e201c478540b3885a29d41bd8ac4815f02bc57884b1165902be25590b280d702bc06280630dda01ac4658a7b27ee3dcc418937f0dce2a5a057c0630dce07f429980c500d602a405980af019a02bc3e18a7e818b018c37380c4819b12ac5a840c583fa15e4054857700c61bb403580c5119612ac066842d15da0dec1a6839104f6163474340cd80d607f403186ed018a232c255862b21b615e405485770d161b4c417882b1ede4fdc06691890ac602cc1d08391070e14bc29885351cc2273422282bb0572044417a8b8c819b1a2c465862b0da620ac7b793f7105e1fac3d584ab0af2132c5878c2f085205d43098722818b07f42bc80a90aee018c376806b0a6602cc26580af085a09241bd8293094a3aac3668e86815f18d45d380ae816707f42bc80a90aee018c37691890ac60e441c383a31d6200ae30f8577055207948a6802b020e4afc0bc40af8a661c5c2de8b0c80d701ac03dc6e700c501ae03180a900d601ec534806514862994732407b815207f42bc806b0aee018c03d86870cfa02cc066816b015e031455840cd8d0e136455b80cd06f60872059c67d085a0e1c9699189268a05ac057838b15ea027c4dc407b8dda2d5403281d9156501ae03186ed03fa15e4054806b0ac646241d180b30aee3ac471182a903ca465403d8cdc816714cc59b406b80c607f4054806b0a6602a459d8af315a62cd2035c6ed166d018e0598a73016601ac054806314ce1ba454a8a9114fa071625587c2836f3a1c2bd8e10816702a403580b31662018c5b086e9038a2dcc5bb8b7b0d0a18c421788a50956172438383d503c62b0c1bd816f198a4fd439787a70fa61f7c3fc847b0afa160498685e50a7206dc3b241e396f6172425586850c62165421786bf0cfa46144e286150c9e1fec3fc87f710023d343ca8f6f0fde1e9437e930d0d5246dc119823108f6160410681ec838b2d842178b770c56071456182d106f605bc9fa872f0f9a27147df92b526a628620e2c06316c21a5c5bb84ab000a446c31d842f11561b140e2918505ba3d1c4e289251432422c8318169160a0dd480141c591560ddc0f4919d112a25d47ae8169160a0cb48db40b380d602a4059806303c61ba40e293f70f921f1c3d587b5047207d4573906b06c2232a0fad3f71f161f443e68fbf0f921fac3d5842f0c5612ac9d7847915d60f4c1bd933115c6171c2f493da838b1ba403181c5172a018c5cc8b8f0cfa14cc81341c58c761a5c5ca8b990cfa12ac9d787d70faa0fcc3ca81c51621078e03186e903c64fdc3e487c70f561ed43ca81f5047308e45da8811119508e6217862b09561f0c23c83d7177107d60fa88cb0cfa437ca048f3c83eb1fac3d5842f0c5612ac3e1847907a64cc42e393db0c2a46144f141e3973219f429981e3171e409c5ca41e38cfa446c5ca862b095646147a389cf144a0dfc30a82b30ee6194c11e87fa82230ab43f187ab07ae22f4088847d008207ac38c80bb05161c14151886c82231f8c3d583d7117a11e423e8431240d02ce03580a9167213640888ab506f605bc8e186e916a61a1c0594111969e018c3748b53167204ac57c85330d0e078c3e3811083c719f41a241118222470a035c06b14e601ac0548a67153240444158f6f27ee29f20e2c83d1e79046e8a88b2c80d702a4031806b0389039605d8ffc80d701ac072811b15860dec0548b3103c62dcc6a18b6083c718d4168837b0326495450c4193872e385c9e9411b81ca01ac05480630af215dc0f1811b2082064a0f1cab5167207661bd85ac82eb4dfc41886fd105e1fac3d587a10c6a3c148b188d306223ff47ca8ecf1516102c021821701ae14d48dd40e596fe01ac93a80a900c62bbc46a8b57173a0b44261816f085e4fd466287cd0f4e3efc9a98365147e08bc2f882c301ca2eec11c8bc081cb2d5c3258bc1017612ac23d40cd956e471459d406b8152018c2bc80cd00d615dc5988b77023646144e2861520823fec7cb8eef105d01ae031857900d615dc0728175032718d40c9883d1e19064e5c78839205505d6031811b8af2046c25293c281cb01ac59c8b490c5e03945a78f29022305a44ba82e281cb09ac59c406b80c615e42bb811100c6404441787a100d641042bc80e50956046a035d01110563dbc41787eb0c6a15e41c290bf209a467444a816902ee46dc45b8b95148212ac3048653055a046c7ae806b18b635142dd8a2507c644446f8411b89961594755411196722d3c314874120822be2072c9df15162c8a066cb7f019a02a45dd8b57173a3c243fa40cd96fe02a45ab8063173a4fdc7c587d1178212ac2be852f0911) (ReplayFast.packedGroup 6 0x60422b826103b21bcc0c0828e812302440154261805615a4012853f0b250606015839f1add024609d86a1087d0096149818101220094125826103021b0c0488025005601a4a0292b90276505c6d28ee8852706043618091004a00ac860813b03564be435090fe851f4624950426f835e06b409b92f8830309840c0423f8e3a16e43f0423d847a317c0be8d26847b061c0bd8c76810f08fc04340a1814247c411e42678a4a012c34e826f03550606015813b0301092670682671ba5060612481d90de6162c012802b0a4a012c048941703561a840c04091804a076401583a30492163c37980912312487c9bc8b46812300ac8608091049207642c786f30d921b0c1d183a900560a3c6a286a125e90a3e0489405049207642c786f30d920a3c27892aa851f0e9c012802b01cf1a840734091805604ec04841e58a5a06c624281e4812300ac0128249037e07041d383a9074607642c786f30d861b240d886a121820c8c07392030e3a13c4003912f03f209e41f48091053909260128249005508e6350823884df02240c04261a18200aa124c13b0f9508f67008149029a34fa11cc08921820606a028dab026e05e208bc5db051d039e09d80b3a1923d4a043ce4d1c15009601585690ae2039c0128199010e15940c0943b09961b0c26d8239022e02ca11cc02b0ad2021c26d85650d921b0c01284f31dae08f2119c2390312062c67240e7805615a404385650d86136c01280e7022f022495091d125a6355a073c025034606940cc802b0ad2021c2b286c90dda1b0c2b884cb2876076407382330a2e13cc2a0854509e202cc74d82490d06076412483a50056136c28190c106462a3c66c92f5006a045c136912f106a09ba119c02b0ad215c40438565287600940cc81a501ce0e9426d86c90d8608cc11ecf0b00f2068c2b886a121820c8c42692f500d216ec1fa4233805615a42b88199034a039c1d284db0d8613f407ec1a30ae21a848608323109a4bd42dd829a81cf1bb426581d900560eac07d832f1dae02cc74d82490cfa1a0c073852f0a8215143558d8d102a0a8c7618bbd0da63e5c50540e789960eac76b80fb0056136c07384fc816702cc95b80fc81cf0d1c1a48ef1109900960158087004a0ea4073921f0579039e01283a9074a00ac2b4808709b6159436486c30ae250ec05a91a709e606a48f4832323c62132012c02b0ad2021c2b286c92876009490f80e70a8208cc28c91d1075648ac85e920101163c5c1914233874e147a073c087004a487c015943b04660eac2b880e684670e9c15e4025805615a404385652876009428c84f30a82151427880b503820e9c19190b9203d00960158569010e1594a1d84db004a0eac01585690ae2021c2b2943b09b60094073c19d037e070426d86a1109a321c14984fc804b1b0c01583a7271202d480c8025003a3ba2043c02b0ae215a40ec80870346039c1cf86cd0de61a4c2a184db07be357435d80690465039e015856903b2039c11542398af60982073c087033200ac2b885690d262264073919d112a369c6cf823d23da3b5c78583ab08e2186c76f87bb2855039e01585430d26021c26d83df034615c407380690471099e0be8cae810f00ac2b8856903b2021c1d1839f0d9a1bcc34985430d760a5c8d384f7035209cc13380ed23b909ce90282731dbd099e1cf802b03b21bcc2a186930d76136c1d1938904ce0dcc23a900d0582188c43b42c1805643041ca4297810e00ac2b481d90d9a1bcc073c3d123d9021e01585710ad2076404391a709e6039c2389109024a006c271858d0d2614a420a8f07189603b40d440e7805615a40ec80e704574624379411786f60dfc14b40e7810e00ac0ec856901ce13cc08b822a84eb481416191ce8457469c1d5802b0d26136c29486bb0832076476f822b0dda13d482082c306e108766d8857b1ba5045e35a8fd081cf13cc8d3919902b607041d383a909b6462427b801d0de61a4c35d852921d62e4c305881b04cd021e01585710ad20764043846108ba02d48f681c10de6477480f40878056045c232845b08d208748f6802b0ad2076437986c30ae2021c1d582750579021e015856903b21bcc36193890ae20e9415e920501ce021c8e791230582222c1f084e107790af609d81a8857338bc6a482ed1ab5087601581d90ad215c40ce81bf022e03bc1d3918904390a5e14b89a2822f00ac2b8856903b202d40ce81bf03820e9c10e86c9022d0a5e80a84ab1339045e2b886a1022e3d4c16f80470cf2364423784f10a520a4e14d82fd1de10876379869309b6150c8f685290d763bc42ee829a8167359c10e80b284eb0a5c8e7426f84ea111c0c38d0f199a17646c2426b80d20fd420a829b17c509866b48187195d09267658d16847f08fc0bf81891a4908fe6dc81831a7908f62a184db0d260f7c0bb8d0284733b5c35d8233a4ee0c8a10ec187195907f626d93a3265107d67028187195107b604491d483d3469c2798526830306049a741e5882a134a0ecc02b03b2078e2b991b1265a4a9c37386eb2672181c7db813b0d3207041d383a31cb63d4c1918c87221219e478b90d31b7e13fc23a856483b315cc95c813b282e06ac94490c1265a1a64a028069092e4b1444541818af2294c83e4175830235aa0b5c2270c362e2a08dc15b1fe5044622c8500818b2c342528b348167))) (q (q (ReplayFast.packedGroup 6 0x3e109800e815f040c09440a98af215a40f340a5a8260092050cc1917d50266792872d06461a7c99f406186821cb200ac3a30029014634d8f24802b0144012801506123b7a028c025071e014436286f280a300941c785650742059400a829d05c61b4436f927b0ae615d401d84cb219a274c0309205016e166c0b3807f051a02f4028871a80c30af441b80af0af602a200ac3a105c61b14030829d004a0e3c2b985750706005405080a501320b8c3628061053a00941c785730aea0e0c00a80a1014a48140d482e725920e7c37084590146166c6f3811105d60854124832901f6037471581e52359029601d856501724a0c6f382a9052e02a405740a18d8a1b7c13240998dc2449a030c39f004a0e3c05082e30aca00540b28c6d00c2069c04c40a1804a029c0d182dd18da0092030c2d522aa0554023849d061d0056012838f0c16005417f80a5021d005614e80a1208a181c3058601264600940878465002a181c3058601240a02c41c1839f03520b54303860b0c02411403092052416072433882c0802b00941c192f906d2005428982a8821f0a74050904500c2181c30586012646028c902920b0c1a00941c7846b02ca1bcc0d486df211e4db408783b7039a00a20b2c025071e0ba2050c3a105ea182c012838f01420bfc052c4ed0cf61b7c37940a1873e00941c782f505c60be416a8165059a085436f8565088615cc01d86d10b864e24306860b0c020094173830f0bfe19ec16b823d014240a4275807f01a649bc19a87690ed61e04387839b051a332c17e82b3014a31040bd8c3e85fb232c2998537114246b217cc02505d30ba437942f585c615cc01d85750c1a182c300802505d2029c17f86df24f64a0423984cb106e0af405785331d350ba60d18c6c85c7009416ec38f0de50b5e36f81c98c160c3c0e4867a85831834303860b0c020b548478321061e0a8c7bf429d871a0092149d1a718d10926022800483170924645818b02fe31da147cd8f04c501de91c8077190d09d626d8fe684e731640bb802884e31a0c8b686aa84df2a945928397140d099e09d86a12182501407e4265a1fe4be2131c3d109f908f611e839c84c327341598a2284af36d4500424d830e330a0f4c4db03d1092e3b081788473169c0c1818518c907d62dc921c83db0ebc1ff879907b907960f2814d1945079670181491a8107668d387ca837339a46e68185194d06de8b38564836307d46b1418185362132084c6a10c7103ee0168031199e35c420f8d2080cf06dc745402b9972061c6bc4025804a019c0ad812502121c4401540258056009445a80fa82eb10642944131805236941f540fd8a4a012c6d540fb81fa019c01281d90de60e8c9294091996205d46ea4067804a00ac07d8067012204c48d38181035209342d94181a34e326407681b124f211c426981250836138c27c41318122019c07d802503b200ac46b80a701e604c42a1914d0de615c41c892e6826303ec01280670122029c7f285008123019c012802b0ad204c469d88d680cf03ec0ec802b0122019c8d38f0b01fa411c23891890ae21f2c37940fda2ce00aa033c09101f600940ec802b09ce4b0c0798181037203f42b88f07222245341ef806709c2138c0f692f881fb00ac0ec8025012203ec27392c3030206e47f5845f01e603f48a6843d01e64b0c95c81ed25f209bc09b84e303c907b6520909083731a4c22b86f2830315a42c880fda57208e2048c0fb0056024437880fd234e3c2c3e5857108e103f6048802b004a22d2048c0fb03b200ac09886f3070e02448d38f0b020e11c40bc8571282d02460ec81310de60e1c361802b01f603f41cf83a1004a098c16b8cb7042a09cc0228091034a144c089817900fe50b463a4131805603ec1cf85910ad2039a07ecfeb258603cc1c8838525f201a409b84e301fa1bcc34985430a523c1c29340fd8ad2164425f84c70a4a099c1fa40fb804a00ac07d80fd0262037c46b91a7035228d413a413181fa03ec012802b074a04c48ca8cd10302152c2a48cd8830303f40128131232a139c07d8cd104e209840ec86cf0de504c607d83a501fa098401281d9005604c427391a71e16136c92986f30d261f2c3fe86bb0ae246f427c413181f60e9407e8025005603c4938808921e20994164828f030204c408381b9233a095a098c69303020f7c0988d8b1579060633c84e303d903f61d080fb804a060407d84e70526037a07dc18104c2076401580fb01fa150c8ca815f0de6049436181090a26092a07ec39f01fa009401584db09f203ec8d386930a521f2c2b88405053503f607d91a704c200940ec802b0de60e7c36186cb070e136c27c80fd035228d414e42bd9bc633040be8e1e853b1a846438323109a01c41f491f9220a0a6a07ec4db09f2469c083817901fa505a07dc18104c200940ec802b014e09cc2a186f3073e1b2c1c385410a8a02440d281a301f638cc7ba83228123029c034809084e70094833802a8303098401281d90056060413988d7053a1bcc2a1802b04c2076401282730302235c8d384db053a1bcc349852909f2104c1d5835306aa33cc0d4429da312115c1994273830200ac1398391240a0af2139c18104c200940ec802b0de622d48d381a904e6487a14bc57b1afe05ec6f14181830200ac1478025116a0a4e76b83aa851f009413081d90de6) (ReplayFast.packedGroup 6 0x1bb41c884930a1a24ec4998683230a24748c1890d05a219f40aa84d709b20dc4350813b08a6346c7ba86388a1b460c0124509954e399458744938c8a0b0c95d42b7a306009449f41c98c5a12c40e4857d056b160415b82b50a7214dc7d043438436124a140cf191fba0a020f0c34303c21cb227acf3d218e3ec2273c69b26d9138e3f5931e89ab04ec85244d3821a00a2268c93d0dce24fa267d0ff07d9132680684190b72148480541cf8402073a166c4472105006600c82cc8273006409c44c780323f0a120c019048109ce00c82728497006412544c3803221aa147c019051d045e00c81168263006409844bf8032312a0e7c019039d12ee00c85868003006400044ad8032385216cc01905b1129600c8c5a893b006432b449980323d7224bc0191e35124600c944680db0064036448d80323c7a244c0191115120600c944088ff0064295447d80323b82237c0191d7511ae00c84c888d300646ff446580323e8a22fc0191b490b1e00c82c688b700646d044598032367222bc0191b29111e00c8d90888b00646c7443f80323c82014c019005101f600c807c886300646c3441f803213dc090924e861f470c2ad842b06e1011e36280252362446c37594130d364bac8aa8eb905aa0d04002803b26da3adc7ee8061061e0e8c94084ed1d66132c2ce8c270c65006600c804700491076363886e85af15b416b4413a89a0c32126ce21049a3602023c341008d103e3148c8888031b449bf85a087ef376c2be43f3a0c246ba00dc6f90da5006600d801907ee0fcc0bc938887ef216421683870dda21441fb816910924624423884f085618a483c43f7a15e21621f9c3a7008d0fbe31593cc87db44940d542cd859a41621f5c5350a621bda1f4c61b1e750f963158429094e11ea1f1c779105e43621efc4b10c520f76224837b8f9220bc2a3855686c3009448b4355885612c422442cd879609020ffc0f72465046e2d1806509ee0b32073c0e7231224d41bd894500061b9c4b9811b03fe0d54491839712be3bb4417882b1ede3eac333836119b50dee00186e712e6046c0ff8355124608dc1cb80e7231224d426d895f0856346c4b58ec506c3184c4b641ff8dce25cc07381ff12d61a241b0894506f63e4c0b4895f170a4d6a1bdc6ed12460d844b681ff12d6000c07386c308a21724a0980e92312136c434813b0d420b841bd8913200e132c29381251c7a3e6c75743618006212c29541ff92da212c00181ff128a18fc34e86e712e6039c376845122a246241b0882e87ab1f244178ee681cf000c860800312461bb41cf845112da03a402280e6877b136c8aa43b787ae04a209cc6a11f7a080c75e863f263a091c1f78bd11d8204e485243af88560f621cec41903ea16e41f6439b884642e21c4d21f210648121c0c48320690dee09986a10a8a149a1bac16f0db22324331866b1ee64a442fb85ef0ef90c5638a8745289202f2162cba90a66232a114c4d520b506062b980028237430400140e98ad215cc07483750d8621bc11440e9814a15a42b89413128a15a4489895f085e2ef441786350d060dd42b485710d8203a41a98397046e20d41bb9189126a401c265896d0c263082074c56910960dd42b884db0d861a8433d8a8f02760c540cf80e902360b1462592130a82060218ac2e106f623a41c882c323120eac18a810e86f7212c168842f10563b6441787ab046a0de41b28169035202ec064847f07a63af462d896b126a185c6c943758ad2504c0128970845300944b9416190de29da06ac0d501c611ea074c63f040617048688df7045a106411481611b1603a4151436b89b20552025d32100960daa1b9c1b70b250dc658283698dda2c0c3738b070d062c047cb882f0fd60da44d58931111e00941c78371153a41b444a8a0304e633bc2e383cb203d0dc649886ed16061b9c583868316023e5c415836913560df46628afc86d3460c012893086c30fcc49a404d9ee61bf43dc91c30afe15f40268f9886a70d5447b835311fe23f426c836105a2460c47a4361a2e6242c48486ed120e1a0c47f883b02a90d568b9890b12121bb44838353072223fc8bf890109b646241aa88f9120a453c21584b1089220ba1a9c35322be241a1a9c35312090d568b9890b0c6a18bc47d8d1b12050d4e4849173121623fc8a8882b1db23dbc417862911ee456c46d883b06a60ddc1c788f505a20d942aa8fad0df623e44818edf28561a7c8d182df07c90d4e8b9890b0c5223fc8bf918911f243e491440c5818a12c42558af2869b19e4276830c86931cb40e38098868b50fc5fe43338c561bfa196c42b02d20f62194c42f07b10c4614b895d0d0e261217fc1d11ed109061208ec885fb12a47f441b78ac206da17cc08f24c90bd626d9328805700ac70c41b78abe06da175d0c112b503f609c80fc85d318a43178bb485c71b4c7d8868b12a90b760b7864885af15e42b4809c859b0e0c82f4273a33a09ca0dbc6eb036e0b5c4bf41b78dd60b5c4c38629036e0b32125d1a5070605dc12542d78af206dc04e42cd92ce24f43a0895a8583189c9c242a992520e5c48342978d064a2a11ec6290c6a25220f2c37d0931064e31b8192839b04ec8be41c98c2647f2024c0491dc505560aa907682cb03543bf41558bda4002094c68d0f6d044620c88d0821f34c45f940fb8dc21c4a058c4030701)) (q (ReplayFast.packedGroup 6 0xb9c60180552755016e5e2921a80ab2f1402a8be7028e053c0a6814117a6304c601921b17b5015602d85990b2a0154609814b028a05445e98bdb18060c645fa81f10e8e1cfc8d382e7060e0b0202ac14917b6050c601813f17a604f45e2805517ea0c6c460405580b616642ca81f10e8e1d2438c8055179e067c60d40558e7e050c601813f17a6016c2cc8055010a02045ef8bc727fa3c0c17382c183ae2fba02ac055241230220a4c05500b616642ca819503362f7c6048bcf010a05245fa81f1287e48220a4c13d178a0c641908c03029223045e9428783e22fd212dc2b1077a0092129c69309b622d482591a6839346242b182492291060631a847a82e701bc4018cee82cb171c7e88936800b0b941998165000a0604214862b0c26261c4c1868326b620bc3d087ab0fd611e432783d30b8e17244bc869f02e64aa20c0c6f102ca001422184cb066610a4172898705621af40c08c29050e0dec4b3418188861592002c6e9039200140b2856d030215cc4ad812b12cd05ce1df88d2800b446c00281650666260c26d861302e614bc4bc85c90d0a4bcc3fd87950d4e19f46aa82d5123105ce17a83d312f21a140b9400588861bac265833308520b9400281c92236094c3858ea90a6625aa0e4c165130505ce30985c905821e4497941658dce039e376833305ca039c4c284290c560f744b240e78dde039c19984290c560b9422184cb056211243e487d7105e2ef442d885d085a24b436089691f56156c2be85810cce05cc29c816506b60d7473c4165885218ac30981c90fde059412d40e78d9a039a12dc7a707c9039e377838f07220e1c37383770dda0ccc21482e50c26039c1dc892911de0d844c286c1046a1b54154825b098e25dc4b2930107a9096e4c2825b177e25dc30c82fc8773039c373844309960ccc1728eab0aee01146148c2b1d4e0e8c1cf83a1050e14dc29c8e1b1cde396441780e122a2216c42e8514850f10a431586130f421eac3f587f1089a3ff414383ee875b06dc2654333929a0eb44a683330776253c21a891f07720d4c1cb91af105e1bbc4a2835512850ee61f988e30776253c4a682e50c26110c1dc93c70ff63d341c882c3256a10cc08743f3877610d448f894f06660b9430983f306a60ee48bb93c687e70e5c15983f2886b00cc4a6443383d64c344a343bb8dce2532199c94d0c520cca1dcc5c70b9244144a343ad8dda252a199c6e7129d0b96253894d08861bbc13e42e3929a22f44bc42b181ce25c2157d225220a3af426a84a907764a52139c95b04e60a5e4ab81cf12a61bbc4ad425b855e096a139c6e712b9098644a8272836b0fbc0da87f684af1bbc07341cf839e20bc12b8353055e256a12bc1cf04ae248441787eb0c52461447282b319de4f2c2e38fd106e1095e4ad8397039e20bc3f5875b0dda256412b88e50c2a0acc3ee8cef07de119c0f585c7128243f44aa4257839e20bc3148fc904c20dc20e7d13b04ae0d4c1cb89211f0e18a41718f97052e073c40242578c520b8c12b895a84b720bc12d4257895225045de8256855f0abc4aa82b10fd61f8c31491630f5e0dc41e98fc911ca1854172864f1282128c21b8dce85cb18549ed82b18b92095a157c7ab0c5225442548ebd12820f4c8c3426186aa254212dd15104af1bb44ac42538dce256a125c25715d108ce012892c836b1afc2178332831304ec51a4161886610d437a411b8ace4582049c4df05ca19ea032c1b7197500ce032906d0066430425d869f0d0210b41c3918904a61b4c857882b02d23dbc187403380ca0b9c37786c30066039c0b0803a8067145c1c3925300ca00cc0e892d32312024c836842d0dda046c51088b1115e2c3446589630c6e08c430b8683013e08cc41788311fda1bf412d825f055a0ac415790c116ba14cc00d857f095e06cc0da8189112a0eac380824b060e1e341d683cb19c508ce21686ed0236232c341806520da4c4c5104033a65e13dc019411b8a2e0194836838725a618648c4842d0dda18a430a811b14460984587896504624f2c258809f0ff21e7c3a9844b213e096a08dc5170c2a4b4c1c3918900ca024c83692530c3210b434191510a3220bc4188d2f140a24cc3f586fd081e33bc1dc85c70a66046c2d185a50afe13c4183823287730e1c03292530c320ee42e3834102350ee628b8231056618541c392d300ca462421683b90ff21d4c8608951019a4d8ca174519896218548a88ad3081e20bc29982b30fd628448b188550b92287a28bc06520da0e1c96991890dde10b437689cd1392272c4d686830c2612c420783872312019496984bb1a5e2b4c35085331379144e2558689155d0d1e28d851313e60d1c28c89f70a6627fc1c789fb0a2e2804569918913dd146e01283528a27144c50085178dce27fa289c519068e27ec289851703ed144e28989fb0c520d1c34e8519177a20bc4fa89ff13ee1b0c1aa89ef09b6158c8c483d10cf601148f945138a26146637789fe8a2727ec28983470a2f145c41791508a2f27fc26d83470b9227dc3f5916313de158c8c480451fcd144e4f881f709b6346a1a3c9fd0dda27fa15bc4d90df504ce099845a84e31bbc15b86210722124c8c2834706821bb4197802501ce1344486891d11f224ec31483970cfa292413885c70b92494c5a685330b4a48bc49b837109d6346a15bc2b70c42) (ReplayFast.packedGroup 6 0x4e902843724622e4c008c5df09361904379400f80e2048c1988ee4801b186c1e891971fa210dc2398fa501e63b942119231003e178c2a892ab02461402005c00b036e305a005c00f17b6004c5e980ff0076304c01680370e56009c2ca800b08ee02c460784831835002e2cb8599001e2f6c0098bd301fe003401f80110016302c013841b23de2f1c0408c17179e117492e402d8a06009c0058c0b001e01045ed400d8016302c016800c8083141c60d8381181d009e0138c130077002c0a0402780762f9c608800b1816009c006c00d17a5009e0058c0b001e2f6c01f802d01fe306c02085030a0e009c6078bcf206a036423b8055010a06645ef40558b32165c57240419836003c5ed80ff005a002c605803f0b32165c405872b002201fc60b922d178e02040418bcf034a2f7a01dcc11081a038c2bd801317a60104281800f17b603fc8f38c17036e00ea020c00f17b6202c39980550f8214ea013c00b1816003c5ed85030a0e479460740138016302c006c4f7182d002e2cb800b001a40ec609400d8016165c1e18027182210840098be702c603dc03e8207001a2f4c20583ff01ea307c607874709862e4c39f8c03027e2fba009c00d17a6009c6088013001e47645ed40278016165c64d400d8016165c0068c1f08160f0a006c00b0b2e0f0c212815f0b32017402c840707fe3044607846917f200345f380f501ee1d1c03e8b930e7e2fbc0eb81d505ce093c12a91c7178d00362128055001a2f3c076848500be1d1439b81bd0af24772006c15f08d22fe4212800f17b6009c24090b9180600345fa40278b3216540798bc7004e2fd4145834503dd009e2dc86b30fc1002e3c9878b0e9a1c5400583fd00ba1024203840b07fe304c6088c1f181e01045fc805717a6017c07680f3179e2f1c5fe9223050a0a2c23b8bf524ee009c0fa405f8b3216540af90b9050d0106005840b183e101c6088409182601045f387870e4e003c5ed805508d2057c5e9801321f5002e0058c1300be2f4c2798c1680bf1e2c02bc729001e476c5ed400b80822f9c3c38727001e2f6c02a800b17a603fc08f805b0239002e2ca800f17b61e2c3cb80f9181e00c43c3804117ce02bc5ef87290e2a1e4c3e78743007e0154044807102ba300c0808c1f00ae017c109820d042a2fbc5fa8bf9038e07d41428299179e33fc00580bc81f3141c6e340578b32015c07080db17f22f1c92088cf049e07545f740898f1601045f380af17be1e343de8739077e04145e380890222474c07c80e318210446044852f23e613e4222919b241903e60448be700aa474c0db8c110af603e2082c78b015e2f7c78582e7182e306c02081b700aa2f9c06d878b015e2f7c3c687bd0e721c540d28bcf244611dc07c804117ce003c5ed878b015e2f7c0db84ed0e521e4c3b88055025a2f1428185330aee477c36f8c0305f619ea07cc53b0376140c01d40af8e52003c5ed8055015d03d62ca8409080e102c1ff8c131822307c607816301ee0e6c5c98bf504122fba02dc2e700490106018878b1836003c5ed803f0b32165c0cc819f17be2f3c08180850de9004e0c3817b178e2f7c9368c16801f015402d8c13001e2fd4082815718120444605814517a6004c103820f0416307c5fc846508d203d407580f118222f9c5e78bc70af6061c1488f88802705145e9802d0222302c082800f17ea010402d8c1300aa16642ca81f10e9a051c112814917f2004c608840d0e06038c06c8be703362f3a009c41b01f2004a0a4c105028e08942cc8595001e2fd40f887450e6e05145e9802d0222302c020805b182601549428c11083638e40098be701e641545e341478b3216540078bf503e21d1c39f8111181604140ab805b18262fbc2f0824f028e10342088c11183e11a41168bf917ae09545e341478b3216540078bf503e21d1c39f8bef0bc204140a2874f0fd21d345e9802d0222302c0ab804100aa1c0c0688491183e174415d814a828b04446058105063a0c5c5e29280822330240078bf500b6304c2cc85970b2a10241e187930e9a07cc1488bcf034e306a082c00f17ea016c60985990b2a300c10681f10e8e1e34082811118150416601800f17ea08342cc859503e21d1c02d8c130e9e1fa40808c1f020a2f4c39f813f0b3e2fba09fc59905e2075a082c05b1826300c2cc8595001e2fd410681f10e9e1fa40808c1f020a054c09f8c0b024a167c396413f8b3216540078bf503e21d1c3c6805b182604462cb903a801f2f1418f8321001e19ec2768c16801f0c646018321063e016c6098bd3027e1dac3f3800f1816040460f859f21ba2fba080c5950d4a086420885d2801f016c18c831f0642425c5e9802d1806304c5e285990b2e0efc20483c30f261e2c3c387430e4e003c5f781c7225e19ec7fc8445022201fc60780430dea040460d81a317bd04fe6098bc50b2e1e3433d813f2076302a09fc4eb182d016e09f8bc5029243dc6018c0b0292051402d8bc50b32165427f814702b201542cb87470e8a1e343b4886119360f0c19e8c0f1822102c351851d0b12195460f4145978a08340a2414b874a2fe20a4c4e5182d051e0f8814597ea0c7c190867a8283302c09fc4f1182d016e09f805b180605645e2820d028104fe09f91a682870c84a26413f82b22f142cc8595027e1d140f8814197ea0c84460413f80b6)))) (q (q (q (ReplayFast.packedGroup 6 0x4bac88d8eb90dce3f74934872d020a469c1148646807b04fc0128341032a04fc01291a50746066c0ce83a9007a02bc15183471a02395c7368e7d1c8e03fc06bc0d7062a0df43ae829e823f4f7c379403d827e009417383a3033606741d482d5023e0c3425f83fd064200f20a2c0f500263f5a0a0c0d7042a050209fc13b04e604fc1d383a3033a39b473e8147064205120a3c2e705de469c6bb4145833a308c09f83a703860ac41d1819b0752041416a8413061a3a7c298803d9846340472b8e6d02864a0401e80d7042a3a7c749814180623f8209fc19b033a0ea415180af06a504f62998ad2825b0aac678828919ed047e10f821b061504764c08005127d044633788c50d1e0002085c42b09624c9c1bd4105804a0302081c2df26bd02ce35080b28203360c1778e7481ff08541068e4081fb06dc37940f98cf613a435d4023a7ca1bca00ec01d00461a8407e40a3827645f4012402f8d423d42006c8ed014600bc00688f3012a0f4476f80f5087623c48c480f900e211c477f846c81f30f4430d91971dbe46240e4824909f503d67e883d10c363f5c23984232221028e00688f30d8a025421b86410c360f4405188ba805f003437588f2801b23c404a800d11d64104477802f0cfa4f94060402f91da0034475904111de454441687950d063f442e3809520721a9c26d802f04ad00367e885c71dbe0f4404a85ab001a34d447190311e1a2392051c0a308e503be4b380ef0dce25a205ed1a3017903be077896512c6025407a895112ce4f9437780c107b60ac207ac96312ce4624377804504e903c6677835281df239c4b1861501b2250c37489690de20ac48208fd112c2171c2894095812a158c4b34095812a158c4c380ef0abe0ac42b180e3012a261c07a82ea81c702542af82b10ac6261c071827301e2260c07ad1b1129a07144bf40f18ac60254374898681df1ba44c140e389b6158c04a898701de158c04a80e3130d03be8aa822881c71a6428186c510de0e542b9813b03d236645908d6c812b158c005892b0abe0ac44b3809513061a0c0718353218218dc4ad914f0a66013441840e38ac602544c1897f0ac6002c495901322a220bc3f5855f0562158c30d8fd10b5e171c9ed894c812b158c005892b0abe0ac44b3897f0c5243042c18ba1039d002e2af82b10ac6259c478823510a6215c22180e300161b5c46483e310563dcc37e8fed1db202541af915d02e219ac33282d30182155c0b085e70e1a4e64913825d04be0844a09829707d60132005c56312ce038c478835701de253431a842f11020f541399413072a002c9dd897e81df0e5c1a984a9001d038e2b1896706ae08a41a080e3072e0d641a981cd052e22049c1894d0c5e12a44bc40e38ac60d5c114855f0562259c46480e3129a504c14b868b009a14cc06c898281c72204a0982728183246437780c0818f2dbc4df40c19232030448a8005121a0ac448780c71236158c3768361177a09ec41788dd0fd64f9c7e840d9a082003a060c919122a0364063891b0c522444376836122a220bc1aa80c11219036615886ef1231031e373891881831b0c8c48563004f10dc7e88edf021605ac31e8026817f24f4002897e817b171494a85c0816321bc0f340af9c8e395c1458d00805b0e3401640a988860c3a049c585130d015610d805481230b54157408989d21102042c1830181020e21c914a8103096c001407f8d8e024a03cc2e1105101de34d807680db10c40ed4065888e123202fc0f10e49017623f806c80b3153c2a8807c80af065c8d140559fba071c1e785d7245d010615c8ba4807f157c1e88fd70c36465c23540118022481414e8011240a00fc0d9802d004900fe01f8dbd033e379201fc011240a00fc01282e700c20d0413483ab033e39d473085231b5100fe0089205004a066c016c061068202fa008c011007e36f4016802501be0c146e6814d061237041098c7901b60b9c19a876d0e7606f42bc8de5034e44f400a403f833e3794008c011074600fa01dc579002a331a008c0df0336009417380410076004414c834880830e9c06f403b807e0e9c01f819b064500460dc803b00220614523403f805a009406f830900820c1496d821300aa00fc0d38cec80ab0b9c0938103067606ac35180150152019416b40419bda05f464b403f98ce05f46c4403b98ce06146cb40379e4645ea016c0a7005a0e8c04885f9030a3182016cd2918f2063404883a3014d00466338c9f18f2148c653400f9fa2003c1e880110cea09dc27e401187a200447e880790c36465c2f18551001e098c33c86ad1249009e00880790c360f448cb8fd11dbe031c8d18fef0bc50046007800d0c360f448cb8fd11dbe004c99d80112856031c00f8ee50fc21ad401384e50d61009e76f91a31fa2031c947826280230f4430d8fd1232e0044009c423098201f2008c3d10c364cec902800d0ac63e347e8843700261064008401387a2186c99d8edf03be465c03e80ab088a0cac1f4400f801a13cc2b1861b07a2465c7e88edf0886003c21184c108c2178c21f807d027a048c0a9815b2856468c00986c717b20e54a028229182a2fa46028bf7181a2f845e4820d0812219a009cedf1fa2108c30d83d1232e130403e8123018e13b4806400f87a2003476f861b232e4cec0078f671fa23e342b18309060e004c07880ef0755) (ReplayFast.packedGroup 6 0x2a62bc80270886411c37694230032027c373842d00460e2c661837d0a662b12043c023004e1b9c2588019013e093c0189421088615e42e3901f077e106c27b844b24be1e743d087b11f161f5c0b484b1275e02a45b140638032093c0189421004e110c37386cd0af210b404380630b8e42a480f81ff0769021e00c80270dce10b427b93d500c500c636686c9004e12c400c824f0dce110c21686ed0d8600c485e80b925424c8c03a808709ee02bc03185c70b4502be312824f0566032c16e80af144d032e12580af8c7e3cea018c0270962006404f86e7085a008c656837d06fe2b44528812b0061026e0e880270962006404f8617049e110c36183670c324cbc1df844b0f46200432786252646016c01240638962027c30b90a30ff21e7c3a993f1089a2b442fb939280b70e3c013842d0d86186492985a9077e13dc225803906261e8c1d388010f62193c312937c803300941c7805b00320e4a02dc6e7004a009c02d80230d862744095886f138d016e373850d13c10066121914305b60e9400c9146804f1b9c37780630682016c01384d10c32018c1c78b1327be450c4da809b036642641be816f0232063c39a8f8b238a07341b8409b80c60e3c013861900b613445898b25163210b401186c3136a0df430a809b00d233141d587f9055a119c1f78b1f15f618f4931937d020e0b6204dc05b004e13444da837d00c60e3c589816f1bae009c2688b1900c60e3c30c805b162605bc4da837d164a4f7c01186ed198a1f4c04d8dd3043a14cc6e883710ae20eb204dc6190d8614bc27884f30afa435c3d88b450c7a4c8a031c027004a1342013c6c30c3e158c8c4827b0dde0e849ef8377004a23cc4c08fd11dbe009c41e822703a2468c8fb80f502e61814152835280b710b4555842d016608ca018d4131589008e02d86ed12ca018c018803300b61bb446586e70552026c7e4802311dd026e314893b0856039c815807b88fe09ca011c05b0dda1b9c377803300c6232c01882a91252185411a824f0d86038c8c48023074201ec4a5809b12ee44b4a15409b9b2620bc7d8407b849e038c013406380b61bb4373898480631b9c376805b130a00cc02d86ed0062259402d86ed00c63f2449d40638dda232c89d882b1db2016c7f1893b01c64f92018c6ed119618a437784510c2612c403188c9021610ac551844f1ee61e8c018840b20560dec22685570afa43143f5809b0cce036c0a793cb1ef60ab410b822f04a214f477c886480c71bb44b2805b8dda232c377845100b60d8405780cb00c600cc06b807b227620bc3f591630b8e41ca06bcb0f06ea2a9a03dc063015e1bb446586ef08a244ec1e686ed11961bbc22880630962032c02d8361071e01ec4e6809f06fa32ac9418e7880c700cc06586ed119602bc314805b06c21bbc22886c300c6035c30984b108561d041e6837b1f2e1e843f586630cc24fc49e586e51ef6026c156822f1df221bc4e14063819602bc376805b06c20e3c46586ef08a21b0c03d8b0f072e184c2588a230682504c0488b5f0c22018c842840e81af1424a09837081971bb402d80b306c102be376805b06c202bc059c56327c902be37386ed16521b9c3768b9b085a2bb402d83611196504c5be81e523062792042c02f031101ee3768033159901b60178693074e00f40df81c10a861aec34990a700da19e40ba40379ca20ac2017c1c30366504c0f1802f0ae200dc012811d00aa0ac403d88cb1272276c4a4407b8562001403d892e80ab24cc0028962806f3f1c0f181c30de500be0f181c3074608aca098025020a0e9c1d1803d075206fc0e080af07e2114c3508037064e0a0c795802f1fba0b7c1a9804100aa0212057c3a7007a06fc0e080af005f02cc0178e27000d02be0f19413020a00941d383a3007a070c0df81c1015e00cc26582b1016600dc01780070686352c020827d167a09ba057c1c30aca06fc1d183a72826041401e8e8d006e040202ac0cb026100f609d819b07520154151819d007a04b41a98025015e0e8c03040af8386000c0cd83a900aa0a8c01e8195033a04b41a98025234a4db488383470d3e02bc18480d719fa0d6467040d781ae05b407f40d79b8a372c6eb820b01ad03fe1ac816f1c86394c5118a1f1422082c15f85c90a6628947488e8b0c32167c62e40af80aa066c1d482a3033a00f4096835303a60092042c085051a0dba042ccf919aa0bc46754055874600f40cd8195033a070c1d481b3027604d4190831f1d8e0c64057805503f2080c08184bf07fa03fc24e808505ce0c3419c811f08264a0484784ed1a1639847528e7502823ac208fc603272902168d5800303d6049c0128105234e09cc042882100ae421c37983110c06189433d84d7023e10044bd83b7129d047e41688310f6a1bf428585810a66462457b408584e64ecc04284d7023d021604281f7125a247c31783b6823f191c11486c30cf503fe101813b00060c7c190841526e2002480483fa810b191c1ac8d2a80ab0ea40ce8195038604ec0578319063e0c8409a803d033602140fd8201097e015418680ff0bae047c20b903513f21c8208fc5bf0bf6180c91280f909da047a07fc63d08ae0f9c2504055804a04148d3835300aa0bcc323828d19f20bb4675408586323f743968025020a469c1a982f3051a191c6958cf9010a3352057c3191d8e)) (q (ReplayFast.packedGroup 6 0x7ac2298296818f070c16180c681d315e42e483570d0604040629183018220d41a981c3276202447868297027603a429f801d803a0fb2080c1c3097a172434186291e9a1e54986930503d60f4c44881b704e6206404886d30ad6138c41740ffa2ee33ba044c0891aa103f61a08c6d007a0eaa04ec0a5013903de20e809d0af2006a07ad15501cf44f400d40e58ce61abc08840e3a31a00ca005c00b01f9036e00582e2817f002c05f40d780160b1206ac00b0451033600582e88127002c049409d80160272065c00b204503160059012817b002c6e140b38016490a058c00b10a502be00589828153002c4b3409f801623c204dc00b1255026600589788123002c4a64087801624f2042c00b12fd01ee005885680f3002c4c3407180162dda035c00b169d018e0058a3680b7002c5e0405580162b9a027c00b172901360058bb48077002c1ca403998a61ae41d54035801606dc2b240338aca002e377800a806319147a5402f805e013c0b3402f991a33042bd8454804f136434385950cda2042011cedf079202f200dc00b0de5006600580950ac9003635b8412801700cc0068025001500361c791890016006401186c310de006c7be800d15722afc25c8368801b008c00c86830a6600340138acb027a2a7a013c0230a6600641c7806103a21a0c36184d900d640fc3a88027154a1d0431b862f068e02440fb40278da218a49bf83cd1e5240ac138817d02fe17dc2f3825f1335006e361886f0006008c00d853300320e3c84c81210d860d04030918900161a0c376925303be0d3427b9225203e499c20085c70fc24844416882b10621ed43ca8f6f0dfa1a9c8e2857d0cba031428584571b9e049c04c401b80321b0c437838f21320d048c4800b0dda0da49299183069a13dc912901f0fc2484405c801b096200c44de80cd06fa32b200dc6d116ba27042629132801b00d400d86290c6a2ac2005c00d001602cc060400b801a5094006801900160d4c0118683004e501c41a4027801a462400c89270046454441787eb1fda002c1a9863706ee0e4446f82b30c2a0bfc037400d804e211400c800b06a618dc01186830da224e400685c70b9e17347ab81d1005e238483992d30dde09c4060891d056224bc13e867d05a20e5c9bb85bd0e7a20bc41686a5218a1eac3b382f71c6224cc21780d4805f009c49c802300160d4c00c8033123a0e5c9b4890d0dde00ba006c0230032009c49c800b06a61a0c00688e1056618546a7839700662472006c019004e24e4368827104ae15e40118019004e24e4421884500160d4c01b892f177a20bc41887eb0dfa179415a8f368017009c00c80230016003447083910c424ad41618493021e24dc49781eb127217244ea8bbc801b009c0058fa9123a008c01c80c106f20b4400c867d127224cc31482350d0645440aa882f105615549ac400b8066002c7e4800c80173f44127803b007200643618927001646241d0839f009a1a7c75e92c1225a37dc7958247234e3542026c27707a250ac8388102807700647e480230072030433e80270d06003401d804d105a1e5435385c70b9244140b2404d803218a48a780228077008c37782b10a6609cc00c8fc90072009c8a8882d0f2a185431480c10cfa454441787eb027200ec1978add260e059201dc6a1020650aa01cc6ef016600be01180190562009c34186c3127221bc1b4853326fe20c40268932804f00cc01180190dde009c4b1844300aa1bb43618039005e1a8409d8571099e021201cc2b1027a0a5a013c6ef0562008c00c86d10dda1b0c01880390bd608f431b862f004e0d4c8998091020900e6215914f205641e4417827302d21eac017813b010a06a40728948806310ac1ef40278562006401186ed12c6009c139857108fe04ec042802f07e21a8403c83ec804f10ac33e86830a6613640c8902b00d601341fb82d10c6e207c46484b3108220fc1cc8f3d0d56225c24f87828033008c00c86e70072009c07386ef056200c41588969025601ea018c0190dce00ec479803906a60acc316802300620304216892d06f208d4168802701ce1bb49e587f91db20d940b4808512ba04ac4b4403b8c3210b400c86e7125a008c3608039004e039c30986ed0dde25a4158842b025612c413984db00760d4c31682371a36426c459897a80770e4400c80390dce009c0738443092500e600c86e7130100c600c86e713021bbc37380190562009c01189690d8604ac43782728033006421686c30162009200cc0270dce10b436180190c2e027c0188ae906fa08d401d86c90d9a016c5cb8bad02de0b74012875718e2189412f937d03a2041c01c405b885a1b9c5748027049e110c36193230c4a0b745cb403b803210b4373803115d20df412780270886016c950803b1baa05bc5cb405b803210b4373803115d20df4013809f196200ee1c780248063009c00c809f049e110c37684b1013600c402d92830076494a02dccbd1c7642f405c92a100e601c46f38f670612494a018c0a50d9a00641278031284215e40138443208e008c04f86e7085a1bb4a11808700b6018c90880f7031614cc5628b6306fa05bc6384063996a407c27b823880b7021c0188579004e110c82386ed28461b3436484b10032027c03182ad049e50841d68617085a1b0c012805b0152066424383ab25ea0c1c1b1859f0395) (ReplayFast.packedGroup 6 0x1b40034039a55e0e0c24b80f680471a5c31d802280571a8c76f83d1088650f417380cf00560934181840923e206c419f8215092900a676f81df1fa2089c1e8861b005244dc280867509be111421284471fae11cc079808b00b201f47cd854d1e2211c2014cedf03be3f4411381210246111c01f8144802f4cb42b9856f027638240d5933d05f201cc00b839f1cb5001e2b980068043008405280848043013c014803900b60084042804d0d2a12ec02a80bd06e9013601080630072016c31b807101ee399402a403980e21bac02786e911961a1c06b91b100d6021401293f718da4dbc3e34021810a019c014848f009a00e403881e700f6016c8d88c6d09ce4554035812703d6135c010407b8af203a2033c0710052123c01c80550dd2016c06680851ec620ac7b791c5009d00e68368029804a0212010c3d70c6204a200bc6e901de019c03d911b007238240d086990dc617ec26d90d30b45001e00386990ade309c70440078d321b8c2b7911b1a8a005c0038021003e0b2434c86c509b600a4994829b07ea10649178f39060207f2014c5450a82116a003d11b00f61a6437186431a8a0e9416480170c0a0774014928d08be0b24165845b000e3fdc269852c8053117c34c807b0a4e4ca4086802907c204ca03dc1ab027606b4040808323fe01ea041c1ab22364bac34d91a726da3f7403040818d36407201bc3a901061bac8d88095233a098444a8021006e02040198019088e129426e83c70596126406d863b08ea0fe407d92c701c5020604a889504c2020c34d84bb1af640641494037812a2254130919d01061bac04091b1075215cc996933919ea138495383a50c0a030409280db01663acc7fb845b250e022401b40b380660064080845a812b020c8d883a9008215cc9968d0c810703c4041804109b602cc04a81030036150c7f340b38106010426d84cd010601041d283a900360ac42a18abd006a4e1c7598571017d020e07883a904c222540418089006a02cc00d80e50a86094c7e290508167020c1d480f104c2225404480350a7e15a41b983cb09ba10f49ee8108811300848d0919d012a25f422383c7020211b423991b30c0214fc22c836c810703c413080212342137444a919d020e02cc04a8083078e11b42c8801b0d5e0222059c273010a02cc03c410784c2137444a80f10752041c0db8ed1221e0f2c084d0710a02412c092410780320002078c2c90596041c02c83a505863db4797804109b604ec229884d050603c2083c01b1eda040e8b380408203136c1f0808281e308840fa839d0b7208fc08485211d5903be375825a81b73e048d940b580da0102058c24104fd01ee05a804080ef03642bb4037806e352a02bc46f1db90106139800f81e201e403d800f013601dc060869506961a2c0208323024e04bc01e805706a620d41bb83ab032e116a02bc0850c524ec495a809101323c341eb85c7052a143a020c0c105a2021434581eb00820ddc87480b106a501060f580c10c521a541a5937f105e1d6c06d83ab037e00f41418c8700ae0104231926904f20e5c1a9823b07120a9a02bc21b00ae12fa06dc2ad05862b841a9407780f6021434a800f01e20e3416a81e1220e249491f86f1007a02cc065802d0c4601dc1658281022e0164797407b801e460c345809b00f60d4c0608835015e009c042407b801e4ad403d40b1a762024495a83c5013101ee042805380a602ba03bc23b05860e34016827e801f01ec0078077010e03bc7c68881012101de042807700f703c403c400f81e2006c04d809f01e201e4042807b001e0e5c1a99255013202c416782b7015102c692a809901e201e49bf882f0fc63fbc0f588130b8e3f44059400fa6fe20ac76c8f6f105e1f8c3ad915d0182441c0f587dd06a6495405480db001e13647d6808680f70ac40788079010a4dfc062809b0d82196c04f82350c5220bc3f8865900f6030406a883506a60d2c34a8103285602ca03dd37f105a1ed441787eb0f4218a403d80b10cb2197435182e706a2040428585110fe619fc29785350a620ec43c78405078602641eb8091001e021c8b184b50b961c02080c35105ce4dfc41787e30d461fcc39c81010a5e141c2028099228a1eba080d37f10621bf42bf857d096e36da078d1b10dd6024415886e9015e021425587c30151031e04283d70c620ac40578533104902ce04380778ebe02a2013c027013201dc05986a322ce006a059c09b004e026433e82d100ee01e4341827306d602a203bc0a90dd60ac4944827323620714048402785ce03541bb85ab0b92014c05980c7065e0bb417780270586231c975819f0755009e05486eb0562026c16886c10b5619f403b91b1027602440138272818f16ac02980b301360b4436086850b92189c2ca867d22e2409498381eb102e201c1e980a909b209cc2b98f4e80ef48e403b8323068608846a6405381320404063809b00a643041394053818e026c2e486291e1a13d404882b10ad602a47b182b7105e0b3c3f187eb2122014c078809e820302642e4867d0182460ca0982731e1a024400780870202469419680a8820319f406080990b92460ca0982731e1a02440078087013e03142ca809b046a1fb405440c7818e1a8c074c6d10035031e08080c52306030416880e906ee172431486bd018e0d4c9bb8397105a29245428505065e))) (q (q (ReplayFast.packedGroup 5 0xeaa005c025000b0084005804128260012005c005004601e400b91850706002c378801d105e1fac00c401d804600dc03c400b804601e48c28017007e031405786830016128c207400b800a008c03c83830016006c8ce80530c7a22542b5826108ae4a6a005c005004602fc00e800b005100760118079230a005c1a986f1006a0ac200bd06d000b00148c28027015e0014011807900a6006c00e802f048a005c1d092c0805f171c002802300f2027c07f8352803b00140118079004e014c04f802f003a00de860937f04e500761a9801d105e3fb403781d1000a1a7c7c3807f1dbe012c05f402f804e00140118079220a014a013c02721820012013c005004601e437882b10c52027c00e827326fe20bc7f687eb004e0d4c01f806f19de4f2c0e885c7262a021a013c0050de209cc011802707420e8c7aa82b1012212ac03c827326fe20bc3d580a90aee10bc1ec818102d202ec0d64027804601e47c9803702d200ea00ec00500460ddc013802f01260074139937f105e1fac768801880773d540548329012100661588629018a008c01f83ef2796194c0488087094610dc01b88951dba3d0c76380cb00322fc488f4035818a0a1404f8091007e02a411884ab081e19840da402fa30a0012013c00506ee015a00ec00500461bc48c2809300a6009c00e8272804f0ddc002919d1d8e22540bb939f08fa02fa00ec0050de246141bb80230126014c00b803f015e03140db8377000a3b1c0b480a90d060ebc1ec840f010e109c9e44017800a405c7c9863f233a19e4089816900ca02fc043811b01520ebc139400f871a0e1400240078dd61ba400a4005804a0414020809b000e0ddc05a800f002e00141a9401785a2064c03c4005800e009402086a10276005c01d8021016a003c1e08041098e1a8409d8569008a15c400280b50742093c33b867905be0b84426801d004e01d406183f500d206a2013c5fb0082131c14286a1027615a402280b51e0e009c06482a10912114c1f084ac804f01042b482b10ae206a4132826b006600ba00ec23b054a0b340f5893f20a624da00bc0250082001c05a813b0356505c133853f008a0082007c377002d001e0138007004a010401b80b5001e0ac429f813b0039009e0038025008215a41588037001d001e012804101aa00dc05a8007004e15a406540278042009402080d5020a00dc01380af03b21bc426d87cb10be22d42a191ed026e00d407183b30161003e0268025001e010405a8e531c2203847e5813b1b31013601280410ae602d42bc80ca807f00fc1a94023a3621bac86092af004a02fc04882730dd246140638023013100fe159809e800f) (ReplayFast.packedGroup 4 0x2c1cf802505aa0e841d1800f1fde004c1958029004a0b541a780a303ce15e427284ed13f23f7c11081c704b20a3c06c807d0156034401540138146079c0128c3900120b541a7845d002603b41cd930880270024a1082d5069e06b408f80d3280a004c7ef90411fb9004e004845d088615e4173830909e632544fc8c2504420e7490e80131fb216ac02183ff03da301c6008c350a6a46b2003c00b073e028c0f38579002a001c008800f00ed007608b921c8023002c1cf80a303ce15e401282d507420e8c00780210022008c09a80270dd23fbc00e81a3005e4a0c05c80b700e6007c046808b05aa1a5401985770ec6081431e849b00620e741958c3b17fe193461640318cea132407c8d10805f0b5434a803305ce034c96d80a7064a0854184857717960cac94080f9192a132401886a325b60cdc3b780a70cea13bc27480f9057a0e740a880dd23ea47842018ea2803b007405181e70af20094019802f18720caa017c1ad026a05e404b8069280a028c0f38579004a0b5434a80330cea00bc265805d27d603e4211921d073a18f4898402f9d661acc0a180ac804f002c1cf80a303ce15e40108015008e006a011c025227a00540d74011804a00cc008808f034205e408a80f4803b487c95081ac803300cc30d841e80170e0c0054017a2d2)) (q (ReplayFast.packedGroup 3 0x455402886e109da068c06f802d00bd000e003802506820eac01c800100c2426416a94130dd2441c34a913d069e15dc0e381a7026a068c22b8003001211a424d8419058e0e72004c69513f203e427980a08007180c13680f88003018400180010035000e75c848b09cd00061a083ab00c2088c16a9107069e071c00081ad188e03ac14c854f003a27e2000d13d026a0d0434a8061220e071c16a834f0756233c03481790342025c000924d08b6005c2ed854f13f1000689e813506821a540309413220e071c37483ab21320b54001800b1ed6002400c800d0001002e34a83ab00ba036400b8f9f0091001e01380070022) (ReplayFast.packedGroup 1 0xa001c01280010752070c01e80fd01cd000600085790dd60272000c007004a0d0484c83ab00720004001801b0d8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27749 : (runProg 6 (evenMask 217) (s27749,get4 s27749 0) p27749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),Z5234,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1825 4),(R Z6484 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4402,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,Z5398,Z1127,Z1127⟩,⟨Z2005,Z6783,Z2005,Z2005⟩,⟨Z2999,(R Z7750 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z392 1),(R Z4777 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5676 u120 120),Z1322,Z1322⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z7006 u47 47) u95 95),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3351⟩,⟨⟨Z657,(R (R Z4900 u78 78) u120 120),Z657,Z657⟩,⟨(R Z1521 u32 32),(R Z5818 u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7164 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z5288 u109 109) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z6577 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z7480 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z249,(R Z4607 u120 120),Z249,Z249⟩,⟨Z1174,Z5525,Z1174,Z1174⟩,⟨Z2029,(R Z6826 u47 47),Z2029,Z2029⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4817 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1387 91),(R Z5702 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2230,Z7060,Z2230,Z2230⟩,Z3415⟩,⟨⟨(R u79 Z742 79),(R Z5107 u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5844,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2605 114),(R Z7275 u47 47),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3995 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5328,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u109 109),Z6715,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2846 117),(R Z7575 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4666 u62 62),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1208 u32 32),Z5556,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2060,(R Z6874 u46 46),Z2060,Z2060⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z551 4),(R Z4850 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5735,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2270 106),(R Z7078 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3491⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5161 u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1734 u42 42),(R (R Z5871 u62 62) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2661 u113 113),(R Z7316 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4171,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5362,Z1103,Z1103⟩,⟨Z1965,(R Z6744 u46 46),Z1965,Z1965⟩,⟨(R u57 Z2920 57),(R (R Z7682 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4756 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5579 u62 62),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2123 121),(R Z6929 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u68 Z589 68),(R (R Z4878 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R (R Z5794 u62 62) u109 109),Z1470,Z1470⟩,⟨(R u106 Z2386 106),(R Z7124 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3547⟩,⟨⟨Z901,(R Z5189 u120 120),Z901,Z901⟩,⟨Z1793,Z6256,Z1793,Z1793⟩,⟨(R u114 Z2707 114),(R Z7385 u47 47),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z5256 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z6533 u95 95),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z7445,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4413 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5402,Z1134,Z1134⟩,⟨Z2012,Z6787,Z2012,Z2012⟩,⟨(R u57 Z3010 57),(R Z7759 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4782 u62 62) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,(R Z5680 u109 109),Z1331,Z1331⟩,⟨(R Z2210 u47 47),(R Z7027 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3357⟩,⟨⟨Z664,Z5066,Z664,Z664⟩,⟨Z1533,(R Z5822 u109 109),Z1533,Z1533⟩,⟨Z2491,(R Z7198 u46 46),Z2491,Z2491⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5294 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z6657 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z7501,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z257,(R Z4615 u62 62),Z257,Z257⟩,⟨(R Z1180 u95 95),(R Z5530 u62 62),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2036,(R Z6836 u47 47),Z2036,Z2036⟩,⟨(R Z3074 u64 64),(R Z7834 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4823 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),Z5706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,(R Z7064 u46 46),Z2239,Z2239⟩,Z3422⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5114,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5848 u62 62) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z7287 u46 46) u47 47),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4020 u78 78) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5335,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R Z6727 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2869,(R Z7620 u47 47),Z2869,Z2869⟩⟩,⟨⟨(R u79 Z321 79),(R Z4704 u62 62),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1219 96),(R Z5561 u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2071,(R Z6879 u46 46),Z2071,Z2071⟩,(R u128 Z3198 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z4855 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5745 u62 62),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2276,(R Z7086 u95 95),Z2276,Z2276⟩,Z3501⟩,⟨⟨(R u65 Z843 65),(R Z5165 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1744 114),Z5992,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2671,(R Z7339 u46 46),Z2671,Z2671⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4187,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,Z5372,Z1114,Z1114⟩,⟨Z1970,(R Z6761 u47 47),Z1970,Z1970⟩,⟨(R u57 Z2927 57),(R Z7693 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4761 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1289,(R Z5583 u120 120),Z1289,Z1289⟩,⟨(R u106 Z2166 106),Z6953,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z599,(R (R Z4882 u78 78) u109 109),Z599,Z599⟩,⟨Z1479,Z5799,Z1479,Z1479⟩,⟨(R u79 Z2434 79),Z7132,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3581⟩,⟨⟨Z911,Z5201,Z911,Z911⟩,⟨Z1799,Z6312,Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z7400,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5277 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6545,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7450 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R Z4499 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5413 u62 62) u120 120),Z1146,Z1146⟩,⟨Z2021,Z6791,Z2021,Z2021⟩,⟨(R u121 Z3027 121),(R Z7766 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u122 122),(R (R Z5685 u62 62) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2215 u47 47),Z7048,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3375⟩,⟨⟨(R Z676 u46 46),Z5081,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1541 96),(R Z5831 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2497 128),(R Z7235 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5303 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),(R Z6664 u47 47),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2818 53),Z7516,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4635 u109 109) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1185,(R Z5538 u120 120),Z1185,Z1185⟩,⟨Z2044,(R Z6844 u46 46),Z2044,Z2044⟩,⟨Z3086,(R (R Z7843 u46 46) u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z526 79),(R Z4840 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1409,(R Z5723 u62 62),Z1409,Z1409⟩,⟨Z2247,Z7070,Z2247,Z2247⟩,Z3428⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5135,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u1 Z1672 1),(R Z5852 u62 62),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2639,Z7297,Z2639,Z2639⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4040 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1079,Z5339,Z1079,Z1079⟩,⟨(R Z1950 u46 46),Z6736,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7648 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,(R Z4719 u120 120),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5565 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),Z6895,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3211⟩,⟨⟨(R u4 Z566 4),(R (R Z4868 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),(R Z5749 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2284 106),Z7107,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3527⟩,⟨⟨Z864,(R Z5171 u109 109),Z864,Z864⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z6092 u47 47),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R Z2689 u50 50),Z7356,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4297 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,Z5387,Z1118,Z1118⟩,⟨Z1974,Z6769,Z1974,Z1974⟩,⟨(R u121 Z2937 121),(R Z7720 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4766 u62 62) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z5654,Z1302,Z1302⟩,⟨(R u106 Z2173 106),(R Z6968 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z618,(R (R Z4887 u62 62) u78 78),Z618,Z618⟩,⟨(R Z1497 u95 95),Z5808,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2445 79),(R Z7137 u95 95),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3586⟩,⟨⟨(R Z941 u27 27),Z5224,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1808,Z6377,Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z7419 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5283 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z6556 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7465 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z225,(R Z4546 u62 62),Z225,Z225⟩,⟨Z1161,(R Z5417 u62 62),Z1161,Z1161⟩,⟨Z2025,Z6819,Z2025,Z2025⟩,⟨(R u121 Z3037 121),(R (R Z7784 u47 47) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,(R (R Z4797 u62 62) u78 78),Z440,Z440⟩,⟨(R u91 Z1375 91),Z5692,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z7056,Z2222,Z2222⟩,Z3385⟩,⟨⟨(R u79 Z735 79),Z5087,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5835 u62 62) u109 109),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7254 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3971,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5309 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R (R Z6692 u46 46) u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),(R Z7533 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4648 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1195,(R Z5551 u109 109),Z1195,Z1195⟩,⟨Z2053,(R Z6860 u47 47),Z2053,Z2053⟩,Z3098⟩,⟨⟨(R u91 Z535 91),(R (R Z4845 u78 78) u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5730 u62 62) u109 109),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2261,Z7074,Z2261,Z2261⟩,Z3470⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5144 u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5866 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4044 u62 62) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,Z5356,Z1098,Z1098⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R Z7674 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4732 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R Z5570 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z4873 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,(R Z5789 u109 109),Z1450,Z1450⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7115 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3534⟩,⟨⟨(R u114 Z894 114),Z5177,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1787,Z6184,Z1787,Z1787⟩,⟨(R u114 Z2696 114),(R (R Z7366 u46 46) u95 95),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4309,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R Z5393 u109 109) u120 120),Z1123,Z1123⟩,⟨(R Z1998 u47 47),(R Z6775 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7735 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4772 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R Z5661 u62 62),Z1313,Z1313⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6989 u47 47),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3331⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4896 u62 62) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1505,(R Z5813 u120 120),Z1505,Z1505⟩,⟨Z2454,(R Z7149 u47 47),Z2454,Z2454⟩,Z3594⟩,⟨⟨(R u91 Z948 91),Z5230,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1816,Z6453,Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7430 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z961 91),Z5249,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1827 4),Z6493,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z7440 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4404,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R Z5399 u120 120),Z1128,Z1128⟩,⟨Z2008,(R Z6784 u95 95),Z2008,Z2008⟩,⟨(R u57 Z3000 57),Z7754,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,Z5677,Z1325,Z1325⟩,⟨Z2189,(R Z7018 u46 46),Z2189,Z2189⟩,Z3352⟩,⟨⟨Z658,(R (R Z4901 u62 62) u78 78),Z658,Z658⟩,⟨(R u96 Z1527 96),(R (R Z5819 u109 109) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2482,(R (R Z7167 u46 46) u47 47),Z2482,Z2482⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5289 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R Z6592 u47 47) u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R (R Z7483 u46 46) u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z250,Z4610,Z250,Z250⟩,⟨(R Z1176 u95 95),Z5527,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2030,Z6829,Z2030,Z2030⟩,⟨Z3052,(R Z7799 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u106 Z482 106),(R Z4819 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5703 u62 62) u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2236,Z7061,Z2236,Z2236⟩,Z3417⟩,⟨⟨(R u79 Z744 79),Z5108,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5845 u62 62),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7279 u46 46),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4001 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z5329,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R u117 Z2847 117),(R Z7594 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4668 u62 62),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1210 96),(R Z5557 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2061,(R Z6875 u47 47),Z2061,Z2061⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4851 u78 78) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1422 91),(R Z5736 u62 62),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2271 106),(R Z7079 u47 47),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3495⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5162,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5872 u62 62),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2663 u113 113),(R Z7317 u47 47),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4175 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1104,Z5366,Z1104,Z1104⟩,⟨Z1966,(R Z6745 u47 47),Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R Z7685 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4757 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6934,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R Z5795 u109 109),Z1471,Z1471⟩,⟨(R u106 Z2391 106),(R Z7125 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3548⟩,⟨⟨(R u114 Z903 114),(R Z5190 u62 62),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1794,(R Z6280 u46 46),Z1794,Z1794⟩,⟨(R Z2717 u120 120),(R Z7388 u46 46),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5264 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z7447,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4414 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5408 u120 120),Z1135,Z1135⟩,⟨Z2014,Z6788,Z2014,Z2014⟩,⟨(R u57 Z3011 57),(R Z7760 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4783 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u122 122),(R Z5682 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2212 u47 47),(R (R Z7031 u46 46) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3359⟩,⟨⟨Z666,Z5074,Z666,Z666⟩,⟨Z1535,(R (R Z5828 u109 109) u120 120),Z1535,Z1535⟩,⟨(R u128 Z2492 128),(R Z7199 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5295,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z6659 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),Z7502,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z258,(R Z4616 u62 62),Z258,Z258⟩,⟨(R Z1181 u95 95),Z5531,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2038,(R Z6839 u95 95),Z2038,Z2038⟩,⟨(R Z3075 u64 64),(R (R Z7837 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4824 u62 62) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5707 u62 62),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2240,(R Z7065 u47 47),Z2240,Z2240⟩,Z3424⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5129,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5849 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2613,(R Z7290 u47 47),Z2613,Z2613⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4024 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5336 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1946 u46 46),Z6732,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2871,Z7621,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z322 79),(R Z4710 u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1222 96),(R (R Z5562 u109 109) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2077 u120 120),Z6886,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u4 Z561 4),(R Z4856 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5746,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2278,Z7089,Z2278,Z2278⟩,Z3503⟩,⟨⟨(R u65 Z845 65),(R (R Z5168 u109 109) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z6016 u46 46),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2673,(R Z7340 u47 47),Z2673,Z2673⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4239 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R Z5382 u109 109),Z1115,Z1115⟩,⟨Z1971,Z6764,Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R Z7694 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4763 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R Z5584 u62 62),Z1290,Z1290⟩,⟨(R u106 Z2167 106),(R Z6956 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z606,(R Z4884 u78 78),Z606,Z606⟩,⟨Z1481,(R Z5800 u62 62),Z1481,Z1481⟩,⟨(R u79 Z2436 79),(R Z7133 u46 46),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3582⟩,⟨⟨Z917,(R Z5204 u120 120),Z917,Z917⟩,⟨Z1802,(R Z6336 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z7401,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5278,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6549,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7451,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4506 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5414 u120 120),Z1151,Z1151⟩,⟨Z2022,Z6796,Z2022,Z2022⟩,⟨(R u121 Z3028 121),(R (R Z7773 u47 47) u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4792 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u122 122),(R Z5686 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2216,(R Z7049 u46 46),Z2216,Z2216⟩,Z3376⟩,⟨⟨(R Z677 u46 46),(R Z5084 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1544,(R (R Z5832 u109 109) u120 120),Z1544,Z1544⟩,⟨Z2502,(R Z7244 u46 46),Z2502,Z2502⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5305 u62 62),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1888 53),(R Z6676 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z7522 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4638 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1186,Z5539,Z1186,Z1186⟩,⟨Z2045,(R Z6845 u47 47),Z2045,Z2045⟩,⟨(R u128 Z3095 128),(R Z7844 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4841 u78 78) u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1410,(R Z5725 u109 109),Z1410,Z1410⟩,⟨Z2248,Z7071,Z2248,Z2248⟩,Z3430⟩,⟨⟨Z758,(R Z5136 u62 62),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5863 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7298 u95 95),Z2646,Z2646⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4041 u62 62) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,Z5352,Z1087,Z1087⟩,⟨Z1951,Z6737,Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z7649 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4722 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),Z5567,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),(R Z6897 u46 46),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z4869 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1438 96),(R Z5750 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2293,Z7108,Z2293,Z2293⟩,Z3528⟩,⟨⟨Z885,(R Z5174 u120 120),Z885,Z885⟩,⟨Z1765,Z6129,Z1765,Z1765⟩,⟨(R Z2690 u50 50),Z7357,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4299 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R Z5388 u62 62),Z1119,Z1119⟩,⟨Z1975,(R Z6770 u95 95),Z1975,Z1975⟩,⟨(R u121 Z2938 121),(R Z7723 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4767 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R Z5655 u109 109),Z1305,Z1305⟩,⟨(R u106 Z2175 106),Z6976,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z619,(R Z4888 u78 78),Z619,Z619⟩,⟨Z1498,(R Z5809 u62 62),Z1498,Z1498⟩,⟨(R u79 Z2446 79),(R Z7139 u95 95),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3589⟩,⟨⟨(R Z943 u27 27),Z5226,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1813,Z6379,Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z7424,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5284,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z6557 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7475 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z228,Z4593,Z228,Z228⟩,⟨Z1162,Z5521,Z1162,Z1162⟩,⟨Z2026,Z6823,Z2026,Z2026⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7785 u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z461,(R Z4798 u78 78),Z461,Z461⟩,⟨(R u91 Z1376 91),(R Z5698 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z7057,Z2223,Z2223⟩,Z3388⟩,⟨⟨(R u79 Z736 79),Z5103,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5836 u109 109),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u114 Z2598 114),(R (R Z7261 u46 46) u95 95),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R Z3982 u78 78),Z88,Z88⟩,⟨(R u117 Z1053 117),(R Z5310 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z6696 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2843 117),(R Z7553 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,(R Z4658 u120 120),Z281,Z281⟩,⟨Z1198,Z5552,Z1198,Z1198⟩,⟨Z2055,Z6869,Z2055,Z2055⟩,(R Z3102 u122 122)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4846 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1418 u27 27),(R Z5731 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2264 u42 42),Z7075,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3471⟩,⟨⟨(R Z780 u15 15),(R Z5146 u62 62),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5868 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7302,Z2658,Z2658⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4045 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1099,(R Z5359 u120 120),Z1099,Z1099⟩,⟨Z1959,Z6741,Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R Z7675 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4751 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5571,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6914 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z583 68),(R (R Z4874 u62 62) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1455,(R Z5791 u109 109),Z1455,Z1455⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7119 u95 95),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3540⟩,⟨⟨Z895,(R Z5183 u120 120),Z895,Z895⟩,⟨Z1788,Z6193,Z1788,Z1788⟩,⟨Z2700,Z7371,Z2700,Z2700⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4311,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z5394 u109 109),Z1124,Z1124⟩,⟨(R Z2001 u47 47),Z6777,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7737 u46 46) u95 95),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨Z384,(R Z4773 u78 78),Z384,Z384⟩,⟨Z1317,Z5662,Z1317,Z1317⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6997 u46 46),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3333⟩,⟨⟨Z653,(R Z4897 u78 78),Z653,Z653⟩,⟨Z1506,(R Z5814 u62 62),Z1506,Z1506⟩,⟨Z2472,(R Z7159 u46 46),Z2472,Z2472⟩,Z3595⟩,⟨⟨(R u91 Z952 91),(R Z5231 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1817,Z6469,Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z7431 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z5250 u109 109),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6496,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z7441 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4405 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨Z2010,Z6785,Z2010,Z2010⟩,⟨(R u57 Z3001 57),(R Z7755 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4780 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R Z5678 u62 62),Z1326,Z1326⟩,⟨Z2191,(R Z7019 u47 47),Z2191,Z2191⟩,Z3353⟩,⟨⟨Z660,(R Z4902 u78 78),Z660,Z660⟩,⟨(R u96 Z1528 96),(R Z5820 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2483 128),(R Z7168 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z5290 u62 62) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z6620 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z7484 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z251,(R Z4613 u62 62),Z251,Z251⟩,⟨(R Z1177 u95 95),(R Z5528 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2032,Z6833,Z2032,Z2032⟩,⟨Z3072,(R (R Z7812 u46 46) u47 47),Z3072,Z3072⟩⟩,⟨⟨(R Z487 u78 78),(R Z4821 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5704 u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2237,Z7062,Z2237,Z2237⟩,Z3418⟩,⟨⟨(R u79 Z746 79),(R Z5111 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5846,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7280 u47 47),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4003 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5331,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨(R u117 Z2848 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4695 u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1213 96),Z5558,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,Z6876,Z2065,Z2065⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z555 4),(R Z4852 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1424 91),Z5737,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2272 106),Z7080,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R Z5163 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1738 u42 42) u50 50),Z5914,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R Z2665 u113 113),(R Z7329 u47 47),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4179,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z5369 u120 120),Z1105,Z1105⟩,⟨Z1968,Z6746,Z1968,Z1968⟩,⟨(R u57 Z2922 57),(R Z7688 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4759 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5581 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2163 106),Z6940,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u128 Z3291 128)⟩,⟨⟨(R u68 Z592 68),(R (R Z4880 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5797,Z1472,Z1472⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z7128 u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3550⟩,⟨⟨(R u114 Z905 114),Z5191,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1796,(R Z6284 u47 47),Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R (R Z7392 u46 46) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5266 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6540,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z7448,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4416 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R Z5410 u62 62),Z1137,Z1137⟩,⟨Z2016,(R Z6789 u46 46),Z2016,Z2016⟩,⟨(R u57 Z3013 57),(R (R Z7763 u46 46) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4787 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u122 122),(R (R Z5683 u109 109) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2213,(R Z7032 u46 46),Z2213,Z2213⟩,Z3372⟩,⟨⟨Z669,Z5079,Z669,Z669⟩,⟨(R u96 Z1537 96),(R Z5829 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2494 128),(R Z7212 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5296 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),(R Z6660 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2810 53),(R Z7509 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z264,(R Z4624 u109 109),Z264,Z264⟩,⟨Z1182,Z5535,Z1182,Z1182⟩,⟨Z2040,Z6842,Z2040,Z2040⟩,⟨(R u128 Z3083 128),(R Z7838 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4825 u78 78),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5721 u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2241,Z7066,Z2241,Z2241⟩,Z3425⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5130 u109 109),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1659,(R Z5850 u62 62),Z1659,Z1659⟩,⟨Z2634,Z7295,Z2634,Z2634⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4035 u78 78) u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1070,Z5337,Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z6733,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,Z7633,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z327 79),(R Z4712 u120 120),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1231 u120 120),(R Z5563 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2078,Z6891,Z2078,Z2078⟩,(R u128 Z3200 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4857 u62 62) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1429 91),(R Z5747 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2281 106),Z7093,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z5169 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1750 114),(R Z6020 u47 47),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2683,(R Z7349 u46 46),Z2683,Z2683⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4241,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,Z5383,Z1116,Z1116⟩,⟨Z1972,Z6767,Z1972,Z1972⟩,⟨(R u57 Z2929 57),(R (R Z7702 u47 47) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4764 u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,Z5585,Z1299,Z1299⟩,⟨(R u106 Z2169 106),Z6964,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z607,(R (R Z4885 u78 78) u120 120),Z607,Z607⟩,⟨(R Z1495 u95 95),Z5801,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2437 79),(R Z7134 u47 47),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3583⟩,⟨⟨(R Z938 u27 27),(R Z5206 u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1803,(R Z6340 u47 47),Z1803,Z1803⟩,⟨(R u53 Z2727 53),(R Z7407 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z5281 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6552,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R (R Z7457 u46 46) u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4512,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R Z5415 u62 62),Z1155,Z1155⟩,⟨Z2023,Z6798,Z2023,Z2023⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7778 u46 46) u95 95),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),Z5690,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2220,(R Z7050 u47 47),Z2220,Z2220⟩,Z3382⟩,⟨⟨(R u79 Z732 79),Z5085,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1551 u78 78),(R (R (R Z5833 u62 62) u109 109) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7245 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3911,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5307 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1891 53),(R Z6680 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),Z7525,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z277,(R (R Z4642 u62 62) u109 109),Z277,Z277⟩,⟨Z1189,(R Z5540 u62 62),Z1189,Z1189⟩,⟨Z2046,Z6846,Z2046,Z2046⟩,⟨(R u128 Z3096 128),(R (R Z7849 u46 46) u47 47),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4842 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5728 u109 109) u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2249,Z7072,Z2249,Z2249⟩,Z3451⟩,⟨⟨Z771,Z5137,Z771,Z771⟩,⟨(R u65 Z1692 65),(R (R Z5864 u62 62) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7299,Z2647,Z2647⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4042 u62 62) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5354,Z1088,Z1088⟩,⟨Z1952,Z6738,Z1952,Z1952⟩,⟨(R Z2884 u64 64),(R (R Z7656 u46 46) u95 95),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4729 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5568 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2082 u120 120),(R Z6898 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z577 68),(R Z4871 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1439 96),Z5751,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2313,Z7112,Z2313,Z2313⟩,Z3531⟩,⟨⟨(R Z887 u50 50),Z5175,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1771,(R Z6156 u46 46),Z1771,Z1771⟩,⟨(R u114 Z2694 114),(R Z7358 u46 46),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4300 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1120,Z5389,Z1120,Z1120⟩,⟨Z1976,Z6771,Z1976,Z1976⟩,⟨(R u121 Z2940 121),(R (R Z7727 u46 46) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4768 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R Z5659 u120 120),Z1310,Z1310⟩,⟨(R u106 Z2177 106),(R Z6978 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3317⟩,⟨⟨(R u79 Z637 79),(R (R Z4894 u78 78) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1499 u95 95),(R Z5811 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2447 79),(R (R Z7141 u46 46) u95 95),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3591⟩,⟨⟨Z944,(R Z5227 u109 109),Z944,Z944⟩,⟨Z1814,Z6409,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7428,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5285 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z6560 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7476 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z242,Z4595,Z242,Z242⟩,⟨Z1165,Z5523,Z1165,Z1165⟩,⟨Z2027,Z6824,Z2027,Z2027⟩,⟨(R u121 Z3039 121),(R (R Z7787 u46 46) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4814 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1377 91),(R Z5700 u62 62),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,Z7058,Z2224,Z2224⟩,Z3390⟩,⟨⟨(R u79 Z738 79),Z5104,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1644 96),(R (R Z5837 u62 62) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 Z2599 114),(R (R Z7262 u47 47) u95 95),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5311,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z6704 u47 47),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),(R Z7554 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4662,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),Z5554,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2057,(R Z6870 u46 46),Z2057,Z2057⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z546,(R (R Z4847 u62 62) u78 78),Z546,Z546⟩,⟨(R (R Z1419 u27 27) u32 32),Z5733,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2266 u42 42),Z7076,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3472⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5157 u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1706 u113 113),(R (R Z5869 u62 62) u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2659,(R Z7303 u46 46),Z2659,Z2659⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4047 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1100,Z5360,Z1100,Z1100⟩,⟨Z1961,Z6742,Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z7676,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4752 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5577 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6917,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u68 Z586 68),(R Z4875 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1461,(R (R Z5792 u109 109) u120 120),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z7122,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3545⟩,⟨⟨(R u114 Z897 114),(R Z5187 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1789,(R Z6224 u47 47),Z1789,Z1789⟩,⟨Z2701,Z7377,Z2701,Z2701⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4312,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5395 u62 62) u109 109),Z1125,Z1125⟩,⟨(R Z2002 u47 47),Z6781,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2950 57),(R (R Z7738 u47 47) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R Z4775 u78 78),Z387,Z387⟩,⟨Z1319,(R Z5672 u109 109),Z1319,Z1319⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6998 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3337⟩,⟨⟨Z654,(R (R Z4898 u78 78) u120 120),Z654,Z654⟩,⟨Z1508,Z5815,Z1508,Z1508⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7160 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3596⟩,⟨⟨(R u91 Z954 91),Z5232,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1818,Z6471,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7434,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,(R Z5254 u120 120),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z6524 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z7444 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4407 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R Z5401 u62 62),Z1132,Z1132⟩,⟨Z2011,Z6786,Z2011,Z2011⟩,⟨(R u57 Z3002 57),(R Z7756 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4781 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5679,Z1328,Z1328⟩,⟨Z2198,(R Z7023 u46 46),Z2198,Z2198⟩,Z3355⟩,⟨⟨Z663,(R (R Z4903 u62 62) u78 78),Z663,Z663⟩,⟨(R u96 Z1530 96),(R (R Z5821 u62 62) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u128 Z2486 128),(R Z7185 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5291 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z6644 u47 47),Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R Z7486 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z254,(R Z4614 u62 62),Z254,Z254⟩,⟨(R Z1179 u95 95),Z5529,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2033,(R Z6835 u46 46),Z2033,Z2033⟩,⟨(R Z3073 u64 64),(R Z7833 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,(R (R Z4822 u78 78) u120 120),Z493,Z493⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5705 u62 62),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2238,Z7063,Z2238,Z2238⟩,Z3420⟩,⟨⟨(R u79 Z749 79),(R Z5113 u62 62),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5847 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7284 u47 47),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),Z5333,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R Z2857 u120 120),(R (R Z7602 u47 47) u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z317,(R Z4702 u62 62),Z317,Z317⟩,⟨(R u96 Z1216 96),(R Z5559 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,(R (R Z6878 u46 46) u47 47),Z2067,Z2067⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z557 4),(R Z4854 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5743 u120 120),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2275,Z7083,Z2275,Z2275⟩,Z3500⟩,⟨⟨(R u65 Z840 65),Z5164,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1743 106),Z5989,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z7337,Z2666,Z2666⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4182 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1107,(R Z5371 u62 62),Z1107,Z1107⟩,⟨Z1969,(R Z6760 u46 46),Z1969,Z1969⟩,⟨(R u57 Z2926 57),Z7691,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4760 u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R (R Z5582 u62 62) u120 120),Z1288,Z1288⟩,⟨(R u106 Z2164 106),(R Z6942 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z595,(R (R (R Z4881 u62 62) u78 78) u109 109),Z595,Z595⟩,⟨Z1473,(R Z5798 u120 120),Z1473,Z1473⟩,⟨Z2432,Z7131,Z2432,Z2432⟩,Z3566⟩,⟨⟨(R u114 Z908 114),(R Z5192 u62 62),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1797,Z6309,Z1797,Z1797⟩,⟨(R u53 Z2724 53),(R Z7393 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5267,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7449 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4480,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R Z5412 u120 120),Z1143,Z1143⟩,⟨Z2018,(R Z6790 u47 47),Z2018,Z2018⟩,⟨(R u121 Z3026 121),(R Z7764 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4788 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u122 122),(R Z5684 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2214 u47 47),Z7043,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3373⟩,⟨⟨(R Z675 u46 46),(R Z5080 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 Z1539 96),(R (R Z5830 u62 62) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2496 128),(R Z7224 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5297,Z1023,Z1023⟩,⟨(R u53 Z1885 53),(R Z6661 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z7513 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z270,(R (R Z4633 u109 109) u120 120),Z270,Z270⟩,⟨Z1183,Z5537,Z1183,Z1183⟩,⟨Z2041,Z6843,Z2041,Z2041⟩,⟨(R u128 Z3084 128),(R Z7840 u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4838 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1394,Z5722,Z1394,Z1394⟩,⟨Z2242,Z7068,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5131,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u1 Z1663 1),Z5851,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z7296,Z2635,Z2635⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4036 u78 78) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R Z5338 u62 62),Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z6734,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2880 u64 64),(R Z7640 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4714 u62 62) u120 120),Z330,Z330⟩,⟨Z1235,(R (R Z5564 u62 62) u109 109),Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z6893,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z564 4),(R Z4858 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1430 91),(R (R Z5748 u62 62) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2282 106),Z7101,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3506⟩,⟨⟨(R u65 Z851 65),(R (R Z5170 u62 62) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6061,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2684,(R Z7350 u47 47),Z2684,Z2684⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4246 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,(R Z5386 u120 120),Z1117,Z1117⟩,⟨Z1973,Z6768,Z1973,Z1973⟩,⟨(R u121 Z2935 121),(R Z7719 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4765 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R Z5586 u62 62),Z1300,Z1300⟩,⟨(R u106 Z2171 106),(R Z6967 u46 46),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z609,(R Z4886 u78 78),Z609,Z609⟩,⟨(R Z1496 u95 95),(R Z5807 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2444,Z7135,Z2444,Z2444⟩,Z3585⟩,⟨⟨Z940,Z5223,Z940,Z940⟩,⟨Z1805,Z6361,Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z7417,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5282,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z6553 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7464 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4539 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,Z5416,Z1158,Z1158⟩,⟨Z2024,(R Z6802 u46 46),Z2024,Z2024⟩,⟨(R u121 Z3036 121),(R (R Z7783 u46 46) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,(R Z4796 u78 78),Z436,Z436⟩,⟨(R u91 Z1370 91),(R Z5691 u62 62),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2221,Z7053,Z2221,Z2221⟩,Z3384⟩,⟨⟨(R u79 Z733 79),(R Z5086 u62 62),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1568,(R (R Z5834 u109 109) u120 120),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7253 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3959 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5308 u62 62) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),(R (R Z6689 u46 46) u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2821 53),(R Z7528 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4644 u62 62) u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1192,Z5541,Z1192,Z1192⟩,⟨Z2050,(R (R Z6852 u46 46) u95 95),Z2050,Z2050⟩,(R u128 Z3097 128)⟩,⟨⟨(R u79 Z532 79),(R Z4844 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5729 u109 109),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2259,(R Z7073 u95 95),Z2259,Z2259⟩,Z3469⟩,⟨⟨Z773,Z5141,Z773,Z773⟩,⟨(R u65 Z1694 65),(R Z5865 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z7300,Z2648,Z2648⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4043 u62 62) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R Z5355 u109 109),Z1090,Z1090⟩,⟨Z1954,(R Z6739 u95 95),Z1954,Z1954⟩,⟨(R Z2885 u64 64),(R (R Z7657 u47 47) u95 95),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4730 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5569,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z4872 u78 78) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5752 u62 62),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7114 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3533⟩,⟨⟨(R Z888 u50 50),(R Z5176 u62 62),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1782,(R Z6160 u47 47),Z1782,Z1782⟩,⟨(R u114 Z2695 114),(R Z7359 u47 47),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4306 u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R Z5390 u109 109),Z1122,Z1122⟩,⟨Z1977,Z6774,Z1977,Z1977⟩,⟨(R u121 Z2941 121),(R Z7730 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4770 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1312,Z5660,Z1312,Z1312⟩,⟨(R u106 Z2180 106),(R Z6979 u47 47),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3319⟩,⟨⟨(R u79 Z639 79),(R Z4895 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1500,(R (R Z5812 u62 62) u120 120),Z1500,Z1500⟩,⟨(R Z2448 u109 109),(R (R Z7142 u47 47) u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3593⟩,⟨⟨(R u91 Z945 91),Z5228,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1815,Z6412,Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7429,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5287 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6561,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R Z7479 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,Z4596,Z248,Z248⟩,⟨Z1167,(R Z5524 u109 109),Z1167,Z1167⟩,⟨Z2028,(R Z6825 u46 46),Z2028,Z2028⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7788 u47 47) u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4815 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1381 91),Z5701,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2225,(R Z7059 u95 95),Z2225,Z2225⟩,Z3413⟩,⟨⟨(R u79 Z740 79),Z5106,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5843 u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u114 Z2602 114),(R Z7269 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3993 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5312 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z6713,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),(R Z7574 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4664,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),(R Z5555 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,(R Z6871 u47 47),Z2058,Z2058⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z548 4),(R Z4848 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z5734 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2269 106),Z7077,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3489⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5158,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1712,(R Z5870 u120 120),Z1712,Z1712⟩,⟨(R Z2660 u113 113),(R Z7304 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4143,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z5361 u62 62),Z1101,Z1101⟩,⟨Z1963,Z6743,Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7678 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4754 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5578,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6928 u46 46),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z4876 u78 78) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z5793 u109 109),Z1469,Z1469⟩,⟨(R u106 Z2385 106),Z7123,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3546⟩,⟨⟨(R u114 Z899 114),(R (R Z5188 u62 62) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1790,Z6253,Z1790,Z1790⟩,⟨(R u114 Z2706 114),(R Z7384 u46 46),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3786⟩⟩,⟨⟨⟨Z175,Z4396,Z175,Z175⟩,⟨Z1126,(R Z5396 u109 109),Z1126,Z1126⟩,⟨(R Z2003 u47 47),Z6782,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R (R Z2972 u42 42) u50 50) u62 62),Z7742,(R (R (R Z2972 u42 42) u50 50) u62 62),(R (R (R Z2972 u42 42) u50 50) u62 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4776 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,Z5673,Z1320,Z1320⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z7005 u46 46) u95 95),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3341⟩,⟨⟨Z655,(R (R (R Z4899 u62 62) u78 78) u120 120),Z655,Z655⟩,⟨Z1517,(R Z5816 u62 62),Z1517,Z1517⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7163 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3603⟩,⟨⟨Z956,(R Z5233 u62 62),Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z6480 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z7438,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27749 ok27749)
