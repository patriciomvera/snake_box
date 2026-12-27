import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s27047 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 783713205037154334) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 124805710831654) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13282160193960348811304) (lf 846764701210902554) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403045515) (lf 783720902088310828) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 94566456442924) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1022408385615937568) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 882808892869345328) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 8926511194) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 98964368818228) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 138003608993886) (lf 48933972254741) (lf 48933972254741)) (lf 1711436586065756268)) (node (node (lf 102265185853586) (lf 8321941532) (lf 102265185853586) (lf 102265185853586)) (node (lf 103916399583387) (lf 112156897656908) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567302153985949724) (lf 8191291194421656813580) (lf 1567302153985949724) (lf 1567302153985949724)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 918821193858514974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1022431474018287628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941731) (lf 8560289133987883630618) (lf 1941731) (lf 1941731))) (node (node (lf 112711552835723) (lf 95665967710215) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 95665028251694) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 124807187562532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 8191210153817619808312) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840614172431630340) (lf 86867458637852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 116555749425206) (lf 1482805) (lf 1482805)) (node (lf 52232775721043) (lf 1022439175163199568) (lf 52232775721043) (lf 52232775721043)) (lf 3227913)) (node (node (lf 52229017165851) (lf 1035940071326973980) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341791) (lf 1035941170838716494) (lf 4228341791) (lf 4228341791)) (node (lf 122609976598687) (lf 855787292823371790) (lf 122609976598687) (lf 122609976598687)) (lf 3522875))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 86869740830750) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1022431474152505358) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 8191183119025716002848) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198713999) (lf 8926216246) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060943) (lf 95665028546606) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 1044959919260631078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443416757) (lf 8191327250706466537534) (lf 16443416757) (lf 16443416757))) (node (node (lf 14362591378) (lf 837765192095219740) (lf 14362591378) (lf 14362591378)) (node (lf 6936804533563976614036) (lf 8322416694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650887) (lf 7969660049559096819724) (lf 16577650887) (lf 16577650887)) (lf 3408145)) (node (node (lf 105014166282383) (lf 116555749425180) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 1035944470984310868) (lf 105015844126878) (lf 105015844126878)) (node (lf 811043) (lf 846764700808249364) (lf 811043) (lf 811043)) (lf 3260743))) (node (node (node (lf 1253521) (lf 113254932381703) (lf 1253521) (lf 1253521)) (node (lf 8560118009301034123428) (lf 810742499248603180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521091) (lf 1022407285701640218) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 7231952429390097743908) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 113258019799045) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 837768495193604148) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 124807187726392) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577667257)) (node (node (lf 14564139161) (lf 963869282075574300) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 102263037837370) (lf 3825639465) (lf 3825639465)) (node (lf 1777817) (lf 6493992581253686394892) (lf 1777817) (lf 1777817)) (lf 3227941)) (node (node (lf 2214846481) (lf 8456536092) (lf 2214846481) (lf 2214846481)) (node (lf 5033730115) (lf 7517012058) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 7010591491709087449108) (lf 131407277777095) (lf 131407277777095)) (lf 3277145)))) (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 810734802801426462) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 7969714100451206758426) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 94566321848325) (lf 13624369291) (lf 13624369291)) (node (lf 90673421184014633310388236) (lf 94566322405420) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062963875027697804) (lf 138001327063072) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 999902483181191216) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 8926494820) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 98964368916532) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112149942421) (lf 1130525565012131902) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544365527102)) (node (node (lf 18143888236557) (lf 963872580610506780) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 1035940072803582028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 8191020979543525720078) (lf 69825364451415) (lf 69825364451415)) (lf 3359031))) (node (node (node (lf 873787397950750852) (lf 3539315) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005338443943) (lf 927828392979054622) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865450695) (lf 1022398488803180558) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958115) (lf 8191102054232423186464) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 98964972716084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 837765196524503086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1022439172210409508) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859763) (lf 936853188714823742) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 86869874556956) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 1035945568885194806) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104422856315822162) (lf 1044959923018727518) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3178765)) (node (node (lf 34636696870927) (lf 954876376337989660) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 113258019979342) (lf 8523341879) (lf 8523341879)) (node (lf 14967054497) (lf 8191210130727875624974) (lf 14967054497) (lf 14967054497)) (lf 3440961))) (node (node (node (lf 335877) (lf 3506559) (lf 335877) (lf 335877)) (node (lf 7046832169) (lf 1035914784036143134) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 972880884343177248) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198828687) (lf 8926396470) (lf 113811198828687) (lf 113811198828687)) (node (lf 91276186993368266130636814) (lf 95665833934894) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843434569) (lf 103365905178672) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 8191327260602071187536) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 963865983540641820) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 918836586887086138) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 6493947545257412608012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277077)) (node (node (lf 12819095707) (lf 117654455762972) (lf 12819095707) (lf 12819095707)) (node (lf 12819218590) (lf 117654455795798) (lf 12819218590) (lf 12819218590)) (node (lf 64328477483045) (lf 7674566191972782178324) (lf 64328477483045) (lf 64328477483045)) (lf 3408207))) (node (node (node (lf 1646745) (lf 6711115781) (lf 1646745) (lf 1646745)) (node (lf 3020251147) (lf 837764094731173932) (lf 3020251147) (lf 3020251147)) (node (lf 13893198019) (lf 124807187480602) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 846773498109362214) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 116557159039060) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 927840487606960180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1022431476971077688) (lf 6107619411) (lf 6107619411)) (lf 16443580633)) (node (node (lf 32437539397651) (lf 98963563118620) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 102262903799866) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 7010555458514021908492) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 10805829785) (lf 8322416668) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 126452159529050) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 855787293226024980) (lf 131407143297191) (lf 131407143297191)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 774711505958748292) (lf 1035914782559354910) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 1022408384273760268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 7010555466210603302938) (lf 892971) (lf 892971))) (node (node (lf 42334217805837) (lf 95661135872007) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 810743598760230958) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784587) (lf 1022425977802244128) (lf 52232238784587) (lf 52232238784587)) (node (lf 2023669) (lf 8191210149419573297200) (lf 2023669) (lf 2023669))) (node (node (lf 1728659) (lf 126452763705446) (lf 1728659) (lf 1728659)) (node (lf 3691421747) (lf 102260621656118) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1022435875822960708) (lf 134704470204565) (lf 134704470204565)) (lf 3227907)) (node (node (lf 1946378253) (lf 102262098051100) (lf 1946378253) (lf 1946378253)) (node (lf 103916332548268) (lf 954876376740692046) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451359) (lf 8191048001141289992206) (lf 69825364451359) (lf 69825364451359)) (lf 3211577))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 126455112851618) (lf 954849990743326750) (lf 126455112851618) (lf 126455112851618)) (node (lf 5436416071) (lf 1022407284896333838) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 7674638256163890004000) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 98964368424967) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 954858786836348974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 124807187578918) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566565) (lf 972885284268736580) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250813060) (lf 954857684640038940) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995733) (lf 6711623734) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384967) (lf 5682263784414951669772) (lf 14564384967) (lf 14564384967)) (lf 3293453)) (node (node (lf 10551960982613844549658) (lf 1035941170838618140) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 34638576148527) (lf 113258154393678) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777873) (lf 6789095454835348815892) (lf 1777873) (lf 1777873)) (lf 3359043))) (node (node (node (lf 598033) (lf 86863432089607) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 86869875327006) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1022424877485293588) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 7969849211738563002400) (lf 15906480301) (lf 15906480301))) (node (node (lf 927837191354318991) (lf 8456159239) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015240155307) (lf 1035923580263383086) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226540220432) (lf 855780694478536752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023655)) (node (node (lf 1319065) (lf 95665028186140) (lf 1319065) (lf 1319065)) (node (lf 65424767508519) (lf 954865383906115642) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549287205720621080) (lf 6789122472035066576908) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3408159)) (node (node (lf 122608365592731) (lf 6711623708) (lf 122608365592731) (lf 122608365592731)) (node (lf 3825606689) (lf 117656200626262) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 6493992585651732906004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244369))) (node (node (node (lf 1006739467) (lf 8926494748) (lf 1006739467) (lf 1006739467)) (node (lf 11611234467) (lf 927836089560449068) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1022424877887946778) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 999902482510102566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 117656066375685) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 963869283820683316) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 124807321976894) (lf 14295916691) (lf 14295916691)) (lf 1777849)) (node (node (lf 50031738740763) (lf 112155286749212) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 927853681746493516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6107602973) (lf 8191147079233580695564) (lf 6107602973) (lf 6107602973)) (lf 3326247)) (node (node (lf 2886000675) (lf 6862963501421172195358) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 8456732762) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 7231979442191768993812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 837756400565698590) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 124807187365900) (lf 127007486189767) (lf 127007486189767)) (node (lf 811051) (lf 999902481704796186) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136196747268) (lf 95665833492485) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 963865983540707374) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 1130525562998865952) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007219) (lf 855787295641944120) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 8926511228) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 112158508154934) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1022435875957178438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 1946329101) (lf 954875276826345500) (lf 1946329101) (lf 1946329101)) (node (lf 12685050028) (lf 963883577471844430) (lf 12685050028) (lf 12685050028)) (node (lf 69825364353055) (lf 7010483402019495477262) (lf 69825364353055) (lf 69825364353055)) (lf 3391803))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 963857190132301854) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1022421578547707918) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 846777895753285664) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044590043142) (lf 102258474139655) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 963865986091106350) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1022431475763118118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852564533) (lf 7969876249829001691198) (lf 7852564533) (lf 7852564533))) (node (node (lf 10604445842) (lf 94565516541980) (lf 10604445842) (lf 10604445842)) (node (lf 101716973625493) (lf 8456454198) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 846758103201513484) (lf 14430134471) (lf 14430134471)) (lf 3244303)) (node (node (lf 122606352326811) (lf 963886874261880860) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705567) (lf 116555749474388) (lf 69823216705567) (lf 69823216705567)) (node (lf 122060287901856) (lf 8191048004439824875540) (lf 122060287901856) (lf 122060287901856)) (lf 3342661))) (node (node (node (lf 1187973) (lf 8925921308) (lf 1187973) (lf 1187973)) (node (lf 15637749925) (lf 783720900679024684) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1022439171136667668) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 8191246169420499304480) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 102263037575175) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 963869282075590708) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 1022435874480783408) (lf 14027448521) (lf 14027448521)) (lf 2023641)) (node (node (lf 12416393365) (lf 837768490630152220) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 102261293006906) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 7674566187574735667212) (lf 14564384969) (lf 14564384969)) (lf 3277089)) (node (node (lf 8191210140627843104910) (lf 8456454172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441185969377509408) (lf 117656066588758) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 7010555462912068419604) (lf 57731273252903) (lf 57731273252903)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 86867458637831) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 94564711612460) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1022439171539320858) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488242360368) (lf 7010591507102250238000) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 8926396506) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 1035926877187555380) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 124808529936464) (lf 1744981) (lf 1744981)) (lf 1040507)) (node (node (lf 102815008776339) (lf 6040240156) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559987) (lf 963882477154910284) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389304397) (lf 855787292689154060) (lf 8389304397) (lf 8389304397)) (lf 3522861)) (node (node (lf 12013854883) (lf 783713202621235230) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8456732772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8191327227616722354196) (lf 57731273498697) (lf 57731273498697)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 810734797969588254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 1022395190134030348) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257865) (lf 7010483408616565243930) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 810742499852582956) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 94566322307116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1022413883174158368) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 891816092124102704) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 8456454151) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 98964503035956) (lf 97318524526737) (lf 97318524526737)) (node (lf 5704818709) (lf 127558584074344) (lf 5704818709) (lf 5704818709)) (lf 14093884496544902529118)) (node (node (lf 102265185853578) (lf 8456159260) (lf 102265185853578) (lf 102265185853578)) (node (lf 105015911276699) (lf 112157702963276) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567320845683621916) (lf 8191327223218675843084) (lf 1567320845683621916) (lf 1567320845683621916)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 7896134291938117009438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 963883583378350274) (lf 1022435872064864268) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2056429) (lf 6493992592248802672672) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 98964972421172) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 95665833558062) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 1022421580024102948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056403) (lf 7969876246530466807864) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371656237060) (lf 86868129726492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 116556554731574) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 1044959922079203408) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 34636831121423) (lf 112157702848540) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341883) (lf 113257214591054) (lf 8523341883) (lf 8523341883)) (node (lf 122609909481630) (lf 999902480899489806) (lf 122609909481630) (lf 122609909481630)) (lf 3350935))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 86869875048478) (lf 3825541157) (lf 3825541157)) (node (lf 99135754527527676485877828) (lf 1022435872199081998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194637) (lf 855787294031331360) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938911371) (lf 6711328773) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 95665833852974) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1022418282294476848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 8191327254005001420868) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 918829986595848220) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 8456634422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 122606352326799) (lf 116556554731548) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819316910) (lf 116556554960980) (lf 12819316910) (lf 12819316910)) (node (lf 1892579) (lf 7010483405318030360596) (lf 1892579) (lf 1892579)) (lf 3293511))) (node (node (node (lf 1384593) (lf 117653515763717) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 94564040228908) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 1022408385213284378) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 855787294299766820) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 116557158842452) (lf 5435957261) (lf 5435957261)) (node (lf 131404458745999) (lf 918833286070501428) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1022421581366280248) (lf 1728595) (lf 1728595)) (lf 2007273)) (node (node (lf 1269787) (lf 98962086723612) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 102262903701562) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 8191102043237306908684) (lf 6376087579) (lf 6376087579)) (lf 3260709)) (node (node (lf 2214830105) (lf 126451354222620) (lf 2214830105) (lf 2214830105)) (node (lf 97322144410151951708749891) (lf 8322318426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288199) (lf 7231952420594004721684) (lf 135805324288199) (lf 135805324288199)) (lf 3342681)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 837756396002263070) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359235) (lf 1022405085738827788) (lf 56629748359235) (lf 56629748359235)) (node (lf 893027) (lf 8191075029336124031002) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 94566926483500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532859376786292748) (lf 94566456623148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062962225558880396) (lf 1022421579755667488) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 1044938479454978096) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 8456536069) (lf 14161191059) (lf 14161191059)) (node (lf 97318457376912) (lf 98964503134260) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771141) (lf 1044959920871243838) (lf 134704738771141) (lf 134704738771141)) (lf 115457101795695841518534718)) (node (node (lf 2214830107) (lf 102260621656092) (lf 2214830107) (lf 2214830107)) (node (lf 9224218816401005428890) (lf 112158508449868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938719) (lf 5903651735997144842254) (lf 52232909938719) (lf 52232909938719)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 927828393113272350) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575865442498) (lf 1022401787338113038) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056431) (lf 6789194540624220913696) (lf 2056431) (lf 2056431))) (node (node (lf 918828891447050372) (lf 98964972798004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 837765196658720814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1044959919126413348) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 972881985733853246) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 810742494416699420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 117655261069366) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104422856248672326) (lf 5460875833932270125068) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149)) (node (node (lf 52228882915343) (lf 963883575726948380) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 1035941172449427534) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 8191327224318187470862) (lf 1827025) (lf 1827025)) (lf 3473729))) (node (node (node (lf 598021) (lf 3539327) (lf 598021) (lf 598021)) (node (lf 7046897705) (lf 1035914784170360862) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1022418280415428628) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 999902482107449376) (lf 7315693613) (lf 7315693613))) (node (node (lf 783713206245908618) (lf 8321941509) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 91277957943850287122169894) (lf 95665968152622) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 138001327194160) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798679) (lf 8560289168072744091736) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 95663551791132) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 7822347331036307374138) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549287205854937112) (lf 846761401736445964) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3293461)) (node (node (lf 14966579355) (lf 117655261069340) (lf 14966579355) (lf 14966579355)) (node (lf 4228325425) (lf 1035945568885227606) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 7969714097152671875092) (lf 57731139018789) (lf 57731139018789)) (lf 3457359))) (node (node (node (lf 1646761) (lf 126450682527749) (lf 1646761) (lf 1646761)) (node (lf 3959808043) (lf 837764097012875308) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 138001327013914) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 8191147093527231856678) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429036952849072140) (lf 116557159055444) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8781505959783715651726) (lf 954862083760619572) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839151171) (lf 1022435875017654328) (lf 5839151171) (lf 5839151171)) (lf 16443449529)) (node (node (lf 32437539397643) (lf 98964368424988) (lf 32437539397643) (lf 32437539397643)) (node (lf 101716906541208) (lf 102263038017594) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825607806998102042) (lf 7231916387398939181068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211559)) (node (node (lf 10805829777) (lf 8456634396) (lf 10805829777) (lf 10805829777)) (node (lf 14161600707) (lf 126452293746778) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 882808890990297108) (lf 135805189808295) (lf 135805189808295)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 810740302977712260) (lf 86869740535838) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821732469624815622) (lf 792710506875322380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 8191147086930162090010) (lf 909411) (lf 909411))) (node (node (lf 80999653353768227677749252) (lf 837765192095219719) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 810743598894448686) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 1022431475360464928) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056437) (lf 7674728336952530599984) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 8322416645) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 102262903357494) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 1022439174357893188) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293443)) (node (node (lf 18143888187405) (lf 102262903357468) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685099188) (lf 954876379022393422) (lf 12685099188) (lf 12685099188)) (node (lf 69825364418639) (lf 6493974567954688507918) (lf 69825364418639) (lf 69825364418639)) (lf 3277113))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 126455515512999) (lf 963857187716382750) (lf 126455515512999) (lf 126455515512999)) (node (lf 5973286983) (lf 1022408384407977998) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 7969786161343779700768) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 98964973010996) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 954858786970566702) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1022421580158320678) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566549) (lf 999907981544636486) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562899) (lf 94564040146972) (lf 10671562899) (lf 10671562899)) (node (lf 99517816152213) (lf 126450683035702) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577667287) (lf 5903624713299868942348) (lf 16577667287) (lf 16577667287)) (lf 3326221)) (node (node (lf 10805829787) (lf 113257214492700) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148511) (lf 963886876812034132) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564335777) (lf 846761402273316884) (lf 14564335777) (lf 14564335777)) (lf 3178821))) (node (node (node (lf 598041) (lf 94560953008135) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 783720896786710572) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 1022425976996937748) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 8191210140623480274976) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354310794) (lf 102260621656071) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 97318524510351) (lf 95665834033198) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 1022424879364341808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023639)) (node (node (lf 1515673) (lf 95665833492508) (lf 1515673) (lf 1515673)) (node (lf 93696104730989123407855654) (lf 954865384040333370) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 846764700271378444) (lf 14564384981) (lf 14564384981)) (lf 3522847)) (node (node (lf 12819095695) (lf 126450683035676) (lf 12819095695) (lf 12819095695)) (node (lf 175926021652528) (lf 117655261184086) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598382910851810972958756) (lf 6789140490831622602772) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3260753))) (node (node (node (lf 1812045835) (lf 8321728519) (lf 1812045835) (lf 1812045835)) (node (lf 12550774955) (lf 963864884297777196) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1022425977399590938) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 8191210143922015158310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 6711623685) (lf 14026940559) (lf 14026940559)) (node (lf 3288719405) (lf 963869284625989684) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 138001461510206) (lf 14430134467) (lf 14430134467)) (lf 15638143161)) (node (node (lf 50031738707987) (lf 113254932594716) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 954875277229064268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389353549) (lf 8560081960708442816524) (lf 8389353549) (lf 8389353549)) (lf 3375405)) (node (node (lf 3422871587) (lf 774706003366477854) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 126452293746788) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 7969849205141493235732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 7896125284738862252062) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 1022421578413490188) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 8191210137324945391642) (lf 614443) (lf 614443))) (node (node (lf 81000834017453136398098436) (lf 95666438111278) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577765) (lf 95663551856686) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104534031) (lf 1044959918857977888) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023651) (lf 936852088934760504) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 8456732679) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 113255738097718) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1022439174492110918) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707)) (node (node (lf 1302559) (lf 963882476215304220) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 963883578277150798) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 7969714093854136991758) (lf 14967038159) (lf 14967038159)) (lf 3440955))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 86868130218014) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1130507969604599822) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 7010591498306157215776) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723245044522893318) (lf 112159112134710) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 963865986225324078) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1022435873809694758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852433461) (lf 7674737351848366751806) (lf 7852433461) (lf 7852433461))) (node (node (lf 117658348617874) (lf 94566321848348) (lf 117658348617874) (lf 117658348617874)) (node (lf 134702591025317) (lf 8322318390) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 7010429357724455305228) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 10805829775) (lf 116554273030172) (lf 10805829775) (lf 10805829775)) (node (lf 69823216672815) (lf 116556554780756) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 8559982885914686996500) (lf 827491) (lf 827491)) (lf 3162439))) (node (node (node (lf 1253509) (lf 3624108039) (lf 1253509) (lf 1253509)) (node (lf 12416589993) (lf 783720901484331052) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1044959918052671508) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 8191327234213792120864) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 954875280114745420) (lf 3288473615) (lf 3288473615)) (node (lf 131404458762415) (lf 98962086740020) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 999895880944042032) (lf 14027448465) (lf 14027448465)) (lf 2023609)) (node (node (lf 14563877013) (lf 918833285130780700) (lf 14563877013) (lf 14563877013)) (node (lf 3825655861) (lf 1035930175722438714) (lf 3825655861) (lf 3825655861)) (node (lf 1777877) (lf 7969714092754625363980) (lf 1777877) (lf 1777877)) (lf 3326241)) (node (node (lf 1318945) (lf 126450683117596) (lf 1318945) (lf 1318945)) (node (lf 175925618933792) (lf 117656200806486) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563847118798918) (lf 7231916391796985692180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841))) (node (node (node (lf 10403029131) (lf 86869740339205) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 1035922479141044268) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1130525562596212762) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312604388730732592) (lf 7969822198936891752496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 8322236421) (lf 11879587985) (lf 11879587985)) (node (lf 7583703081) (lf 98963563429940) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 138002669469776) (lf 46734814781461) (lf 46734814781461)) (lf 1007707)) (node (node (lf 102815008776331) (lf 6711328796) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559979) (lf 963882477960216652) (lf 105016045559979) (lf 105016045559979)) (node (lf 5704884253) (lf 999902480765272076) (lf 5704884253) (lf 5704884253)) (lf 3359023)) (node (node (lf 8338730055520019054755) (lf 783713203292323870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 126452159610982) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 8560262109091584475156) (lf 62129454227529) (lf 62129454227529)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 6862999530218191224862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 954875284410613892) (lf 1022398488668962828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257833) (lf 7305631313796454940698) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 94566925910060) (lf 13624270987) (lf 13624270987)) (node (lf 11068262641749675245580) (lf 1035922480617537580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936861435992506508) (lf 1022418281220735008) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 936852088397889584) (lf 974947) (lf 974947))) (node (node (lf 1220755) (lf 8926396516) (lf 1220755) (lf 1220755)) (node (lf 797232803100295312) (lf 1035926878664048692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 138004280082536) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902529086)) (node (node (lf 102264984453258) (lf 918836583665713180) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 112158508269644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 5682263785514463297550) (lf 1826911) (lf 1826911)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 927828390697353246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177416278210) (lf 1022439170599796748) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1941707) (lf 846766900636844064) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 98959670804487) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884109) (lf 95665967775790) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 1022424878559035428) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 882809993186279486) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 86868935032860) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 116556688949302) (lf 64325255864341) (lf 64325255864341)) (node (lf 65427317923927) (lf 1022439175700070488) (lf 65427317923927) (lf 65427317923927)) (lf 3293449)) (node (node (lf 52229017165839) (lf 112158508154908) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228309039) (lf 113258019897422) (lf 4228309039) (lf 4228309039)) (node (lf 14967054545) (lf 7305766415188206534670) (lf 14967054545) (lf 14967054545)) (lf 3375425))) (node (node (node (lf 204807) (lf 3441023) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 86869740912670) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1022439170734014478) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 882808891795603488) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955787) (lf 8926298166) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 95665968070702) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 103365904982064) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8560262135479863541828) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 927837185984806940) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 8456732726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 8559955859918876213260) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 122608365609119) (lf 116556688949276) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819316894) (lf 116556689178708) (lf 12819316894) (lf 12819316894)) (node (lf 1859779) (lf 7231844334202947633172) (lf 1859779) (lf 1859779)) (lf 3342663))) (node (node (node (lf 1646737) (lf 117653515763719) (lf 1646737) (lf 1646737)) (node (lf 3020251171) (lf 94566321930284) (lf 3020251171) (lf 3020251171)) (node (lf 13758980291) (lf 1022413882771505178) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 999902482375884836) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 116557158940756) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 918833288352202804) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1022424879901212728) (lf 5839167571) (lf 5839167571)) (lf 2007257)) (node (node (lf 32437673631771) (lf 98962757812252) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511025036863824265240) (lf 102263037919290) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107586587) (lf 6789194529629104635916) (lf 6107586587) (lf 6107586587)) (lf 3309861)) (node (node (lf 2214830097) (lf 126452159528988) (lf 2214830097) (lf 2214830097)) (node (lf 13356277955) (lf 8456536154) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7969822183543728963604) (lf 135805324288167) (lf 135805324288167)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 963857187447685150) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990211) (lf 1130491476795719692) (lf 47834057990211) (lf 47834057990211)) (node (lf 1007725) (lf 8191102050933888303130) (lf 1007725) (lf 1007725))) (node (node (lf 1155085) (lf 810743593928343559) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 94566456721452) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1062963875027648652) (lf 1130507970812559392) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 7674701315354766327856) (lf 679987) (lf 679987))) (node (node (lf 1269907) (lf 8926511204) (lf 1269907) (lf 1269907)) (node (lf 97318323159184) (lf 98964503232564) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307415701) (lf 1022425980218163268) (lf 119311307415701) (lf 119311307415701)) (lf 3162371)) (node (node (lf 15944730714125) (lf 102261292744732) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 112158642765900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 7010456380421731205134) (lf 69825364451407) (lf 69825364451407)) (lf 3424567))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 95668787273890) (lf 954849988461625374) (lf 95668787273890) (lf 95668787273890)) (node (lf 1646665) (lf 1130488178395004942) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 846773497706709024) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 98964972896308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 918829989817319470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 1022413883576811558) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 999903583498125374) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954846693886673028) (lf 94561624227868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 117656066375734) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054551) (lf 5903597691702104670220) (lf 14967054551) (lf 14967054551)) (lf 3244301)) (node (node (lf 52231030431771) (lf 113255738097692) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 113258020077646) (lf 8523341871) (lf 8523341871)) (node (lf 14966988961) (lf 5903651739295679725588) (lf 14966988961) (lf 14966988961)) (lf 3522881))) (node (node (node (lf 204817) (lf 8926494727) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 86869741010974) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 124807187431444) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1044938478381236256) (lf 8389500973) (lf 8389500973))) (node (node (lf 927828394321764490) (lf 8926494774) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91277957943850287122169870) (lf 1035923579323858990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716465226540220488) (lf 855780692867924016) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7986798647)) (node (node (lf 5973155865) (lf 95664222879772) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796967) (lf 927843783860142138) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 8191048000041778364428) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326229)) (node (node (lf 105014032031887) (lf 117656066375708) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228325409) (lf 117655261102166) (lf 4228325409) (lf 4228325409)) (node (lf 59930162274341) (lf 8191075026037589147668) (lf 59930162274341) (lf 59930162274341)) (lf 3178833))) (node (node (node (lf 900812294652559492) (lf 7516422149) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 3959775267) (lf 918828890305691692) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 8191183122324250886182) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 116556688949255) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 963869282344288308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 1022439173552586808) (lf 14430150867) (lf 14430150867)) (lf 1908953)) (node (node (lf 50031738724379) (lf 98964502642716) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 102263038115898) (lf 1531963) (lf 1531963)) (node (lf 6107603021) (lf 7674638245168773726220) (lf 6107603021) (lf 6107603021)) (lf 3227943)) (node (node (lf 88521290481808) (lf 8456732700) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161633475) (lf 8322416730) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 972880883537870868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 86869874753566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768226848774) (lf 1022413881831981068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 8191183115727181119514) (lf 909387) (lf 909387))) (node (node (lf 81000833945388945089052676) (lf 954858787440328750) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 837765192095285294) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 1022435873407041568) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 8191246178216592326704) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 8926494832) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 102263037575222) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 1044959921273897028) (lf 972894631594852500) (lf 972894631594852500)) (lf 3416479)) (node (node (lf 2214830101) (lf 102263037575196) (lf 2214830101) (lf 2214830101)) (node (lf 12685099180) (lf 954876379156611150) (lf 12685099180) (lf 12685099180)) (node (lf 52232641437727) (lf 6789122473134578204686) (lf 52232641437727) (lf 52232641437727)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 126455515504802) (lf 963857189192777758) (lf 126455515504802) (lf 126455515504802)) (node (lf 7047028807) (lf 1022418280012775438) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 8191147090228696973344) (lf 2056395) (lf 2056395))) (node (node (lf 81605370651179753903570950) (lf 98964502642695) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189349415) (lf 963865983809404974) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 1022424878693253158) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 999913479102775376) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708441) (lf 94564711235612) (lf 14429708441) (lf 14429708441)) (node (lf 103916265447589) (lf 7516930102) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 6493920523659648335884) (lf 122609976631495) (lf 122609976631495)) (lf 3162383)) (node (node (lf 88521357615247) (lf 113258019799068) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 963886876946251860) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777825) (lf 7010456383720266088468) (lf 1777825) (lf 1777825)) (lf 3195205))) (node (node (node (lf 598057) (lf 95666437472284) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 783720899202629676) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1022431474555158548) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 8560145022098342395936) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 102263507779642) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 95665968250926) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 1022425978875985968) (lf 14027448525) (lf 14027448525)) (lf 16577781975)) (node (node (lf 1777817) (lf 95665967710236) (lf 1777817) (lf 1777817)) (node (lf 11437512784544570728498) (lf 963872580879171642) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564384981) (lf 7010483400919983849484) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 14966579343) (lf 7516930076) (lf 14966579343) (lf 14966579343)) (node (lf 175926021652512) (lf 117656066490454) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076771388835266596) (lf 6789194534027151147028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293521))) (node (node (node (lf 1812062219) (lf 8926511132) (lf 1812062219) (lf 1812062219)) (node (lf 11611234443) (lf 963864885774172204) (lf 11611234443) (lf 11611234443)) (node (lf 5436448781) (lf 1022431474957811738) (lf 5436448781) (lf 5436448781)) (node (lf 13577312605488510992432) (lf 8191246172719034187814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 6711623687) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 963869284760207412) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 124807724630084) (lf 14430134419) (lf 14430134419)) (lf 1108019664322756792)) (node (node (lf 50031738707979) (lf 116553870131228) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957843482) (lf 954875279510765644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6107537437) (lf 846777894411108364) (lf 6107537437) (lf 6107537437)) (lf 3391789)) (node (node (lf 11208532131) (lf 774706004842872862) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8322416740) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 8191210134026410508308) (lf 1908841) (lf 1908841)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 918821191442595870) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 1022424876948422668) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 8191291202118238208026) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 95117487743115) (lf 95665833492487) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 95664222945326) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023635) (lf 999902483718062136) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 783713199668314140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 113258019799094) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 1044959921408114758) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178761)) (node (node (lf 18144022454287) (lf 112156226453532) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341815) (lf 963883578411368526) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 8191075022739054264334) (lf 14967038111) (lf 14967038111)) (lf 3473723))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 1035914782559649822) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1022424877082640398) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 7231952427191074488352) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 116557158711350) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 95664223240238) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781587041621250719886) (lf 1022439172344627238) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007253) (lf 8191246185913173721150) (lf 2007253) (lf 2007253))) (node (node (lf 14362542226) (lf 94566456066076) (lf 14362542226) (lf 14362542226)) (node (lf 134702591025301) (lf 8456536118) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038151) (lf 7305577262904345001996) (lf 14967038151) (lf 14967038151)) (lf 3293455)) (node (node (lf 12819112095) (lf 116554944118812) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 116556688998484) (lf 69823216672799) (lf 69823216672799)) (node (lf 843875) (lf 6493974571253223391252) (lf 843875) (lf 843875)) (lf 3211591))) (node (node (node (lf 1384581) (lf 112159112134684) (lf 1384581) (lf 1384581)) (node (lf 15637815465) (lf 783720901618548780) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1022405086678351898) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 846773497975144484) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 112159112429644) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 98964368441396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 1130525564072607792) (lf 14027432137) (lf 14027432137)) (lf 16577798361)) (node (node (lf 12416458905) (lf 927840484519739420) (lf 12416458905) (lf 12416458905)) (node (lf 3825655849) (lf 102262098313274) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 8191075021639542636556) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 2214846493) (lf 7517011996) (lf 2214846493) (lf 2214846493)) (node (lf 1597507) (lf 117656200904790) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7969786154746709934100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211609))) (node (node (node (lf 11476770955) (lf 86869740339207) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 94565516918828) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1044959918455324698) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 8191183127821809025072) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 8926494810) (lf 14027071633) (lf 14027071633)) (node (lf 7583703057) (lf 98964368736308) (lf 7583703057) (lf 7583703057)) (node (lf 5973385285) (lf 124809066807384) (lf 5973385285) (lf 5973385285)) (lf 1007675)) (node (node (lf 837756402512576650) (lf 126450682740764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 963882478765523020) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389304349) (lf 7969849200743446724620) (lf 8389304349) (lf 8389304349)) (lf 3408175)) (node (node (lf 1351717) (lf 783713204097630238) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 126452293927014) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227497) (lf 6493974574551758274586) (lf 62129454227497) (lf 62129454227497)) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608580) (lf 810734802667208734) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954875284611965060) (lf 1022401787203895308) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108541313192) (lf 7674566195271317061658) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476885643) (lf 94566926385196) (lf 11476885643) (lf 11476885643)) (node (lf 11068532859376786292772) (lf 1035922480751755308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707800064226900869260) (lf 124807187529760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 972880885416919088) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 8322318341) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 1035926878798266420) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311307530389) (lf 1022424880303865918) (lf 119311307530389) (lf 119311307530389)) (lf 14093884496544902398014)) (node (node (lf 18143888236565) (lf 927843783054671900) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 112158642487372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 5903624714399380570126) (lf 52232909938767) (lf 52232909938767)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 8486430102297896402974) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575462789314) (lf 1044959917515800588) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941675) (lf 7010501426313609642016) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 837768490630152199) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 837765195719196718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1022431475628900388) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 891817192441036862) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 86869740339228) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363716797751741530148) (lf 117653784674358) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151174) (lf 1044959922616074328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326217)) (node (node (lf 52231030448159) (lf 112158642372636) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228309023) (lf 113258154115150) (lf 4228309023) (lf 4228309023)) (node (lf 1827033) (lf 7674701296663068655630) (lf 1827033) (lf 1827033)) (lf 3408193))) (node (node (node (lf 598023) (lf 3473791) (lf 598023) (lf 598023)) (node (lf 3825606697) (lf 86869875130398) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1022401787740766228) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 936852087324147744) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 126452763508790) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049777679) (lf 95665028628526) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 124807187660848) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 8191327255104513048646) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 954858784151683100) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 918836584605384762) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937160) (lf 5903651734897633214476) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3227925)) (node (node (lf 10671579279) (lf 117653784674332) (lf 10671579279) (lf 10671579279)) (node (lf 105015844126878) (lf 116556689277012) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859747) (lf 7305631310497920057364) (lf 1859747) (lf 1859747)) (lf 3375433))) (node (node (node (lf 1384601) (lf 8926216220) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 7822257251347178405932) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 1022418280818081818) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 8191210142822503530532) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 116556554731525) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 927840485325258804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1022425979412856888) (lf 6107603027) (lf 6107603027)) (lf 2007225)) (node (node (lf 50029859676187) (lf 1035926877187244060) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 1035930177198932026) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 846773496364531724) (lf 52232909905947) (lf 52232909905947)) (lf 3326245)) (node (node (lf 10625473221738958618640) (lf 126452293746716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 126451354222682) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 8191183112428646236180) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 86867458834462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1022407284762116108) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 846773497304055834) (lf 893003) (lf 893003))) (node (node (lf 24740957921293) (lf 95666437537838) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 810743597149618222) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1022424878290599968) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7969849220534656024624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1466515) (lf 126452159528965) (lf 1466515) (lf 1466515)) (node (lf 1466419) (lf 954865381221548086) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 1022431477776384068) (lf 134704738771093) (lf 134704738771093)) (lf 3195139)) (node (node (lf 1946378261) (lf 1035930175722176540) (lf 1946378261) (lf 1946378261)) (node (lf 103916399665325) (lf 7896161339924160348238) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909873183) (lf 7969687072256372719630) (lf 52232909873183) (lf 52232909873183)) (lf 3178809))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 1035923583082487970) (lf 954849989938020382) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 4899528773) (lf 1022405085873045518) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 7231916398394055458848) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 98964972994612) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 927837189072076846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 1022418281623388198) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007157) (lf 1044939579771912254) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 837764092583575580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 117656200593462) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 6493893502061884063756) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 52231030431759) (lf 113256409186332) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341855) (lf 113258154295374) (lf 8523341855) (lf 8523341855)) (node (lf 1826977) (lf 6493947549655459119124) (lf 1826977) (lf 1826977)) (lf 3547567))) (node (node (node (lf 335889) (lf 8926511111) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 86869875228702) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1022421578950361108) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 7231979448788838760480) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190414786698) (lf 8321941511) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 91277957943850287122137102) (lf 1035923580129165358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396576851988690042896) (lf 1022421580829409328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7986667575)) (node (node (lf 1253525) (lf 1035923578652311580) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 927843786141843514) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549287205854838808) (lf 6493974566855176880140) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3195163)) (node (node (lf 122606218076303) (lf 117656200593436) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228259873) (lf 117656066408534) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 8560009907512451268628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211601))) (node (node (node (lf 1138699) (lf 8321728517) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 927836087278747692) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 1130507970409906202) (lf 5436448843) (lf 5436448843)) (node (lf 131407076245678) (lf 855787294433984550) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715087) (lf 117656670568534) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 963869283015376948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916739) (lf 1044959920468590648) (lf 14295916739) (lf 14295916739)) (lf 1908921)) (node (node (lf 50029859659795) (lf 102258474139676) (lf 50029859659795) (lf 50029859659795)) (node (lf 32439015923739) (lf 927853679464792140) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389353557) (lf 7969786150348663422988) (lf 8389353557) (lf 8389353557)) (lf 3309863)) (node (node (lf 2617548835) (lf 6420241643651337650206) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 8456634458) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 999902481302142996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 810742502202318980) (lf 837756400431480862) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118210990497987) (lf 1022418279878557708) (lf 118210990497987) (lf 118210990497987)) (node (lf 909355) (lf 855787293628678170) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 95666438012974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 954858784151748654) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1022439171941974048) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 8191291214212866113584) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 8456732677) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 963882476215304246) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 1022431477910601798) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3514795)) (node (node (lf 2214830093) (lf 927853678659469340) (lf 2214830093) (lf 2214830093)) (node (lf 103916332548268) (lf 963883575995449422) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418591) (lf 846764700405596174) (lf 69825364418591) (lf 69825364418591)) (lf 3359035))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 963857189998084126) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 124807187382286) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8560081971703559094304) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 102263507337270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 963865985285799982) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 1022425978204897318) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 999917877149286488) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429708435) (lf 1035922479140667420) (lf 14429708435) (lf 14429708435)) (node (lf 103916265447573) (lf 8322236470) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 6789068428839538032652) (lf 14967038163) (lf 14967038163)) (lf 3211535)) (node (node (lf 105014166282395) (lf 113258154016796) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 116554944168020) (lf 69823216705583) (lf 69823216705583)) (node (lf 1712289) (lf 7674539170375017906196) (lf 1712289) (lf 1712289)) (lf 3260741))) (node (node (node (lf 79791760605869320014184452) (lf 98959536390151) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 8486285994806401679404) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 1022435872601735188) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 7969876233336327274528) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 102263507877946) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 95665968349230) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 1022431476434206768) (lf 114912858316945) (lf 114912858316945)) (lf 2023657)) (node (node (lf 10805780629) (lf 98959670804508) (lf 10805780629) (lf 10805780629)) (node (lf 11437512784544503578662) (lf 963872583160873018) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777879) (lf 7305631306099873546252) (lf 1777879) (lf 1777879)) (lf 3244321)) (node (node (lf 122608365592719) (lf 8322236444) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021586976) (lf 1035945570361720918) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892455) (lf 846773496901402644) (lf 1892455) (lf 1892455)) (lf 3342673))) (node (node (node (lf 5033287691) (lf 837756396002066439) (lf 5033287691) (lf 5033287691)) (node (lf 11745452195) (lf 963864886579478572) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1022435873004388378) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510795824) (lf 846777896827027504) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 126450683035653) (lf 11879456909) (lf 11879456909)) (node (lf 7583703087) (lf 98962758123572) (lf 7583703087) (lf 7583703087)) (node (lf 963886882651390098) (lf 124807858847814) (lf 963886882651390098) (lf 963886882651390098)) (lf 1024123)) (node (node (lf 85231410240267290920763402) (lf 117653515976732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124557991190806554) (lf 963882476483821644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389353501) (lf 8191183108030599725068) (lf 8389353501) (lf 8389353501)) (lf 3457325)) (node (node (lf 12013838499) (lf 774706005648179230) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8456634468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 8560172037099036901396) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918821193724297246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 1022425976460066828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 8191327230915257237530) (lf 1958125) (lf 1958125))) (node (node (lf 112709673787531) (lf 95666438127662) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812916909) (lf 1035923578652377134) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 1022418281489170468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 7969849224932702535736) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 86865042718748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 116554273030198) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 34636831121435) (lf 112156897542172) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341807) (lf 113256409284686) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 846773496498749454) (lf 14966972575) (lf 14966972575)) (lf 3506491))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 86868935524382) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1022425976594284558) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 7969822190140798730272) (lf 7584194661) (lf 7584194661))) (node (node (lf 113810124972175) (lf 117656670355510) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 1035923578652672046) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297806) (lf 1130525563401519142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007221) (lf 8191291221909447508030) (lf 2007221) (lf 2007221))) (node (node (lf 14362591384) (lf 95661135872028) (lf 14362591384) (lf 14362591384)) (node (lf 103915996881045) (lf 126452159529014) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 7674512144379207122956) (lf 16577716439) (lf 16577716439)) (lf 3326223)) (node (node (lf 14966595743) (lf 1035944469373550620) (lf 14966595743) (lf 14966595743)) (node (lf 105015911243935) (lf 116556689080404) (lf 105015911243935) (lf 105015911243935)) (node (lf 811075) (lf 6789122476433113088020) (lf 811075) (lf 811075)) (lf 3227975))) (node (node (node (lf 1646725) (lf 113254932381701) (lf 1646725) (lf 1646725)) (node (lf 15637881001) (lf 810742496966901804) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 1130491477735243802) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7231916400593078714404) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 112159112527948) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 837768495059386420) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 1044959919931719728) (lf 14027432081) (lf 14027432081)) (lf 16577798329)) (node (node (lf 14563942553) (lf 954862082686615580) (lf 14563942553) (lf 14563942553)) (node (lf 3825655833) (lf 102262903619642) (lf 3825655833) (lf 3825655833)) (node (lf 1777865) (lf 8560009903114404757516) (lf 1777865) (lf 1777865)) (lf 3195173)) (node (node (lf 2214846489) (lf 8322318364) (lf 2214846489) (lf 2214846489)) (node (lf 4765294659) (lf 126450683117658) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 8191147083631627206676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227993))) (node (node (node (lf 13624254603) (lf 86870345105438) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 94566322225196) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 1022407286104293408) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 855787295105073200) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 8456454149) (lf 14027202705) (lf 14027202705)) (node (lf 91882494582086001678942224) (lf 98964502954036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385237) (lf 124809469460574) (lf 5973385237) (lf 5973385237)) (lf 2056379)) (node (node (lf 86871821664394) (lf 7516635164) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399648923) (lf 963882478899740748) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389238813) (lf 8191210129628363997196) (lf 8389238813) (lf 8389238813)) (lf 3440943)) (node (node (lf 55528357404707) (lf 783713204902936606) (lf 55528357404707) (lf 55528357404707)) (node (lf 7822338331541218279556) (lf 8456732784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 6789122479731647971354) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p27047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19742ee502f81e6129c04280cca05b40b42c98599146d40b65148597173540ae3258201050d40a637d86f917e1409e2e3863304260aaa812c6c50d8e2f5a811c6650cba2b3a7e6c02108d63f327f4c6bd1fd140862af8fde8af715ec4d28b750ae22e1280fc195032e350a80ecdc91b0e125c6e34d559aaa06646e1501b9b523afc24b8ebc8af7406c2bd85751775406e4e1856d13ad406676787f6a02b16f433086cd2029216642c857d1179405e1359013876e404a80ac21d0bb9404e33287978dee1e5a806c037007640323bfc77f0595404635886470e031bdc380500f875e3dea3bbc81d0eed40362ad8514a017063462e5009881e346a803c03700721afc77350059bfa36f40c68d4ea0073b441ea500184d63e9a76fc26b1dbd3cfe148863a8f2f1c0479f87968f9720743e54fff8b121c0a7fecffd1aa606347004ffd830e064c6a54ffb907a1c641e94f7b8dee3dec3804fdd8a023f7278ac1b51e293fe61338fa69fdb0bcc7f64ff786220d6c1a94ff58f021e723bdc8410ef53fce11c8cc09fb33f6402b42d385a60b641c64ff180ae3f6404d4fef9dde1e927f6c26305953fae2aa85428ffb20743fe4fe98ab614627f3c65d0bb51c86415872100ad1d6e3eb81e70f461d6a7e0c0571f82080a7f2c6b10c8e16ec1a381fd0ba21c047f1c7fb105a20e27f0c15300d908be16a822e9fbf15840364fc782ba3f1a411c83710461a3a7eecfdd023e1f743a2c8310e893f7621c85509fb7015c0498fd99f921c7a395c1550271042e085872a9f9b109c2614fc59f8a3f3456b4fd7873a2d127eac313062a2b727e9c355108a1e36416878c9fa31ae4412c82d104a1a3a3efc82b0fbd1cd641787349f6f3f447db8bce9fa316242c98ba49f9f0e8c1d48b129f9b0ec45a24fcb8f9e3f26418872a9f8f03ec0364fc5876a0edc5514fc381fa01b27e0c75f0e3d3efe2b789d09f7b1f7c41587d08e47015c39188131f771f842a8476190561d827dcced107a5060e0b0806c8303060c00e81809f6f16345cd4fb584ce0dd27d9c14d0a511e861ba87a10ad5147612082028a2b145434b851c9f630fac1f285129f5f0c7c18e8f6e8f431e843d787ee8fb320b43ec4fad8f5e1e82402c81d10093d0e37e83b51e8520fe17982cc8f2f20fc3cb87058df21c1434483709f573bbc4194fa985e20b9a7d3c6fd073a3d0a7a8c6451ea13d1e2de8f469f4b1b1432e87029f47103c2ed4fa18d320c7428983fb00513e7e2fb86749b6b062c0ca8db49f3b0bcc1eb4f9b88c6120a7ccc45100d93cd679a80568f2b1fd43ca481183120a2a30ec8110c393b0637b86c70e0d20d627f8ec08e2b1c5441a4f97898e19da7cac2790c753e4e06484be9eff3dfc3ec4f918d321aac28b47e590821f92384c6f90e113e3e33187089f1b0f5c7c5c835106e1e9a7c4c6c90e0d3e1e086817e9f0b04340a04f8389de13c401443099e7e1dea183c30900c60c1a7c0c6650df21b241dd87049eff20b44224f7d88d611a40144f7b9e9a3de637c86c50cba1c122efc5bd0bbd3dde2e1866908421b542f94f7588c63c727b9c5c30b8e08ba406ced90e051c6e38d880d0c391fb630e88331082203238bc7170fd93dc641b87e69edf119c23280289ddb3bb43f34f6d804a05fa1f6c08907da04540144f6b85aa0c2a7b4c2f90ce93d9e2fb85dc9ecb200c4224f638b8a171c0144f618d8e164c3814f5f898a12fa7aec17902f600a27adc835106e205a7accecf10293d5e3228f490cea1dec42088149e3b194478e4f558cae3d4e37c87049ea30be433b4f4f819209e41df82ea9e9b3cfc41f4f458df2098c7a2477f8efe200e41688029e9709ac1654f4984c60bd4165480f901e18727a3c40f0bbd3d161d682f30e163cf41654f43862a0dc2381c6f90e053d0613582f705953cfe42088328f0320743c04f3d8f0220744234f3b845a19ac77f4f39806a04240954f3780ae1e4c79ac8130e453cce1f28424869700e412681f504250d061a086990695029601a829d01493cc63a2810b90621d52084c10b02121ab2797c31707093cb601b86bd0d7e04c2255c44709561382795c69f0d56150a794c03702b201b22f4c5c30bd218ea793c1f504213c9635f83449e470d1436084029e4332442188c929e3f111422384829e3b1bfc139863a9e3700d4151847f01513c66128806c9e2f041c095453b820e056409545358a7614d43564f1582ba07b2789c44b00d93c4614e830c9e1f1bfc1e24f0d85423c02785c36b0d7e0d22784c107067204aa783cf01014e3c1632882a89e0703d40f64f01806a02923afc8310ebd3bfe12681f504613bf612782328f7720bc3dd4efb89ba01b277cc6f90d920ef43854ef788aa01b2410c8330e361e5c41083710c321a3a305c60b0c223bd63478371104a20b43cd4ef38cda130a778c6d30ab2150a777c8410f2d3bb638a88429dd7106c0144ee986b60f52773c31706911eb642583d70e331c643d64ee18d6a193438047998df23b8438d88331dba1e6438a88430e0e1c2433e86090e013b761b986831db93b964218ee3906e1e62770c6f90f2e20fc1b986890e0d3b7e18983709dbb0dd430887009db71cd441787cc9db31874421880f906e203a76bc31d04613b561f284450d7a100a769c2f30cca0eb41e987051da31e94767c841107d3b3603080670619) (q (ReplayFast.packedGroup 6 0x1b7636e86aca207041c09651018206063408f50ff87ca100287ec07b014d43ee26a8400a1f3021c0bf50f78eca1d2a87ac3e5080543ce03880b5012a43c67e48736a1df01c405b50ed8a16100a875c07901da0332382cecf1dde1c12874c6fd21ce18743ce88470e09439e342868b21cb3d4c871cee506e13bae81a8543026e3baa870c2550425437e12b8210864f0c441ad83269f3300ec7cc50dd878603241e244e589d213945dd50db9fc6173a86cc68906e1134603a80b4899b133402884d0a1af10f469150d589fe047a869c64d0d661c02868c6c51ef23d9440d50cf84d60b32866c4451e0d432e0f78202a1930a64108506f863e0e2c8378386a18f056c09850c584e60e22823c5bb208d430e07a80aca183054409f50bf81de034285ec07b02fd42ee040817ea173199438550b78f0a0ca208dc11b065142d61c6831f028142c679a90b0a167045427b802102fd42c63f0854c812f038c2698fcb012d42be086813a87570d6c188835481630eac13180b0a15b05c41d0882ea1571b04356509f8fde1c5c7d68849213d42a6030812ca14f07f42e850a58cd21b5421085eca1470ef43ff50a18c360dda84fc3b90e121c1c30b868906ed42763328708a13709bc175509984de18ea84bc317206e3cba3eac7830fa9425626a846320cb19a483250938da217ca566c665159942460a78138a11f0874165508d9eca4052845c6d50bdd3c263338f08a11317d42f740b18162199c16650878e421ce2842c6390559420e18a83728f0f055409f468f8f0e1a3a840c251046541fe2008514a0932d048248b34a0fb13b428b507b87f6144a83cc3170689418e2cc9062a0ef054409c507586fa0f12839c273070941c618b86aca0df09e41e440838106034a836c2731e5d41ae13e827f1f0541a603e8f00a0cf082c1545065884212e2831c3af1f1d41861f383fea0bf19343804f7f9efe14a282ec5f5081217b282dcf4d0e01416633585eca0af0f9421150558e023eac1b9505387e241462768512a09f094c116504d82b20daa825c3f70f72015a824c57712fd411e4118842a08b09e417750438102032a820c10d207f054c09c503d84be181a818c25b06d53fc638f876f043d3f9e0ac812a9fcb09e41c24fc786260dca79cc109025519263248f389f6b1c3c39b4fa3810203320bec10d02f93e8626a846309713e2607980d09eaf09743034f49821a04e27a2c54309ea04e279cc3f50b9d3c8e3ec85269e2303c40684f0984c6187225dc62d09753c1e1f284269dbf0c7c7d04edd805a3fc2769c6f71fc91e8637e87a0908300ec791483785ea3d5a418c1571e71183601a8f068c171834305482f8dee3b72416c6f91da520ae3658fa2905319947a248278b7a40c2169c6ff05a5207637e8ede903716f47f3481384b63f1a405c6fd1f691476018851c9013054c1b548078cb63d223ffc6f91f111fee0ac8f088ff303dc78843758dfa0dd22e7c5bb0b9d0476017811c8bb716f42ed420580620812101c03104050fe601983f887ef00cc1fb4097805a025a04cc02d0131024e0168092812b00b404a409b805a026a090c02f024102ce01e80b2816f00f405b40b5807a02d205dc03d017502e601e80b8844300fc1104223807e088a10fc03f043d048e0178122840f00c41034225807e089208fc02f023d104e020841288230104208441580821052383c6f90e0d17762de85dc8eeb20dc3ba47f5906e1fe21f1c84107c51fce42087fe8f1321043c447b790261eda3b1c8130ec51cbe409872e8fa7204c403473b90261cea3e0c8130fa51efe40987c08e2320ac388476d90561db23a3c82b0e8d1ebe41587be8f0f1ebc3c347798f5e1de23a9c7af0ea5187640e861c8fe3207440d4785905a1e123f1c82d0ff51e8e3d187f28f731e8c3dc47d78f46202a3e3c7a30fc51f163d187d68f6b1e8c3e247b18fea20223c1c7f50f051dbe3fa876e8ecb1fd43b2470f90621c3a3b4c8310fe11d3e41887b48e8320c43a7470d905e1c32393c82f0ed11a3e414868e8e4b209c34744438f8e110a1f1c7b107c503ae3a080ea80af1c9c02b471f8e4a015a38ec71f00ad1c4e38e805680331c4c00c47118e220062387c70f00313d9e32a85bd1ecd1f9e2c883b902e20dcc34686f906ea186c34486170e16210c41b87e70ad53e3e37c8f8e86e31bf41b843778dfa0dda1b9c6fd06e51c2e37c870a8ad71bec2b545d18b7617422e9c5bb0ba517562dd85d49e77093479d40a581ee02927a7c66d1e9d3d863318f609e5f1bfc7974f27849a3c9a29dc0370a753c5e01b8f169e3703e478d4f0d80f63c32108c03904210e3637f838c815700d405540a7806a029a0fdc5c703f50fbe2e283ee825b00dc096412b806e04aa2f9c5c30be502a601a80a8815b00d4056412f806e04ba098c037026117c62e185f08bdf170c2f745ed8b8617b2107c039041d085e01c8216842700e4109421580720852200c03b08010ffe01d83fe880b00ec20244038076100a203c03b080d0e1637f8384870f1bfc1c343898dfe0e221c5c6ff07153b8637b8ee0a0531bdc8144ed580763b52386c70d003102160658083010a18ea81dd03b05ee0be452d503b95a60bcc5445039884e17141f586aca06f18cc13f827d0d5a40d627984f5005140ce31990329fbb051c0198fdca06718c40458f62a063) (ReplayFast.packedGroup 6 0x48ee8968d9ea473043409e523780f203b40535235a1d60efc8eb520f833606849075233820a04f2907d20f1c1d48c62b181ab03222482917c07b0c1944460209110a45b006c036522b821204b219dc33b065a1ab2914c431092a133a90ec1cb243944167e49104a44f04ac7968108a44b1b4c3688426a09701041ef904aa4470cb410952218cd217ba90fc3371fcd22860a188a08a770cdc29d407d80fa01fc31d521d8a5a483a90dc499034a02d26cac0e701ba365290cc4510805485e24b80b4a42b019c09f51ef805e47ba909c1bb2259484614f8306a41f0554857520d81da3c025b9c03501ea01b2253c4a7096218ea382c3a304ce1c124ddc6c907520d6c7dc8f528af715ec90689bb0afa15e44ce49bba41a26ec2bf8b72a41b15dc2b78573133112de25984b70c751ece081818f0a06444a260c42d00ca1ecc260846d014d482e0e590ae851b040c191811c850b0a14308828ca413040c0c7814709fe46368c6811ea40f12d42115205803e032a901c23903de0812900c4ed0aaa1af428c51ff8f7e3cd400184109e63079c798811ea3fb111425a90569def03fc77b51fb88aa181a8fcc075016547de15482af01ee029a3fac7f5100147d612d8808a3e702047b151f181b231028f0c67119253fce8f08d15086e348a64ecc9d1fe632aa8f7cf350e92047a8f6c0ed00f2032a8f5c0df23d301cc04951e799c20f4466350e18b8e43828f2c14f020a04b264ec245047e32728f1c033006232928f0c43f0876343a7e0c1ef1f8147768ee871ca3bf1c8438e872d220b1d1488251dd8e8a048a8edc02f006631428ecc3392341475e03c80ce8f0719c43c151d5991e061c63851c781be01cc8e351d3830e040c7ee51d1831631e28e7c1432322315a5c7c4950a462e3a8e6c151239706f40f6519580b246528e4c7c70aa146460a79190a38f024c8e2c10b03cd470e218871ca343171c8d051c198ce31841918c46a37f0f4466951bd817e12fa8ddc3d119ad46e62e38259042546de25790eaa36b1ec438f478385761e0a8d9c44d0801466e01b919aa363056409851af8b8627044df85f7137946b62e1896912ce17dc4b251ab8b862efc5e285f717810dce4218ee306e546a667783d119bd469e64f85cb19c946760c5919ca34b0584036825b2347095c15551a184ae084a8cfcc8518fe0c8c624519d98fa06540cb8c5b184e466e083919980f63d8a8cbc5c300d2019c303519580c603ec07a9026a327187c31382eaa3230414095518f824246363a687c70a91462e3db87e0a31314e42a086ac8eab1d543a2811ca30f09441185185820a053c09e518381ee3c02547c6b50d622a3a8c0c31d04fa0e128bfc1570255413e2f9904f0bd945f632882aea2f735ec73282831d1145e636d86e70d5945de0779042a2e713a42b551718d923d4a10bc257042d250e4a18950a2df0e2c0e883c8a2c7170c36a90ab89da42aa415c5bd1055253e0a8813a929b417c7ad8f689287250c4aa494982a604fa4a1c94b12a619048ab870122c645cc32b883b10661ff47678fff128625224a3c4210daa150a4a1c59b12a619048ab856f0ae6251c4a1846309aa13b42a990650a26253c1f8913b12993ffe3638ffea2c7254c3209157128a45bc4a59163128e13b44a4905b1ec145be4a2917122de251a8b8c55b12a619048b991710cae1bfc28b851322f2253c2e186d10d5a042449f83170d923f9c38186f5108e17d43fe9176a2f345cc28989530c8245c47d288470ffa45dc2fb894ca2ef0fc48ab85cf129945d62fa8672a2e745bc35e8946a2e316344a5516fa2c6252a8b6d05b0e0545ae38a8700a2d33eb44258f52a2cf0ea47a951658bee19547b451638ade254a8b0c72d0125457e7a9861706e1457617c8286a2b71b542f64f698c8a3da28acc71b0ee51c9630e87248d1f0c9c188868ea0c341841ff83e50a85455e4a686b112a5455632b83a321d1454e2078f610b26211c3e5849ea2a30be41e9514f8bea0bc433a514d875224fa7cdc4d51f35452e8089144a2930ef40d8513585e244d28a3c1dd075e1eb47a951458aee2af28a1c3171dce0d0c0ac812ca2831fd440b5019a032173a89fcecf1ea544f615882ad041609d4014513b8bee173a89cc69d0de944de7ac8702a26b07f415450978dfe425a884c10f02221b72374d10907fd1b7637486dca247042489151338646080a898c13d225f044408786aca25b01e40768f01014e43ac065912b88c619b484c51298cd60b9a893c023037641da849c61f0c5a121a246d0930c0d1216246862509091d6e073875b099d449618e827d0715444e21783df023e444c1fb512382ae04b2890c5d90441447e07387570fa2079c267819b091e43aa3dac5d9044210543b8c7b50ee1447622884a70c7611ee23d8400a237178c2978426a233008c00f81849143040c0c3811e898314041ef83f6897712ec26047838e3e1e0c17f4893875a0e7c1d28b149123228444983b511211ee61fb87b90e65445e348869d0a2d445630f862d091142663289098a2271ee43a650c7a18e04b435f8108a22310d4390510f80d60c2a774cee91f16443632086b50e01442e23b847f0c75142e026804f06c91416282850b0d59442626a84228227044c356510783ee084a398c24d04590156029805100aa080c3b2874b0e62441608e800d0125))) (q (q (ReplayFast.packedGroup 6 0x1400587491d06367c39787b701de01b42228e81248617941fb44b587fe043470781331d160fe474386e11bae04047168187096a3f7474044b5821a383c0c384410676040427f91ef1e62010401e81a11d06367c744853d23f90ffe1fc8e871bae13fc1ff441381ce036406f8e851b3e3f7c6b343ff87fe3a0c06a81331d160fe474384410dc2375c080801b082601b437581511c5a039c06c80df231a3a146cf8d670a463f7c7444413896a0ffc741810d1c1e04cc74583f91d0e11043708dd7003a008c2268e8107be3f646b384c10f7646dc3ac8412a36f00746eb86e107f23a1c0998e8b0882043470783ff1d060f7c7ec8d670a463a247ef8d9f01b216b47164fdf83aa46da7ecc0d501be035c8808e2d1b3e1d0c0dd80cd0f76123c25784110a463a2225accc719963a1407380e301ba38b46b392131b3d0ffe1fc8e871bae13fc0868e0f0dc2375c0808cc7199612d408f88a122021bac7168d672426111c1ff44b582663a2c1fc8e8708821b848e44457888e12b421141c38a7a115c2238e8501ce038c06e8e2d1ace367c25a81c321d5214679a87e10a9d17b636885ec908313fc8f747598bae1764924474f88fa029a2d4c19b03d914be7168cc71996038c06e8d671b3e070c8964457884612a490383ff9d0a03746cf43f99bae0fe474184490dd604cc74583ff1d0a10fc22b8e2d01ce0fe474184490dc2375c017833b004a14c4211848f021a0554707922d0a5e367c01e9247210e1342297ce2d01ce375c017833b096a02fc7448531241e2144229cf350eb2079a1ffc3f91d06112422b8e2d0266007400d802507fe03cc256806d0846109406781610a5e19ac73b85ef05c20f3473f43ff9bae115c71683f91d061124370801b1b3e3f7c06c9247032a112408080250ab6137c79883ff0a063a021fcc6e102663a2c6eb802f06760fe4742845302aa48b406a91110eae16a2372c6e50db244ba1fcc1551bae00bc02081331d1610d419d86e108ae38b4073871d0e9e0074420922d089e3a041ef924f07f2010419d81331d1610d43708dd7005e039c79a87490202008c2e58e5d04260c840ca811c90830cec0998e8b0dc2375c01784571c5a039c888875700ca16a622b8e2d0dc2375c08686eb1c1e079c0d085a71d11115e0af801b021a383c22b8e8308922dcc0368d6701de367c0f585a924623a2222bc10d1c1e04cc74584571d0a10fc0af86e11bae00bc19d81010036009402087b31d02113c3758b7300da359c06a8073222247bc39684f9012a11b41ff47b380820434707843f005e0cec3d98d67031a01cc0718fd924851ece0868e0f003a49443d946e19bae051c0a28e87085e39da22bc453108110be6638ccb0dc10ac62478495092e3a246cf81d5019904ce6eb842f02661bb4743413382660ac437185450dde375c72e801d0036008c73b83410646115c4af5113a23a3a0222bcf830a2d0fce236842d07e61004740442f8dda444a158cdd7085e3e641588457222713fc743445788ae49727ccc1951c5910be6eb842f0dd50ac60cc8d66854f0a9c31382b08dd704347078187031a38b46b386df82a22dca217c065085a112c22a845708a23a0c7428e871d02051c086842f0dd6383a217c02f067600746638ccb021a383c0c68d672426029c6cf846d0dbd04ce6eb810d1c1e10bc0c781328dbf0374825442f804a331c66584f92432499474041339bae48ec7cc81331c5a0544217833b0202007400d86df23de3a0406a806d1e2611547418e852226038c236924ca477331c665814724c53e6601192688dbf04cc7168151085e375c19d8101198e332c36f8f991d06035402091ee82670444011802502663a0490c925f24c104ce6eb810d1c1e061c0a1842f0676040400d8023198e332c93392551d0a1154036815502663a1c280926923de037c06c923b1acd49a6020803f1d0649647345255a4ce10bc0868e0f1bae49548848e86a4ab039c0c381430676040400e850123de3cc4020803d033606847418d9f24aa3a22933cdd7021a383c0c38143085e0cec080802500ca03548848e870a0247bc7988041007a06847418d9f1d1214f49035109998e332c88452658a02498e8848e86885f00946638ccb085a10bc74186df1d0210e421b8e871d0a0554298922d09b6108a420c15f01fa48b236fc44b003a006c011802524323e0c109831b0d82210436f86aca4c3084c3608516885f10cc2178e871d02497e22b8023004a084c18d86f3108149760af8b72a4b71af428b518ba31615228e4d1c90e9949662f382308eab1d540f35257831a490292ac4b5019917969288d66867708dc2f28e7702a60cec1b55253803611347e1525188da03d4053524b8a3e148c09f81bf1d1117961218e5d04963a2c6638ccb046e008c11e8e690462179489786bf06951bae0c38e2c8dc31b84375912e867749440888cc71996492c734823906763972925c15324a63a2c9288105021e08dc6638ccb0bca492c7855253a4a204446638ccb048a092c72e8e7706771b4419d5251846e008c9288e8b047e4922928ccc71996494435f912ea4a3041408786910dbe0d12927c46d08e649360538d66a4970444011833b042549261188e68a48f06740868e0ea48b0f9422283fea487038c2398094a48301cc04a523f9d0a12b46cf523d8c4a130a857c1b3215d) (ReplayFast.packedGroup 6 0x5c37081051bae04cc033833b0202009474180410a463a243ac91ef0826492c7164025802e147c37081051bae00bc0868e0f0266019c031806b067604040128423091e02a40758d9f007a01d48f78721030e1ce471685a9016903ae37081051bae040407591c9023d03ae0828dd7021a383c0c38177037638b2054c133002e147c03380a91d0a039c06e8e2d1b3e06ec09f40a9804a04cc03580170a3e108c0548d6703863a242908525084e19a4082810f003a008c6638ccb094a12b46cf80eb03e2095c1268f1b022a18ec3488293068a08520f8c017004a070c74485250a4203ac06c8e2d021a383c0d58075026601ac28f8423091e1b840828dd700ce040472e81f104a239dc09f8323037a048473f87430e961cd43ca80bb074a142a0f8c13300d6009400b851f244a0452075c02503863a240868e0f035601d4021813300d6005c28f84270bae108c24786e1020a375c017833b020233246628cc71996094c12c825f0bc639a472e8e77225e07bc19186af02423f643a187491d021cd4393870d0ec602ec11183e124060b1c161834d0b9a1c92054c0e301ae48fa00bc6e1020a375c0998101002e3a0c02880a91d16096412f91091cba39dc7438323231e02a474591091d0e041427f8dd6815302a474381051bae13fc00b8e8301523a1c02886e1020a375c0808759231902a62fa80171d0604146eb813300d600946638ccb085e14c473b8423084e4894334912f0bde3b5435f824d1d0239742e5832315dd01460878111026601ac0128cc719960fe474280511d16110421d8e871d0214c437492250a0901460128111021e0fe474280510dc204146eb810d1c1e04cc031833b02020074129825904be39a472e8e770646442474384ff02421d2439787632196480c14083f324ae10e46b38e8108fa02a200bc10f0222331c6658017086610d436e4017820a375c0868e0f031e04146eb8133002e39a41288e77049a397402086e1005e0434707810f00ce01ac19d8025198e332c14687430e921d343dd8f350f8e03ac74481f108220f7c7408fd90806367c27c870f0a9a04fc74385330a0907c60998063003a123c24e8d9f0e1e0332075c1051bae00bc19d80410dc204cc00b8e69049a39741288e77021a383c14687491e6a018c00e84131c5a03ac15885ad1d0903ae0828dd7005e0cec02086e10e923cd42098e2d037e1d0c3dd813300ce018c00e841107be3a047ec8d9f019a166c09f40178dc204cc0338063003a005c6cf870f019a123c07581f11cba096474585d9082a1eec3ed813f0a5a153c74341f1802e367c020870f02ee04cc031801d019a03ac2578e8503e239dc24786e1020a375c19d8101064604743a491ff082614ba0bbc1051bae04347078cc7199606348968d6681d707c473b80171b3e1b840828dd7021a383c0998cc7199603ac12c8e5d02ee0a340c68f992426359a0bbc13301d6096472e81ef03e239dc00b8d9f00c6007438780cd019619b4159848f081201ac19d8025198e332c3a187bb0e4e104410f83df069e3a0473f840105be118c88e84b881d73a240f88e77002e367c0998063003a010438780cd01960acc24782190dc204146eb802f067604040118e8b04c217643da8415001e07cc3de87c30f763f243a2876f0f621c4c112835102ee1d6408e8321064a17fc0758281042903ae71686e1020a375c099806b020200946648cc5023e13e42018e8109f60fd441180990f6603aa0f8c0171b3e007409980630e1e032c15980cd091e0cec12b825f1cba3a2c0f787b482ef005c6cf870f003a04cc03180cb021a383c0d0904b020a375c0c382b3019a123c370833b0202332466283411d1642942ec87b51422105451e800f03e207cc1a783510f7a159c3a28741023a047c0bb86bb1de90d061ac8041002e367c387801d0266018c065810d1c1e04146eb8187019a19b424786e1067600946638ccb04b239741a08323051a280c3a18749069e1eec8ff8e7f0822039c16f83df22263a12825d21502651c3e0ea81370376043470781051bae38b40c38e890ac6271a00bc13300c6007400b82b1093a3a14744875900821b840828dd7005e0cec2d68e2d248e0364229401780821b840828dd7005e0cec080870f002e10443de87bb0e8a1c4c06c80dd1c5a3a143ac811f09fe16cc7434759820a375c086818f1c1d1c3e02086e1020a375c017810d1c1e04cc031833b003a1c3c20a84110bb20f7c7458e8104b2097c72e8e771fb23cd438f87490eca0a343ac818d1acd3f660998063003a037406b8fd88e1f0434707807500821b840828dd7005e04cc031833b020200743de87bb0e1e1c4c1ef80dd01ae3a047ecce850e9e359a370c1050dc104562119221084d044e08a81129e6301c406b80948f6f0a4c31d47598646432c1408f008dd7019c03181ec8dbb3a1c36e8e8a898300cc21b8f348267041409944b5a38a02521ffc075242d0fe6216843f08623a2c7418cc7199610dc21e8e811d0e43b488d86ac82670cec080801d0036375c01781331d161b841fc8e870882043470783ff096a05442608e8501fa494c0368e81088e14047418041209647bc236818d249913066eb83f91d0e13fc26045e58352485a260c10d1c1e375c0c784b502a20ffc0998e8b07f23a1c22086e11bae0cec080801d003647bc08f8041007a)) (q (ReplayFast.packedGroup 6 0x49de21f84cea33313548cc527584f20efc1c452738292114a938c03f007a0b3a937c6990d3e1bd2889d1130ade15f44ec4fab9f56417a79bcf3706c942461ad832893fb099c17c880b2122446a4fac9f505e627f2936c4090bbd49ae2b7857d13a9201e10e88069f973f2c2675269a19a12e28a8d05f1f1645423aac10302861d52931c16d24c5499e10c8836a4cb196433a40198ede0062931d2551689450635b864322821922930c16d24bf0e7c1358374a4b3192c3fe877724b20a2c1f8808d09094976740828aa4b3192c2e75255873a420a2eec2190bb9494e30d8374a4a301ec0c2524f803a04b2926c1b703d9492e33684b8a493044c0c252478eee0a2a91fc26710160be43ce8eef0eee1e9491dd11b032e0f5a91ac16d1485422632d87810fe2201c8448f68a4631e043f882cb0cea422610c9088a0b70c6482d412f820e04ba751c721223d378e7518de2a0b709c482d51c788c6471a912c277045607ea911c16502e2275a90dc4bf08b21872238c4710ced485e26e8402a42b1354909c4630911483e50881d8a41b0244327828aa40f0e941eb520380ce018418251ff84b60c128fec20b055d396e27f8e5a9d4713fc2818ea2a3d72d0417b8aa29bc7378c27e8de4a3af056488151cf84e60c5c1c7838aa0db0e3c83651c988be15aa7cbc6591f2d471e26a84be9be709e41c444818a0637ca23cc479090218ea8e2ce910ac638428dbc07d014d45068a08674a333118c7c951958c3e18b42415121889e100a6aad121032a35528c7c65b0ce9463636885ee9edb00847b650ed877e43b28c5c0570f8a133a6fec06500d207b26aad121031e37f269dcd55032a065c69d51219b5e062c6de4e7b9cf644845455171883e00a27d4c2191f5145a607c81c2a2b317dc5fe5153898a12128a7c0fb03d9452612e830c9cf70be41798ad49c6739ec1e583cd1c6544ee23989a68113022403d84889cf739ec1e78e3ea26703fc186512185ee297288ec58717b51cae3958f2aa237191414544e78df6139c411511397e215c44f64ec1875e165c7604f938cda3e4a884c3a91ded43d613c83bf071943ce1d785910e111c6e7b4871b10293b9e18b90f3020e3b9c86f8344a1e70c5c8a1821100ce095c0968344a0cf09c48334b0f961e0e8c1ce8b24961f2d4c1d48b0ea1df19ac173914f0bdd43b613c8f2e8eff198417b877ea1cf02fc25d50d5820a04ea865c949027e053c1a250c98d923b3c7778f530c2e3e9a851d01110663bbc76786b10c8e41541ba86890c2e3d4a408c64b102142460c483d690230bcc4088f9c86a3196c1a8507184f20c5c115905b841607ea77dc4df1df5415e13982a89f33409c892477f843a1dfc7cc504b8cae0be44dd503784d640447d58fa68f431c044198eef07461b247d386171f851d3641986170e991a1e2c881710e121c1c30b86150d0e1e82225c44b08453e7e17b8f9ea0571c047a690a2a04f007c011817ea02b199417b87ad0e113f6617a826322b20a2a3bcd02b0ef220f27e1d05b1ea53e662fb90149dd716847754edf8d563b7a3d8c6f90f611d4e320875287ef10e41fb4f438dfe40da3d9c6c90f651b8621e86e08dbb110436e43e18c820f821a8c64106a1179606e85e48563165c1584f3b8312471a799c10521213c9e33191528c27184c8734f1b8c42409a41bc65b106d3bde32b91708d231104348454f828a153a146c14505190ffe06e83fe9deb037490b4ed98296473a741c03523313a0606b90f29cbb08fc8904e0f848644ca6ebc45121e90f8e2df83e2853303dc14c4731895e1cc22f3c44b0bcd11ee226847a8267119c0994d9f81da48d2664c25724453316129925895df08e48654a3d8c42465251cc18923d520ae32f882a9457035c877494384aa4322413c6c5104d206e362881a845f093c11747fb806e1fea3fcc25b0ff125064a18940942301e49064a03888a43d241ac0ed23ad1f1e22290568f8707d479d47bd888a3cca3ddc0391e4d1ed633680c905dd1ece1da91691e851ec62de8ed91ef11d6617b8ffb2219141618d85048ea7416c8b8474f828e46323a6ceef06e1152e0ee83d48a8f0e8c0b6916906e90cf6304861121c9060e12d81828533095414c830c82630564098833d2455014e2a380530a951d2e07c80ac8a23142428886ac8e831b542f8473183aa3e222f3c5e708491c9607984af039e3e8a387c625097d1ba60818147031e4352370c499099d1b76125814d0e411a460a685508bc703dc0e1459581ae01c424c921b0acf3b6c267454f8646048a2a6c19d23f114be0ad812c819f03cc067452584ba3bda290c089010e18ea285c0f90e9d141618c8028885f009c108441383ea1cc21fcc1511f850fde8c583f687e71bfc83843e185f2417c1efcf5b0ced0d4617b8674868317142e186a70d36150c19dc44708490c961928a391456161c5214325864a2e742c78bd0864b16542c58ba685db055c0f642e585da18bc17242c78cb60b32161c8431dc6420a158d1490ea6212c77c405180a2120a149cf631daa0f94356831d0051088e2e2840283e718fc89d41f181ea070e03d8f0082ef35fc0cc8df48267028413a808a81d720d46fa40a99b563b2424b8ec680a319447808484804b04b48b1812a802f331c66580170dca3a1a00bc1051bae009427f8016804b10cc0288e82802f) (ReplayFast.packedGroup 6 0x33ac6428ce90062052c21e85510fc23cd4020803f109e339c65782531e254d3e2e1806500c6181a9a6c6b10caa25328d4c24f061940e62278222976b46a464d455f8d3618a431886a90d42170c34a86f5269a157c2d885a7207212e488991ab1a522ed45ca858717794d3634d86950aae1bd29a5c10520654d2634d86950ab61bd28f3d1e7190d4d1e34d86a70b5e16d42a153458b8e0a5c108c2550421478664d91e119054d0e31886a70c42171434a844d089e122428b8404a3e704348f953418a6212e299fd11323554a566718ccf07a2322a84bc6bf252a425a99ec7750ef94a0e94183868e1f187c387533b866e0daa91ec61f24794ce622d8f26a66f0944116483f84c620fa99ac6c907523fda999c64d075a457c17982631e8e211c3bb9331832e0a2a997c3a91ef13ed67da80b4a65b19447cd44ab88ea126474044a5888e12ac27084a50c75428623183fb255d0b3e23184d509790b26167861705911ec613383b70f3f19943cb46bb8d8e1e7a327c65d04ce193c3d8411b8d76046a6d4c19d1b510dde2c484e90f3e42841bb88430c2e1c2a8e4c4e923914cae7bc8f65104d4ca633e8f52a64f1b1c2cb870aa64b1a0c380465f8d96197a929c3a30b121b1c274816d0ad61e7c929529f8b764a7a991c0f106151c6e322871a8fdb16ec32387ed20214c8635887a0a1c70e8c3cbc79726421a0c87153219ea619f43cb52c5876a3bda424c6410e011c5e38b88490fde3eb486cc3a321b144fe2f985ef07d2112a7c5c6bf082608b41288342863b0964108427d863a09f41c64f478cca3e747c587a50cfa44fa3f2cecf0fca13a42c492c51ffd197e32f8f46a63f0e9c95ac1dd1dd146f61d287588e9b19941d6870a867b0e8c19e92b50e9a1c0226bc6bf007200dc1a3434989ae46f2098c6bf068604c41a449ef85f227ba758cded0a063ac2388c7470e22011408e4f0584e60e3c782531d8ade15f44e3531b807e3f02346c68d0ad53e2e82f8f8b1f394c462dd93108613196c7a5803d06114c6631c8482a62f0e8c7e1529987524a6298acecf1f014c4e07480e305154c463258f08a61f0ebc1d4891ea61b0ebc1d48a0ea617106c25c440d881a1c323ffc3a90ffd4c261d6909ca60f3d3438453058d8e4a4286cc7090e0e185c86c53038a0237a2980c59f09753e3e2c68f8e8d1305947e1868920a9428e1d190a2a5ff3d3480852fd8cae1c2297dc26325f30bd4163430984d60bdc808830905994bde2fb882aa4bf03fc2704f4b85ee196c37b863f0b760e7c1359011107620cc41e87810fe2187477787191e96433c945918f24be0f4c1eb823f01ba124c2fd84d10292421a947c6c9251d4bd6020803f19914bce2048219199146d6331858d0e050d4641d87f106a118068da860082fb02040be4f9785ee3e5a978c6d30de94bbe07d830ca28f195c17c9146a5db0be47cb5015875a4052975c0c91f263bcc26c8426a2cf0bdc1eb4b6785ee098c88d4b5b8d92459a4c7cb6716b615dc4c74fc184723f02974c0710165178e14e85e2a5cf04fc09c86d3225d060e227803b01e2060a2a5c3a70a954b9618f838ca5c703dc18652e18aee2bfa6a8cd51033236fa7d5cfab1ff14afe22e861c9f4f3b8c38a8fa70c221c02343c3b90d0d1b8606e86e08bcb01d42f252a18d8e4afa664c6c52541192635b864883ef07dc664501fa03e37340cc8d5ca5bf3b8c80052dd979e15c44e652d980d24b6296dc0c91de54b6603084e0a50b166c94252d784d60dc27cbc6431f2d4b56138822ca1433b8c7b890a0a5a7195c33952cd807e0d5a360c6c10a26145c1fe92cca14342842b552d18dfa1994135861ca59f0f0c0ec52cd825201b2965c3f10a351f9e22087208d0f1f9c7728686a593165c5e752c78456416a3cfcfad10961e7c38b84e90b121c2c962c6150ad54b0e0b69082a583198c2c6870aa57f198c2c9870aa573199495c528f862a0ed494752bd84de0ba295dc6d50cd617ba147c28f053618ea95cc663155d42562cd9094a56f18dc175520d84c60bd490652b5867a3f0a144c26305ea0a228adc66b22b542ee08781408ea7195c3a941cf839e42ea959c25b1e514ac618b8349020e450a957c41b07dd42de85b8838a55b099c3d9505d88b619cc82e849ea55744bc0a050ef84ee43ba954c15302794a9e7768ffea54b195c7ff45218a420612872c3b70cca09ac8724f239e462112951c62f05594a8632e85dea027099c3269012a53f18fc30e529d81de033294dc7050ee54a66331928c9d3f38cc74f52979dc61a2c407508f84c60bcc8475295807200dc1a452938c9a1e8286ac14f21a9413e21086d50cd2413a948c3ad22bd02c617980b0a4ab3b9492a528f867a1e828afc6651ea5204632b86411f851e6e13188108c331e6c422915e8c271864309528d8c9a3f0a887c065221d4a0e941838ca493148492447898f121e928c7c2f7231d4a2e17b865b0ced1d560c38754a48f193482f82f304c6491c41d52898e8e1f4290bc26305e64832410c489242e122a305c6f7073a0c54367860b10421c02943c44110a14a1626a85b8a50709cc1cc51998b3e46628bac4c522ea1bd2940c16524a91a2e30c868b06e149fe0b8816513b143be11590eea4fb0e341c48317073149ee21f8452a4f32ce41d28ac4836307740d851398d2e44e22cac43f0b29)))) (q (q (ReplayFast.packedGroup 6 0x6c04b86a905fe4b843c5838f012e1aa42e38695147a1f545da4a3d812e1a6c34a85b50dea4d3c8cb81ec8fab0c7479983468f171aa45e0421b812e17d410d44cd8a1a1bd217fc4d71165086e9a4933e8037170c2e386330c520b0410d82e90462019c03180b306422b54568801b06220bfc0f686cd06b618cc31482c105d2086404b8c35190a0d4c0ce878b14a24d94523421b81660b041908ad515a2006c1cc82ff04360c841ad84cd177e025c0c58c84899b17d404b869b0d2a28f40f685610de90bfe2e189e71496059c5f5421b864202cc0e282c115aa0e641708ad1160e0c8404b835b050218cc3108cc319de32bc8dc821b055648dc875846d09aa123c67480e9099a1f5417f4b078642025c58391b90abf4d242af4b0781660b0400d8ad506422b441cc86330c420aac91b80ed21d613545ce8b0714a2062c7744b9d812e27b41ad8ee92226330c6778c9f03b6039412091970dda213a583c167256a2fc256ac01b02c60c8405986330d520e341c9401b864218cc31482c10166025c2e1801b15a20b9c1758c6d1dfe2a1c6274ad1877e0e4a00dc3212322006a543c0370b8e171404081070051006e19082c10166171c543801b00ce084c5684a878642025c31486330b860bac1748eff150d006e16080b3012e04e456a90eb064218a431985c30b8e006c00e80cd00c608c41098f1b05ce47041be839695ab0c8416080b30c5218cc2e180c115a23bfc1738097072607b41be935e95a30c840598097189e2a1e8e0891186fa0e4a410d27f246a24a2260c6290c660b9c15b8d0a858307141608a5d15ae2b2c2e18ad1202220ec3f8916515a90b0616081c50166025c1c7895515260d6c67183c906fa319c0de9191190a061c62542c1838a2b5c56586470d622aac18a905512aa05b456242bda69e452215bc5c30b8e0ad6129823081670714678809719c202cc1ad809725c21aa4319838b0d2a135c1a2936d1e6502ce15a80970b86171c1e2819b039206f40e98c6923ce321c61b8075045e036465880b30e721d8415b8b03161a2b8487086b119423eac57742b78d52171c34a84d706860d144a1934a856b025c1ad8ce0838b170c2e382b3046a07141e18cb3043a2ff42e185c7056608d40e283c3196608745f990370981071604b86330d52170c0e282b507160af410e89e7056e0a748e78b0706b6319c0c88c16857b170c2e382b3046a025c657835b0d5218cc15a838b057a279c4f0896d0cc20e3c49e89ed1fda4d943be42bd8b86171c1598235056a318c35486330716071415b829d0322304215bc1c505660c1a15ac5c30b8e0acc11a82b519660df465842b5838a0acc2e1821d12224db41e48a4b13ce077464581d782a2453a0e2c2b3012e170c0e2821d1222075c9b683c9252a333c8bb82bb1871075e2e1821d17e60acc04b86330d520e2c1c683c903ae330c632835b160e06f41c78c83150e2ff44f3818926b9075e3548633071a170c10e8bf3012e0af415d82b505e62a1c8e78bfd160e1bdc1ad8c67186a075c676882117d507162e185c7056608d46598cad079232c41be85c30b8e0acc11a8c631802025c657835b07a232040e081c5186632f415b82c11cf6473c5818b0d15fe20862b487ec8983263c10e8aaa812f4d4c37791ab193a130401d869b0d4e171404b903904461014501842d089a4cfc6608cab1a4e3474691803f0062208466385431a52148c24a8b9c998f16bc64d814b01ce3cd48898fba9043348c23686290c6218842e284b9059e16bc64d8821029646740738ea2812f1a9c34a80970de2464428b42af8b3a3cca04fc06900d60daa04bc36706d21bc404f84c10b8a1004222844d085a019419091ab00764d4c37786a70c66188434a85172676049c7b1806f19ee0abc1868d031942331c60c8cf908ea0a0c338809699ef33dc658936b19f1027e260803b0c621a9c310869507fa145c093806d09be4d8404f8488a6df4dbc64850d7a1ae110421f8d1ea1af435c6935371886a10cc693536f9902176464d51ab8de2476426086a70d2a46ac28b8222a357130437891d900761bbc353869522264dbc9b885af0a2e46ac64d919d13894dc6222844d0c5218c425c937123562e5468e84951a514dc635386950a2d4dbe260844d23420cd467c443b88761104688533b82b24cea9a9c5c30b8e461a5e3c4251a192f069b690f4977f4d4c4f548ed84b644ca260c6a70d2a1bc4289933f26e21bbc2e18d1522264dbc5df88ed17822c9431f86550d9a340c8d88c5b178e1bc48088d27107610e40a388050fe215447b386730cea1f8410d82fd098146c619b91b0a6e3444c5e2936f8d4e1a543788512a6db05e40bd8f62a6d732843198621015a48dc14082a9186e2bbc18580dd092e1d741598735016d4da62e1845520793d760a9922d207d280655283a71401227e31986a90b8e171444f8aa5073a2aac7ae838ca017402c0c98189188d08462e38210a6cf307423a8d0ea6cb1c5480853639816320c1418c7ea6c3171c2e2805900514d7e6328c6707a23172970cb0d25c225b29aec6b1248d402e8058c48a6b7093c7b94ca3a2262f1a627cca319c60c8c627535988fa10029abc5c30b8a14c4213450d8a1a40e29aac15103d93fee7fd9010a2b345645fc53538b86279c2fb89e09757195432c8baaa6a3094c7b9484f993e) (q (ReplayFast.packedGroup 6 0x31c48ea84491fbe344c0d081e68893045c17fc6310d4e188434a851b05cf120c2bd42bd831e066463890fd18390ae607a815d249908ee2e382810506437c652423982ba453a112cd0f01d2037407182ff19a5025e9a9873702a6025c68382250472334c11d82bd183a0ae461e81d305b2032c00e8138857b08e4669825b02a6045c35485c712861fe478542b98e6e025c68382250472334c15c842d02a632d401f802f01ae4ba40cd813f0ab234440a3875c857308ec12d81531eba01b40cd81bd03a600d46478c3d183a1124974423b8b86171403280f101fe03dc61e8d0f183a28ac2478497178d08e604b8d0702a632d401f802f0c5218cc2e185c505e208ec11c82e903a604fc09c801d057a0ae403280c101de03cc2128c8f1a1e34340a191c28573054c04b8d070c6618a4178823905d2074c09f8139003a0af465a823b007e00bc1738c8f02860ae438e42e782a6025c68386330c520bc411c82e903a604e400e80cd027e0af465a823b007e00bc34d859b05ce34447a28147095a1c7421e8d0e85cf166c31486310b664d0215ec69b01aa03a407280cd1a1e323c25784ad0b663d1211cc0971a0e08e406a80e101ca036c60e8c8f187a01e40de80ca8573170c21685cf207a345211cccb5005e1bbc68a85cf069e051c3788d10844b025c6838153196a00fc01782b3044a334c11d82bb187a074c09c801d0196035407780f3191e343c0a1871d087a3fcc3798d10844b025c683825b10120c8415983c9033608e40e48c8f18e211243aa4097996a089404b82b9187a334c078825b05660c2a112c39b0c5218cc1128cd305ce1f5468782bd00360ea455042bd8ce20af23eaccb5044a334c11d803f005e1bbc68a85cf0faa1c74072876a8fab050c3b5c5b7191d0896112801a8ebb1f5438e422584b60e6c0a98cb5007e1dac01785c30dde1d7468a836b0de208fc68881470e3a035443f8d0f11da0c2c44f906d1a1a176411283b5131d227e31985c30b8a111c91684250f6a04e243fc0e701c603746478c1d187a06ec781484f81ce079a3eac23f05790d3e01f823f0e390af63778d14847b31445498cb50d52170c34a835901160d1410e8ca5068e0c8c4b34239837a06ec6838097187903ee07d83590d361a543ea40fb81f6022c159825d0615022e0458149029a323c2da8d10811708e4045875d047a00fc2e382bd1286438460e8321005a3cda15ec03f194a478c0f78ff081171d7415e8037047a00fc31886330b8e0d3c68381051e663d8c427819b03a607240458c8f187a31c44a18149089247e48f190868f1f34547f985b10875112606c80df187a30740e982d900f2035406542bd86b20d146288ca5064607bc34a814523b608f401f869b04721d743898fc10e4e0a0411082bd1a2a1764686878f08921bd23c7c5c30b8a109c9ab851f10a234423aec5c3085a173c7ab8d148b9f10b421d843509834d5c68643458d521a549a2834521c108e611e80d5047232940f7855f19a613042e78c8f0e4e087c1a781512396341a2afc0e501d2157a2e7c78f04723294026823d0982323c2e78c3d01ae30743ae9183003a213c1b28321064645fc628484f869e341c0a881bd02711d7614e8cf48b9f1304647875d047232940f780d50c661aa42e7828115de383c1908c5119ea055c543839303da07041c645cf8f1e08e4652804d047a18cc35485cf1a0e0d3c1b28cf506420c8c6288a87071a0e422e7c2d9060d08e611c8cd301b6038461e8c1d19ea0a84508455f991e16dc68744c181b2037c17fccf5187a307403c80a4858347648d08c510642064c0a1811c84734d1467a421b87a2323a0e2c3a91529025e2e185c705660b1411a8cb480bf1eb47bc401b80360adc2af401b80360e6c31486330472017c50082ef038a1aa41d382d310fe47cc1c6405f8036071402f821b012e0e74570835b0726338202fc23900360e6c44f819b0436071404b86330d5218842e183850f160b0402f803b007200d4459839906b60aac8d38f5719dd08e60e283a50035086e0e2801b074a086c00d839b113e280210dc01b073618a431985c304363bfc173821120da071400d839d05fd086e04b81c500360e6c3148633047241b41ce82ff05ce0adc10d42ff96ca2db435886470b86263c1788b6b0bee195433a8f5b109108e604b86a90d2a0d1c1a1801b073618a4319823915260bac543838d072908e604b86a90d2a0d1c1a1801b073618a431982e704720bba169c3a7073a2862160c90d0f16291a11cca8705a60e5210dc21b19de0f2c66f41c593062cf45a2855f0bea404441d87fd0d62191c2e783f10d4e1a542be86ed0a262c9200dc01b1306006c5a280b38aee2ce200dc01b152602cc9a281c5012e170c16084c122262b4417f8ce3193e32bc16c83bf0472157c303934f232e1bb422a914f109e365467442ff838a02cc00d82c109820bc404b86a906b60bfc3c58ad507ae1e9c38a8a3d071e0af42af4ad58abe0af41c7896d03ba2822568c25d0abd2a4e2e185c71497093c1184a3d961a404458144c185e22b2c56b8ffb06b62a4c1c78306858302cc1c980b300364d1404b86a70d52170c34a83470abe3d5c37684510a26479200dc6290c660b0410d84c100360f1451e81d305d128f604b869b0d2a0adc5da87d58b6a1bd22afc0970abd006e05982c10436) (ReplayFast.packedGroup 6 0x16ac6928c25192e346c01680d702ae10cc67f8f170a760cfc6768ca9029a090c391421b8b8a113487d4207844601a409641c3a3361614026850d0c42170c2e281c3089a100490a87bd068216dc64a8c91093a079e2918b970aee2e6a0e1c5850c62013405786290c42170c25f84890f7a025c07dc499093a345a04bc09716de15fc5d240978aea15dc5b8404d838601342da8c8e812743c4049404d838616c41038c7101f6079c61e821b1a2606940268c51020e343c25580968437081c638921d0385081e0e185a7038616c41038c8f0316079c61e8d130ac618c43148d0f097e12644d642078b6a070a0f3c1c303ce169c68941e7843618843188207090601346288a8718e206440f3421b809a31445438c710ac618843188207090648dc9b3899c840f16c40e1c6950d4e144c02691e518a106d634a86a70a26040e310863105cd03ee0268c51032e33d460e85e30a76334c1e88ce4812f3a0c60e408b820a3d8a02ac321232101360268ce5012e334c10d80fb183a03d404580550c6218842db8483057903ee045819900a9025e0458055009a33942e185c7012e30740c980fb191d025e0268ce50b86171c04b80fb81f6292c65a4097811601540da91d4811701346728117048e090c66983451949015602a8d0f009a33940a28117005e022c04b87930e92081c0e18c3d007a1c743af8103194a0c8c146811d18e2040400982031d0630741418cd3047a0d92081c0551a1e081c017808b009a33940a281c3187a00f438e8fc9012e1d2408b86290c66171c2e28039068a334c1128321023a04040068103005231c403d8c1d01260a0418e87bb1a2a32d4174867105762542112c04d022e0d14669803d19ca051401785c7069646e410a8cb51a2a0a043c141c380aa343c10380970e92022c0268ce5028a00bc2e3822519a608bc652803923e631c4081811d06420d2c8dc821519ea32d468a828105420d3c60e8fc9038508be04b8749044a334c02a8d0f040e022c0268ce5028a00bc191828d023a31c4003801323e61c7401a875f183a0a0c1014225809a33940a28117068a3294191828d023a31c408084af23e5081e0268ce501aa03a406e80e301ce334c61e8c1d191e03ec03c81bb196a0b5c065409780aa089404b41ff849e0b5c7b94097805e0154687808b009a33940a280971e69079e91b8c1c812f00fc65a804d19ca025c1a58ca50646215a04bc1170d52170c34a8eff068d022e216843d086213046884055809a045c354869500aa0d1c1a28cd319ca0f443b54055809a339404b8c8f237e025c647805518e2040c0268ce5028a022c08e87490ec6045c1a28ca503fe079c61e41ff8b86171c1e68d07045e0b641838cb505022bba0f3c097191e0154638808b01b206743aa4097809a339404b80fb152632d204bc1e7194a01546388103009a33940a2808b023a1d243978cd3012e307414181c2812f334c0f38ca501fa01546388103009a33940a2808b023a1d243a28743012e131408b802f0d4e170c34a82071256215c4b3896514223c0411d81ff187a01bc386851b01b6258c230895f1e6a159427f840b07c6110a103ccd303ce329402a8c71020601346728145011604743a487630e8a025c2e18281040e2bbc7078cb50012259c11d82b71a2908ee0268ce5028a00bc2fc855f0e39079e02a8c71020601346728145011604743a4872f022e171c1a2821519a60a040e18c1d054233d20e1c07301c2024a045c05518e201346728097028a045c01785c70646329467a8345237208541a582a119a634541408cb5183a038401f91e90e5a173c39040558ed6015406f80d9183a30f401a91f280ab01346728145005e170c2e383cd07a233d46838cd3268a178c1178ca5183a32d419181ef01160acc183828100aa4c6a04bc5c3046e092c8fd8d14809b025c7e48449009a334c21d8c8f032a03942a6814303ce1d7c3a283cf1a0e33d41be823b03863c341408ca507260c8428e8013023908ee0f3804d19a610ec6478cf5079e341c1be80e5032a050c04b87451f9218cc3108c1d0476024c882800d06420b0415583908a9b03e40798c1d187a08ec0388092887716dc224404d889201340ca876a809b079c0268c1d036b178c67a404d8892025c7e4804d036a30f4038854d012506d621d81e7012e1d1404081b5191e050c08e81011ec612be02d81c7027106d60ae81b5229d013621d844901fe079c04b87450d361a9c02680df01ae04746478c3d020205740da87250102033409d85b3095a150a21dc44901fe079c21d80df01ae323c78a8c3c8877025c7e485590126003437883212342329422493691a2a09142578d110876051c42045598892153614088ec83cf15642a68c8f012e31c40f38c1d031a040c2248745023a051c2d98d108ab3025c7e48c7103ce30740c687570ab2334a3abc0e1047647a22acc54d191e0c840ae90308a9b31c40f38c1d0892025c7e48a39050208ec4768cd283cf31c408184af0892025c3a2854d191e47540a1811d06424684652855903ce09149b48d148ab311242ac86f30f1d156607c80351a2210ec2198d1502a6343412f8f12895f00fc257454d8892025c3a285b30dd234420f3ccf503ce1fe466941e7991e050c638802f01ca1c8439c81e7187a153415d84afa6a632d20f3c02f191e050c07287210eae))) (q (q (ReplayFast.packedGroup 6 0x41481981cb1e6502ee3538695047901d608c804d00ea02ec648812d07c5079e3188621091104b62e28c91088a10042368a030d4e1a541038c0b1d02066c9ab843a817716dc057804d0c5218c42e181e70c6218a405784bd009a02ec096804d08a20aee2e18606825b02bc314863304ba094c66a8cb705d20aec4a240bb815e18a43188391097a34742e180ba80eb0464057804d0c5218c42e18409025a10541e38075097a348c05dc9b1089226ba05bc69b0d2a1bd203ac6a70d2a113411180b702ae01d42e2844d080211b4740819b01fa07b203ac44d0446081c204869b0d4e309c05d8c1500ea0af41628c050a1a16b42a142c58d4e1a5408b80b78b66145a03ac44d044613e4103803b180e01d412480db086a03f401e80af07f205448198101020a30148f78145182e3c6412b8c11181e0aec0f780b71cba1dbc39e40bb840e309c22680af00760bb405d90331026041460b8145180902ee1038c07095611342e284010c42170c05d82b326b630442ec82c5183606f490a8a2685db102417640bb889a088c27c8207015e00ec60384ab00ea02ec39c874720660404082811f180912ae0d585ad18490bb62d685b305d90f1e20484510956035c06d83c7040e08ec60a43c788a202bc610812b16e6097412983c719ae0aec65c44ab881202bc25584af09a201c426044d1815e102425784ab0b8a1144200846d016e1cdc7e48095098316dc1e3c4510c5218c431984bd184204ac4a283c716e512be228823a8957114415993510b6e32e415d823b19ad10562e185c51926113410382230802302c236802d00e2035c04a8e810e5a1ca40cd8735016e0acc20a935119020aec7ab8c82882b1ebc01e8c9b086a12ac64a850d18921054642814504961c8220ad353193610d4204936f082a147c4a444ab8d4e1a542a2843b9e66145a176c69b0d4e150c15e412d88620464026812d05da10ea230c6a70b8a1a542028401089e145a176c631081218a405784c5097a013431085c30b8a26bc4d882ed091210044cb845108ea309c224c5f713650bb60268631081218a405784c5097a10c406e803d045e26b417684430256217c3538695056e14342248c7685db0bb44cb444988da0ff42678b730fa208dc390814d18ce464419b8c68888726b44d4856f136910ee62e822f01ba302c03884751f9602521e3c25305d104b631884090c5202bc26284bd058204b2176c57313690b064da81b98ae626b2096c4090862037426787cd0e6a0ffc2f2812c82df03d4176412d81ba01d426787cd0e6a02dc15981ab03361f3c3b487d10fbe1d1c0b186310c5202bc26284bd0c661aa40b7812d07160f1c678412d8c6218840968489132d04b60cd812d01ea04ac0f6412d833632543748c492322041486a814f066e04b428f8c8509f205342a4416f833618c431085c50a1a113c81c840109f212242c0816f0582325c624852d023e25240dc42c181ea057c0f641b9828a321208cc0af009a18a431885c30372046462e8241040e324c06e818f1892143464a843d058211b41f184bd1922125c26787cd0e6a0ffc2f28167173e2e8400d8ba50817191c3588f7a87c702bc1c8c6290c62170c0f342c1840e324c05786290c6217142008445097a0b04648424198ba064460541198372046402680af007609049a593428583125c04b42418c4218c42e284010b6e1222095c03b0d4e1714034806700c2057c111812b08010466057804d0c5218c42e182070232079e3de90cd0b3612fa08cc1b90b5e0462095c6c10d4e1a541fe851702ae48b409541198c6201341038629015e12f41c882c1023214340f3824108da025a120c6a70d36150c3188629015e12f41208d171a320f8c76d86e08483090468f85230ac62e5a120c1ab0885079e353869b0a8618c431480af097a31dc0f38c72823301341608207072203d401e85c50816113c0af840108da10ec6398c75188e037421884cf18d21f443e687c50ec21cd408c85a91de90466017806f001e3c0405282810542319463082410a3a046402b444381ba0ffc39f87c5245110ee0d5818f18aa314c06e84310ace0ffa205c6950d361a9c2a185170816315c0c78c76881718c431480af097a102c6398c75188e13fc5c7440b8c6218a405784bd031e158c6298523172d0b0663c82c1031e3162160cc7919fe346c1038d210862037434d86a707221714286854307c61cfc3e284cf08da100422882c087c70374268819b21a90b0607a869b0d2a029c00e82c08723081c07dc5c3091e1ef42d780fa8583487c37a42078b8a11349ac41b98372081c11782c085cf156c81c42c1809a18c435386210b8a1a549a182230802145c2d9848881f703ec69084971a350af60a890ae856f156c28b41c38b8a1134200847d038508f62d285168477170c7ab4207840e08be0868e82844b1a9c2e286950a2e4862103c1b91892070e0cc8c0a8373013401d869b0c42171434a850d020e070c103822503723d8c044840108a2321c29d86f4837318c431085c502ae06e411784011e061222117c157037201940f64225840e041c286803d015e18a431885c30b8a349469084bf087a03743de8d1b092e086c2008e8308a23094694802d08ea133c67f87d10a761b74676421b8c6218848cd8488840f041c10384f90a1a00f42e185c5089a100423e821b0f7a) (ReplayFast.packedGroup 6 0x335c03c80a519f1040602a804d040e1a9c2e186950256435c09284610a2e11b4501818303ce349c6918d1d18b613fc4df8101081e08bc2678c7d0fa21d1c450410189fe1d3c90481011d0631f20f3c1830d4e1a5409285170b8607bc0f391ae83df27944df856f13a5079e0f385f71f7e277a0f3d26b13d103b607689b88307049402a822f031606546234125824a0134103805503b600ec2dc808b003a04e42ce813c824b0134095803b0d4e171434a806900ce018411184010d82145c0928fe7016d04ae2e2804d08a2100402a81db0b86060c09541c3887a133c7de854882570154026845102560aec12f825d19ce0f4466a412b809a114411280550b8604ac30381db04be09748cd935e8257070c02a818b00aa013422882070b8604ac303825f04ba46ec674412b80aa17140268451080211b490c84f9086601040a585c30c0e08dc12c85510fb61f843ef87351e6a447c09580311861070e026845102c301542e1903d1eae05820c1c7bd250a43320b0ccd907a233aa095c19d07fd026604c8c271846303c0a582452161048e9b88d1908823472090cd2308ea309a08cc14b029233aa04cc031005a303a03ac0e723e10156026805500ea03bc09581bb03d901d6026807500aa02642308c290c521a9c34a85b70b6a16bc6208c430a2e31148e384ff140630fc9a38b8e8133170c2868c430232433461f80990a4616bc6224119a68e16dc1c840998b86433461f91e50c52171408c8401024230ac2db82cf01323102090c5b7043504662e190cd187e18a4318844d07fa310425e80991856466c601847501f7266c5be857716ed026686a81bf01323112076d31d25b902662b18495172d015603a804d0d4e171434a8c2f00aa114490c809904761bbc07681190a2d03b60268075185e026402a84510b86181c6428c83048e324c0748c49028a00bc2e2921909f21144200803b0c6218842e3825304b232048cf803f01da325424480790052040409087491e6a4d5c79040ed8a8a089204cc5c500aa1144200803b0c6218842e3809903ce122204cc5c500aa2a1c62e850d192a1144200846d0b86081c05d86ef0476302c3038c91190a320c07d8191046e0104219814d0579015602a844d01e6026407692b3042103b609180550132326c22682230d4e1aa434a8c490a2e070c0c1919f068e46b204cc44d044603cc103812318fe1a9c34a93630132312428b81c3047902661038c0b19060384319862102460aac9b18c9b0b8602ec2e2844d080211b40798c7f048a00ec2868a8701323174642819100e6056404a8f190e5a32049b7876d03de088453d82b30ac61cc464b40559936048c63f803b0b86171c649843f01da143464a81611906478416281ff0ec204147b1807926c6461c640805515dd07fe07487d109a611b423a92371815058607685c50b8e00ec649816101c608520b0c12303fe03c40768a870076171c2e28161042b302c0f3c079020a00a20b0cc81007e143464a8c9b192610fc63f82450062171410a8f350fc2058464281e7080a13e434841e7811a079a0b0cc9b087e31fc1228c81007e00c410a871f0ede02340f7863304b63ca42228c9126de39740b082b3267645f418242158a1a32540a68c8504b63ca4222936f02c20ff48f2416198ba170c23a8191134103b664d8c93087e31240768c0b01c6058410a8145028e32140c18c94842b048c63f81ff190200fc64d8245006200ec2e2871d1f921d148f98c5d24ae0854880416181da048c01d86330c4247849b182ab23e6058210ac4f908da10120b0cc0b201624e2076cc4901da05140a38c850de23252076c5c50b8e00ec03c8029020231246498c9b024631fc3538695042a03a464181ff190207bc07682b323e631740c7824d023a1d0c3938e5d02c109368cf87f9190d03b62e285c7007601e401480ed106a032c31486310b86075409b9268842b326c0918c7f048a00c4649843f042a3cd43f0871d0e8a17142e3803b00f200a40808c49049a40e427c81210de2467a126cc49087e325427f8550842b1a9c34a804102c332442228a0326ae145a091cc9b0c6218840918161190a092c10a8c49068a11840178145091203b41628c952072113c6498c8301d2478464d843f0076170c2aa855d219a01b4648824d00824dbc30042c58d361a542a286f4842b0584108c69b0d2a13320b0d1a1066a321a091c03b0d4e171422680f3044610040918257234201b40b086c08247170c05d8c91086a081c605802d089a088c27c85c7190a0b141408211042a1eec641832119020384643833f1892070c0a281230e8a0d3a162cc850496170c05d8c91086a01042e2844d080211b41038c0b0132143462483450386051464182bd81c23b7204cc5c5089a1004236822309f2081c60586a70d2a325428b8a8718ba064403980990e5a1f7c348423d8a1a31242e2840108da088c27c8c0b007608f43a4872f0ec6026c04c80e1001e320c7078183190908f662486330c42170c2a78c8526ae05548d28f1926de24da096c25f1e510466103844d047603ec6058c8301c21714200846d044613e428686f3189232140e1814501361cb43a38123064246e48cf40fb8b8e0a0418e9362817712b43de4075809a01d405d804d0b6e03ea05dc5c3091e1ef401d8c91092e12746498c97089a081c11180bb015e)) (q (ReplayFast.packedGroup 6 0x376c11284fd1bb908ee0ea891504360bdc1d6824d03260f5c11d87a4849b07544384225806a00ec2d884851212237c1fa84751d2500ae0ea8871044a075448a884d0436016c02c8035005600ec02e830b075a0bdc6b589090b9a172c8c78d73102a207c37786ed1d9e1c646b28d6f1eaa0f5c121814508721b1c0f2885084774c54466422583aa245410d805b00b200dc01a805d06160bdc69a421b83aa016c44d41d5a01a016c0ea88950afa21520eac21b03aa19041128211116d089612681d48437403410d82c503aa089411d82bd110a093617b824c858b1acc35888e2857b075411d82f504c6086c3208657006a00ec12683ad20be0f849468f7b1076131436188c7212648c2126c21b03aa190432b803500763e0442387f122a619da11dc1d504360894806865700b6225444788810d661b241d4928c844b016c02c803500720174328827306160aaa10dc24d201a236c2be885c84230edc11241d58436075410880370076239445689050c8e0af411d86c7240223ba15ec05b112e0eec464423b8d6a016c44b86651f850896135879e83ab089402d805900ba2374443830b0072241435881d500b6225c782901711a9089602d8225112e2414358901311aa0c5c26b82f3075a08ea112c05b112e22b41318ee105e61de44824215843a4cd2108c56f0afa219a0c1c31103cd024e97a85fe80b708440c1805b042a024c15e88cd122a242446b86c9221216ec35b831504490af602d8215012608440c186b303aa0af446a87a111910af60c1821109f208dc4198ecf2212216211dc3591ff508de3598848842b08dc02d8211030608ec35988cd042a235c18b891509ae0aee1ac828c842b060c10a88cc847708dc15d805b062e08ec0c188cd11ae085610a92ac8577060c11b805b09ae0d6411d88cd122a0a361d482f91f72442211dc23b030623041d4875311f108ee2b78210846f08440c188850752222c3598753110d081e7dc870880b7016c11b8183040e220c443910d10663b3c8848884840f081c11b864704221adc0c18035007200ec137828d0476194424287010556131441d82f10fe20aec32b8676857708442b788f8851b08dc126c579042108ee0c1823b11ba44344198ecf221222ea11ec6570ce908ee108856f115108de4578207122a233410886b70b76060c36483a906223d54112c84309ce23f202dc225040e080411b82110d6e16ec0c186f900b600dc01c803b00ba0dac46486c906b61a3c6e984fb1cc108de140821100b200dc01c803b00ba0be41868e5f0a063742112c8af040e22b410886b720be20cc76781832212228a103c8ab120a24240c182072219088e32b8f6884234034108421b8ae623e2108c8e30422403480888e8842b195c48a4211842200ec01b920110663b3c0c18215117e232432b8fff118108560c186c9007600dc90088331d9e0ea43838f5511de162447c421190663b3c0c188bd0d9223941d48f54840f20cc7679109118907fe0b68e1683cf16ec7e84183a01a060a0d8c3a70361075632386411209060e88988ea82c334e46e081891b6504ae0a48de481270e3c803407180e2035c04992e8824b3cc424b8fca820303cc0804123888a43fa090c179063e43d208cc2d7049e4c8a080c447095a138205dce0f21ee0a32052c1a923f1026637f83928117141c28786ac80f326544c886bf12b2264c88688331d9e44244b74075809a0fc417f40558b86171419d404d809a0b9c02a406f8e3a3f240c4924080ab01bc02a819700de1a9c34a804d00f21134111851700ea01540c58c07183214ec60b80b704760f4460a406f809a01e422680750b86022c0378607009a113402a823b182a097c1e88c16811717140268079089a100426f86a70d2a013403c844d0446145c34d86f51e520d9c8c8406f813217140268079089a100423686a70d2a088c28b805501be052c026803b020a053c045813900de066c25a409980f2013422681610d4e1a540268079089a088c28b85c5080211b403a8c2300aa037c0808fc9013200b469380a5024632ec05d834e82030254798807318862a1c63b40bb9db2046419b8cfc814b01e403a8c230132349c68c805501be00b42e2804d089a100423686a70d2a088c28b803b0176310c0798a8718ee01cc04a872d2322029436040bb81be00b42e185c71e621cb411880a5846e094408c911081331714026844d080211b402a85c30f7a02ec254848f188634940d28e8080f301d402a804d0c6218842e185c50912100422880790132349c6118475032e26844cf85f71345026602a807901ce01342e2862100ea18c42448401088a1144216806b00d2101427c8461029604042a487dd0fc23f243b487c1024202940cb818b183e301c60c80411e2e0cfc04c40a58f82039c09284750b8e307c02080a5013104962e189a1133e17dc269412180aa039c02685c50c4218c4244840108a210b420284f90076170c8ce8c27024226844cf809b0b064d342694101809a171431080750c621224200806908c2147c91940a584260cfc60c4079809a171431080750c621224200844508a210b4034840509f2118402a803b1a3e30846918d17029600b406f8041020a0294858851f0a4601e4690920b20650296125824519d2476465340798a3e148c69081d521a901d602a804d040e040407380e500ea) (ReplayFast.packedGroup 6 0x27ba213c4bb08d2109a3e7c7cf1b911f561e883cf1bc11f466ec83cd1ba91f3e6de86711b9d1f361e88e848dd31ba471347c1849e01b23dfc02f23b904ae3aa812a8e5f1d2439792568f731afc1b386f48f631ec406f80e71ad91ec66a780e31c611ebe2a48ef28cf719ec6c980d71a9d095612a825b068d19ee06f80d91a5d19e633d86090cf11e8617c82f714a91e7e311863509111b9680886b121b51116222806c81b7036c0708d2c80e30afc038413b8dca04ea2aec6f50aba155409e478f96c20e7459c43338d7e0ccc35645378a6e142a0e5c1cb0a851e2e16b872b849e08b22e3c66f0c75140636385c688e70c7c39541619ffa058200acfdd0a02003400a84728f0707ec2ac477f87f600a23b8c77112de0ea44ca4771873a1dc23bcc7fd03e6279a3b8c3a313050dc6133864d264a0dc23b7c50d10851db629f8f1c83ab1aa40ea476b8aee15cc4cf476984ce1e5a3b1c64d0f611d868468f808ebb041c85e47578d321aac2894755828e052c0a68dbe85230a4414f84b6810f020404382ea8e9f00bc8ef4747a25e253a19ec3130d6a0cf23a2cf270ce217323a1cfb307aa052c294423182da0dda0fcc1f904611cf64108a188e771b2436286c716511cde078806c8e631cc46a1818f1a991cc60c881991b711ca6129806c8e23136c26c806c8e1b16242c689aa8ba31adc2e846f393160ed44bc45cb8b961b32376c9f114d2059c49743538d920d4a374ce550b96393a370ce3b1c4e0c8c6e142df85be40bc31d46dd8d6a4a3a366ca8314f215dc49a40d181a6034400f806304590dd613583b706e91b0692a91088d230c4c1b8468f8d5a144c1f8804c85870b0c962465f80c20daa316c31f02f20e1a300cdef06463992238c65704ce0be41d18705043e43a440a84708bf3099c87145e584b2097c1a344fb8cba195c566445188a20f9c201419384de4b52005c25b04ae0a9a002c00b0012001c002819309f645822ecc02d01c23cd22d9c6430fe211c430e45ad8752400c3ff4473a48611cc3dc45a9805e050c072871288230edc85c428984aa0d0a10fc2670cae0be494d911a815b1a0c424404b8df64afa019c0ab015a007485440038c8a0a22000c0330bb2000400140498cba3ffa001c57710d9000632080010fee16b42bb8868800316a400085b3121500067679109000217dc46140019d9e195488487f31d9e000c000804b00921b148da8fff2522209c40d84110ee2087a018c02d006217e22ecc0330b6623ca226c44d0bab03e427045c584ae0daa019c5a90bb200cc47385d9122e16a448985d511e2166c17a8409120e17dc2e287f51035175648b85a9122623ec32e8fff108e1ff448385c58c7e1712019c917120e1754489865d0d8a00cc2f285f70c7e00d43fb87e311323b3c3f988190cda09bc7bc8f670cea0e6c7d445d5920e1adc01880331112192c2ea87e31032459448945f985f20a122f2c6b703e517662d485d9120e17dc48945d991c216a401880331226241c31f85d30fee3b3c46586cd122e23ec1d492c08b9f07a40f5806c8b9b20ac7b28f608b8f165c7bf85c68a1f0eec28745c78b2e3be22e2c031006617dc2e945a98b52243a2d9c64720223f8c2d6c03100661ac42ea45a991ee15dc4354289805a00c4144402b80561e2a2d2c02b26d9160601586c08af300ac8b8456780563bea282c02b0a090a4e01582928a4b00ac2924565805644f22b1c02b20d5157e0158eea8ab300ac81a455180563d0a1f6c02b07d9153e01590208a9b00ac76f454980563df229fc02b1edd14ee0158f828a5b00ac78c452380563c4a014c02b005101b6015806c8a3b1bfc0c0450f843a143a28dc6a725960132287c65f1eca4a82286c5bb0d720c44411450b8d4e1a7435186972555141e983884889f700bc3884309873e0c2226bc59f25d5118632d846089a70c5c84b44d18dee1fb21bbc6c706ed113e31f844e85cf1684173424d8d460932266c64726410b4e1d482d2898318b489f434988c60d22182c0f30609061e18b8186897b13cc95744b589e64282257c0d725d112ae35f907887e71afc1f943438d7e0d0a254c6bf1dcd11863228fd8889f19547cf44498d7e432a21dc6bf1da510d635f92b0885b19148ae4415874a1dfa202c3a92191100635f914287ff0e7496143f983663cca1fac6d321550cf6363833c87c713b42aa925a878f0e541cc837f068f1afc1a343918dce1b6c897422182a604e409f853f225d022e0ad808b218d006601f8019044101be016806e80231cec3df80b5002210421a8c5cb0a022baa1a2c25110110c7601680e30e3d0c2e2858514860b12b406642ff889a100a17ac4ed0da63faa176c0c90cda0efc82242e7805619b436a84210be64b6c11581371ef90b3e4908a2d0afa2902162c5930b3228ca15ec6db0dce044a126c15b0a0e431a11dc6590fe21f2c263905c844b02047e6421b8c8a098c17a828683ab00ac3528faf1f29061e35f838f06850176328827501420aaa02dc15310121afc97340599fc200ae02c802b10ea15dc48040598056246201dc351221900e61918e22806f064c0c38d48806b18fc1d686651f3e3d647bc402b8056016c02c80350072017401d830b006e358201dc1d5122a0bdc10d402b805600de0ea89150436016c02c805d06160bdc11d8037201a23a201bc03b006e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc4771871924a60e8c4fe8ba50d1629fc00c826d02d205ac5c28ac30cd62f8c18986a324b6144c093812907e21f1c1fe83030bda17cc2fa822b0ba607f402e43138cd61af436885c32132119c23284c10a0a08ac29d868e84db18fc5f1416b87461fc43c0826b05ee4a2c9688493058d05a622d823b25a2139200ccfb70d8e195c38188431ee2494c47d83a31dc621143c686f90bae104457e82b306263f1c3488b3702d605a413689bb1fee0bec00c8be30d7213aa19ec33d0e26195c50c840d90861c542064a199ffe3d845a647138aee2d72206d0110aee2d6219ec33d0d8e0e8c2bb840d0afa2ee2206c6410cae3f0c35986b1176d0cf619e83a30da2156c27c86bf0d8e15dc50c86630b263d843cc8847108a210c425816b02d21fc43c687d90e2a1c648088be10c82141c51387970d021a0c0c5826d259a1d0c2d683d706ba0d6417e86f511e617d496984c90e461c4c2068526944f40445984a199746190432b9317142b1ac45cf433d867a15dc94786b514171ac457b433d8aee0cf456d49458b0e2512208cfb715fa10445614a018c823d5410888430e2a452a272c66b158508c627286cf062a0ed4118870b17762f8c35b904693e32db437c86cf16da2d8c56f876f1ec127be1d28661131526fe4a783da93730fc44d8c5f70dc926ae1ad91bc89d716fc27588249053087441449a189de41ea4cbc65d1375262e90b933d211d254621f918a8477190c11d494f831615aa4a2c16d23911a6e77283fe84af1a6c12b4943898a19e240ec3f10dc910461db8411103924de17b89ba926b032449a437387460dcc38449358cda0c0c84d46018c023a72497c393072a0c6410583469227244c725492ba4720762354c6ab0d5124867769252923306646b849158c5618d425f49139d3a0f4474448ed9daa375c37a46a98ac60e3212bc6950d521a9c347411580d6019c08a420f84ae083a12ed13311da097437a41158a5a0452487ce9f1c6639441e88e8e88af0c1401084568347068c0cf8da88347386c0d18d908fab390c3ea8e38905720ac6b3490d8a7641ec014490b9c96065c6bd49098c061b4420c9058920f354c0c88e00920b3ac427e84ff1bd512062408eb892030f9c8d9450b8a16496a47ec6c711f31b244bb48f78dc61b5c35648af81f243f2260c6d109811236457848c91e308ac17448ef8c4e0ba2475c657254e15aa474c1971c85239e498897512be412c4e045f98c82195c2fc48e58c9a17e21b8cee30e2a0dc246ac36911a9238e138802891c31af483d48df841604c2191c6b122d907468e781d120d902ae6fa8ea10646399a02ec05d0efd01fe50880ab0e9601fc25f464f88ba193a46ec3a91f023de455f48db87522c4246bc39f25ad23561b3806c919b0d6c2d648cb9ff22d0a464cf8115811046772841085a30b4416d863a918f06ac6cc48c58dca1b32461c549249522ee45d8c9918be06b464648c1821a42f2283c6570a0d04962188124917f093c7b5412b828604aa372c6470dc9001606f800488e3190c23842c58b1a0b1245ec3ad1e8d093634e824c897b11a425e46898cb648c21dcc3b90d1101be06f806e824b038c09242938dfe0a4a45dc8bb0342069c63748bb9a12067c63d4881931e17dc5b1407d80fa220245bc10d005122ce3158635098522be12c81fa8c5318c431484be915b168425d48a39a5a06646c347d1832a1f42397c0e30e5d22064408f009117110c445857d0aee2e422ffc43f0bfd21fe0ca887e8fdb1fb473e8ea1079e3902386c8a30e1a26b42c989c69147273c4ec8587136d22867aa8f590479220e4518883114244b2455d237265a2842441c8830316065c6a648839c1606446ae430386060c0403640d781ba035c6c0485d910621746e048a99152382c0c78dcc9153062c0ca8db89147474464b48a19932062c63d489f831631aa43fc1971a79210643f88411a8e06646d648418322063c6994827904e21046e44827832a209a44dc6570e76225e89b867690eb063c43a4895891618e40fd853e859f0b3c2b885771461223e1ca839305420d1a445c4430fef2e4c2b88ba48fe71fdc3f98dce911315d459b467b8c82190c4d243df8c820f7c42440db81b619ea443cff5219d085e19c8216910b018c917488390ba063c70048818ca20a5431d4037806e401243fc1950316065c69840db81ca036a43ac1991a9521c632882ac90db131c4da48678aea290242bc86710ae3722435c2f7058d219e0ca818b1b6d217e302806c90bb06540c58db290b338b40cb8d6683f33bfc0fc83468feb1fd40cb81951a6921460c08160806f214401b81891a69120e310863109051f561e58e2c8eff14fc3bf87d490af063c703415b82b6440a42ac29f1e7d214601b8dae909b065c0c58d4a908306646ac482b87a235d2413c1971a7d1f363e68e468feb1fd46de48238142028c028481f80f6041c0c240a780a2029a40dc6252109204e30f92a2901320240ca81971a7120266a981991b811fe60ca818b1b75122632884888fef06540cb8d448feb06646a747f38332357a3f6c7ed07960f4472947ed9d220f3471a47e385a6282c1d18a148f6f195c5d542a385461eda3eac0290a760fba3e8c7d50fa100e66de80391c551ec63f180e50f611f8e3d880e901c2356228dc6950a351f7e31393188f9b1f3474d47dd85ee) (q (ReplayFast.packedGroup 6 0x1734207867109450dde57e82f713762cda19ec66b0bd900ee19e837708ce2bfc5e89113177a006c5f786590c82443441d88050fe200ec5628121077e10345f592f717c91036368866b21de1db201dc55b0d7a00ec2fa8be525ee2fac36886f506b210343ac446786ea40445f0910d15ed0dde5d38ae7172e1b1c35a8ba310220ea458d433d86ee0cf2193c327167110361d28b3886ef025c184837590663b3c7b08bcd22122c9a184c467221a15fc57142eba2262e520f9c6c71f8501f633582ea80a31ea43f489be8093198c0b6845f0b1a07ca00cc309009200640289199169215d45af4051861201245b68aa9009200641848b5700a2263c5b1803516d101465af858909d21994363859f0b8619a41d6874d108e21143c087d90aea2d2423184d50692471c7d080af081220fc2938a6b0a8a194424485b90382342403e8eac80930c2400c804900a109de13b88f084db3f3c7eb4049809210320f4c66d121208a42e7405d96322d049068a6480a3006418480510092328c02e8fc5204640947a9816d10862b0c96f8b3680bb3f146519023204a3d4c772837500b90146028804909aa15ea028c3550cd21b44024859f03d207ac13685cf0c0a48842f6825111da01421aac6690832180c2f6426d8b6a07a2028c57b08c6471c062805083d3167c2dc86690092167c2b083c31256031405f854f0c0a17b420e84b3224201442bd41698d8e2cb2025c6d10c0a089c910404982d216dc0b481e90092012c35e855b0192167c7c98629097618d4866918522621a7428c41698092156c35e804b02d246641aa84d708d218c431286bd0ab6466413691850d3a0dda26bc4690c6218d431286bd0cda44641f68521020e0dde8d9851882d3167c96d84d7219a0fac0b443558192167c31484bb06aa433434e8169a30a1462025c6bd009219b48cc85c312121b4402582290b9e0d540b483770ba505a62e180c90b3e4b6c0b487af116648f4089826c86ef1c4420e8fcf0ab646cc0b6851502523f541bb857516f90d5633680c90b3e3e4c3878635249209b2114c2290c0a4632136c6350cda46648c2912f226215249548061125e46dc0b0404b8da21af42ad91990b3e2fc45e78b3707462e145f686cf062a1014136865708e2186440a8a7f0f1a012c1aa8f9306b245d2025c6350b8644bc1d58549258e2bf2024c04b09aa167c2ad85b90b7a151c56b8acf15722b0c49080488b7b167c33481bb238d151e2de854717fa49845fc8bff0f3a1fc4227454784d6408c2a345bd97e22f8c5f6803517d1012e2eb826b073e012c30992610f3a190c2de8bdd0cae2f62309cbf1166e408c3d9404b8cd21b4402545bd8b7a151e81285468baf2b0c2ba8aac809709ac1cf85d724c21e743218bdd17b22df433286130095190e0b686bb0ba5175e5f88bed179e1b1c7aa826d05ee1a2442345d38aea2e322decbff17fa2e342de804b8c86012a208c26b073e21aa205d11316a50c262058411081600640cd830909cb46642bf84e48a57131498044e58aee2e1a184c309098315dc56243098aee23fc184446582a644c2205c01908161c4c23291990aee119e2bf8b8288cb130436384650d0643942bb8ac088cb4a3c2bb8b348817102c00c41c5875a0712206d1990af5102e2058467081a1b1c32b8f551ffe236a205c40b08ca20cc2028577164d11963208211229615dc2bf919916ed102e363840b0aee46641d188110d6215fc5c0440b8c8208448a588331d9e195c36383a31ea50dce064859f126a09bc26c87b50976086493643098aee2fbc1848be483e71c5c346837280bb420c551401980ba139402e801908162e6c5ec8bd71f6e2d5c7d28bcf08be05b442388430ffa3dc42b8856b1766138c34086bd0ab6144c1f881f317a9102e02e801908ce11942bb83a308162f22232c5771795017600c846500ba2ff45d88b6d17e2103c36584e90b0e25143f487d90a550176232801907aa104402e857717d615dc59c8be50d624bdc7d3880088cb11942e98bad0cc62da45f692a71289174e00c84650ba62d3c4c788810b99174e3db8fb70d8e1c0c4238843100a3dc49298be9174a4bdc5f14465803211944c787130cba286442388050ba615dc97b8b588ba715dc5a64465803211942bb8b3509d713345f044658d8e1edc320857708ca164c8b686810d623d8442287d90b261b1c5ef840f0a5511962bb8ba10746102c5cf401980321194272cbd10aee2f72232c465179e3edc5cd866316ae2cb41da86c90d361c2a260c5771799119623284678aee2d52232c577164e4a3c189c6b11791006600c831317622db45f889450fde3eb49314313862610462bb8b6086270c4c1eac57717dd0c4e2bb83130afa2ef2189c57706250cf62bf8b868627156c35e890311fe1b440cd8be50d623d2c5628b390c16138c28983f10f8e1b942fa905880bb15dc5d34019867a006402e823196a215c45af41698cd608ac2f9405d80321be47db83a30fee198c95088431ee225141188b3680331b4435e855b1f6e00645a78b6916be198c274845f1ffe211c421884b0aea1fc47b887191692253c5b190150c7e2aa47e78b1307aa0f5c4f8835905f21bd453585f50c0a0c4c96986350d4613142c080a3091100667db8019175a2fb438b894480333edc2ad86bd0da21b1c32b8703108e210c42587fd0eee) (ReplayFast.packedGroup 6 0xf542bb8afb17ce265c59a402b803202341df803b0cda3d3c37f805105da093c76b8fe500560e6442a82f109ca15dc39d86570c824664064859f061220ec40287f10cee1314213806906e62be44dd8b32811b014404683d50aee1cec10a84a325222ada10ac8450f1a2b0457d8be7042a2cd2046c051000200ec04685190e7611a454c8ad9075a1ad4408408d80a2000401d808d0d8e15dc23484d7075a2a6a26bc8110d6a2b6a234c469229620cc767910888d319042478f810776211c422884b0ea61fc43c687190d064b342bf82f72516463c1e983d7081f10fc1ae835f081b07948c5408d8aee2ce42348ac480a3103c01d80190b3e07a433485c3011a2f6c55b8af116560eec33286b50d924a340288f7514e9023633485c307aa15dc2518843011a1c547ba840d15f5128e36388c925222a82207c03b0b3e006425181e982420efc06482ed03d208ac20781d88947006401d84a30a32135c2bb8a7315da412c59344d78cd2170c7ba857709ad146657a8abb13562cba26bcbd1164e0ea43a98a8f011a3e02251c0190076135c1cc8577060e19a42cf87a10946005c8e38fa1018a10740149125039a460226bc57709ad143e367818289af19a42e18f750945132e8898ab2894702342518a9b22122b12251d305167211a64d58afe881f05ec45b841d0f5d0dde1d28661211d0dd65f8893717d904c641d80b2811b210c38a830880a315fc5bd403b803200ec18b808d02620dd45ee8bb109d2161c22f8051151a103c56b8121077e43d40b1817b0ad61fac3f88575171a328c35f8bff0ab619643228f69121a0ddc8ac440f9762117c37d8469081e1faa234c4e91762161c179845f0df6253c5a283a507ae1eac207d31117f101465d8845f0b0e13a4651906d03a20e3c8e781b7039a058c0bc817b168a15ac3f487d90d9e161c2748e4b1b46242c2ba8195171a37bc051812900a215142d88527092e3ad21bac3171f6e07541ba845f081e29dc2348ab9005643d40b184a3108e210c3f88f710ad6138c1f98bd50da22f648b28bd689473edc3ff8b2c88d3198c22f86fb075a1c24423931117a9103e22f831709d23d84421884b1ee21c642b5894f02c643d4207846715460ea481d83d688cf0eb47ce440f94b6405454443759f6e0c5c5cd8a7109d20dd487a81630fca1dcc3d28b1d07521ffc4218f710ad6186c5d682f924750dd627492b9155e3ffc1d6826305e6211c421884b0eee3dc438c83d7129e183c99841318aee023601d8019011a2fc418b8131174a2f3c53f8375005604841df90f502f63d8442387f10cc62fb432282f9047a17d45f1916517d219ac36885ed07e643bc1f5802886eb3d844258719108e29fc56183ad05e60f5c561877714fe2fb40cb8b66826341b40e8838f239e0efc0db817925722e945f185a5166e2b0c7c088470fe22f3c2878be9062e1bfc3688bed07e60bdc31f823d0cee17d426281e7026213dc20983eb0be1079e2ad85b8811b006401d81e706ea2a043269113177a2e9c18b86bf0ab62fbc32c80b310761fc404692ed158a2e1c09083bf21ea05ec5f2890d22ca2fac1bbc6d121dd02ce8088be4811b098c17c8ba70cb219343bb87f1242e2d9c33b8675170e023426285f5090a44543e380b317ca17b420a8bea86eb41b40e891cf077e06dc5628be50c8e404441d87f122262ef42ad8bef064f4a2c26285b884031b2459341e783ce006401d8201064e2f3459383a906261d4a193cf6110861c54808857d176e0c5c3638f6110861c542be90110ab60c9c366864d20be1a0487a86cd077e3d844258719108a1f6442387f10b261b1c331817b11ea23cc5f082f9166219dc1d4828d099613243a183d706b20d7439181db032e243c8c18d7c864f1b34999914a84032e8c58d83a9142a1d4a0f3c03b0032075683681c9239d014632886bf0b72243426e905b0f82419a01dc0190076075410081e717ba2c345d88a8d09d2161c5a286cf06b60c445ff845f0df60be402841e787323edc0f38a6115e62ba42748f61064e117c421884b07523dc438c894f07ae0be458441e79f6e0e640f3840f165a0c9e22f84e91ec2211c421884b0eee3dc438c856b02c649d45328aa3075a1e6c59d41e794e22c748258bac83ab0064100803b03aa2f745d884e9161a328c37d855b17fe2d143678311064e079c3f4432788be161c274856b0aea058c5c6832706ea2b5a193c31106b61b3c22f858709d21bec17b805180a2079e0f38bf883ab00ec7db832715e62ba42748f6108be210c42585751ee21c64572856b129e19440b18add07520f5c58490150e8a2a4458290f50cd60752193c03b1f6e0c9c1bb8b2d081f117c1ad83110ffe233442288430f0a3dc44a78681032a0ca21bbc45f09d23d842ba88430ae23dc44a7856b02c623345918b19168240542ad8aa306eb43d42a680c302650c9e01d8b9b0d8e13a437d8bad254a210c58e850d1751080600c8577007700ec1008afd17e229fc5f6904b166d08061ba8aff15023b8441c87850d6a2f94100832686eb0ddc331837514be2bb432686c70b26282c8b6437586ea103635a905f221a29f21bbcae714de2c6c8258ba2807700ec5f88ba51f6e0ddc1d48b3686ef198c5f6837715860efc5e78afd04e62cdc7b088450f1a211c3e586c70cc626ec7fb82f1043244a41728be9015e))) (q (q (ReplayFast.packedGroup 6 0xb2c270429786b20c2c07f852524be0a7c25291391de1072e01581350702137c26e85670ca2072c03f825b0611072e32881350da60dfc0bc835906160a5c3e08525112a44e437a8ed503950c2e69d83cb0fe900e62d2817b06fe0e0404c83ef0b6222bc8b4847f01f2178c185847708fa0a8401586d309ba1354236859d0a3e04d40e3835106ee1ca40959139039617a421283dd0072378c48787d107ee38f201cc90f0fa2119c1e5803888cf370c37086e909fe2baa1b5c13506d511864268906889f1f4420bce03031e370a1f7c02b07d316741eac5570b710d460ec813703f622dc2ac83ef0a820b940fd88b70abe15e41f485c6807336f471180391c6e0d447174145a1361f0c172412b82561d540a243c7887a1c8a0c2c07b030905160a28e3e86ef027c2964145828a05246e54299853222fc0fd430384e6028c0bd8179230241cc2d283d500521db4795926f083e105c1818376830b04dc0c24303877e04d40e38303078d0f5609a83d488570ea43648fd316b5109e301885e882b1bbc373809f0a5a46243a0440f881e37040a38e48881f052c0a18dec87ab40c42e2860c878f09e47f282e51dae0d2c44241c5874607121bbc5e10cdd0a4e2aa84ed0da6072c0bd829286eb154c7c843738fea34ec1e5807e869342043c191788613468c1b542cb80c6197a164c1512261093623c8514843b0bdc9034215875a119c768915e83d3356c0cc8dca83cf0bc433c41bf8df21994131880c80d306fc03441e389d223aa0eac3eb085507066f381991aed04c648c8dde811f023c2c685891731023e5d18593179902360468195031636c2046cdff031e36fa03fcd51032a065c69b4069837612fa02ec84106fa34ea028d113177900ee1d6915f1e7a3fb201bc019007600ac028859f03aa07a4183903b00d200dc000807f02620eb402e407f803200ec2cf802b00a207540f48069006e13ec39d80012076123c1cd805d15722a8c5618ad3113a2b3c52d85890c8a081c44d857500be103c450405d89f61cec03f805d08da02345a08bd915122fec2c48828811b123c7a9884710961ddc3c088050fe21c64938808d0c8a20b45b3822308ce19dc125808f03c62542046ca65011a2a1202ec05d16822a245fd898b1715017639d81c11ea6211c3bb8781242e01744038b8880ff2cdc5f48a7f11ba3cf41bb403783aa167c0f4903b060e19a4368803700fe04c655c8aa3158616241d48e9080ff0eb474881310b122cb45ec8a7700fe442201bc5c30da20fcc0ea859f03d240ec18386bf0dfe00dc2eb839b0cd2079c09840378da219a42e1859f006d079e0f385751715079e33281c12112211c7c08fff165907062ba8a6c826319945e78bed14fe1b1c7a9807fa112211a034c019007600ac02881d50b3e07a481d8307168a2ffc56b8a8d04c601a45fe841517f101a600c803b005601445ff8a8d0c8a098c32d83a51236245c00d86bf0b3e123c33483550da20fcc0988cd11d22333473f8bf100fe01a426a91c706923a340578a1111aa0b1c6b48e790efa023c1af835d0eea203c8c5821b0ad210f40fe8e111d1e09341e341318da219a45ff801b0b3e1bfc03f803789aa471c7d08a110382073420e81e7006e042427b407f97e240a45468b8d00fe02446098069812211742304051805604c400c803b0b3e01a402881e9877e03247a781e905d9014601d857700a2087455a914b1e9a085210ec0510cca0b2410e873b1ea64ccc4238a6314f61e0440287f10119087616486690da20872164cbcd14fa1b1c999421d80a2190410e8701202219f499986cc843b20ec41990891d9e4c1453942158d8e3d54251406980d21cec2bb906d077e01a427d839b1ea6211c4218781100a1fc438a901117c22af4598808d17bd01a683683bf0b8601a2098c02b0076167c00c8131077e03247a782ed20da07a6766824f25de24aa098c13109820f542bb8beb17ca40447ad844e8263006c00c8069026215dc93c413187aa19a42bb86d1158a2a04844813080d319a4368859f20da473c7ba817902f607340f485f320b601a20f4c38f04e60c5c2098f8b030e47dc02583690e221c3a046c2f7043a0b2416585df015e1844204852b0ced00ae015803b003207a410a8bd916122d041848f4f011a0bc44cb8bfa86132d0436386f915a63e044228bed17ea13a40c14215803200ec01581e90cae08545798b2d13760bc417b8f4f1571085600c803b005607a41b98215061246641ba4309960a2a4401a8b00842b006401d802b03d2195c10a8f4f23320bc44dd88891631085600c803b005607a41b980010d8e123c10a8aa3119e47ac59f83ad2522017c425871907a60d8459b86c72522210c7b888470fe2078c0f284e90b12253c2ba860f113625448c7421583d20c2436384e904290dce2e186690da202341b98add152244241d48847211229847ba837595ca15d457e4373811a1b4433485c30d8e0dcc95284e9108e15d410a8aa316320eb47ba908914c90dce0468b370613195c1ba8ac2842b1be410a8ac90ede442210ac657126d07a65a28bdd161a2ffc367902917e213a40f48bfd042a2b5c8cc85d2842b0d6c17b83a5043a0f4c3c48ff683d32d141ad808d15ae0bdc1d283d30f52060c5fc408d8b3e07a2034c41d005101461d683a9153500ae028803b003202347a782f10056) (ReplayFast.packedGroup 6 0xe742cf836d09aa1e7c90a84850e1e0fec06285610056006428283f48ac3455c4a98955252624fa1dcc4d508c6122452d439d873a2b5c561868713fd0e761ce83b90abb15dc4aa43b9873a15741d183b88abf154c942455d82da05c448e43b9873a1e642c890a313f50e7656289f9157a1ac43238ac10cae0ee44a541c5838a0e720d2c27511c506760ce81a50aba068427f8d9a8abb13fc6d541a589fe363a0cec55d033a069427f8e1e8abb396c0d584ff1c11100e2018dcd1b0e06ac6d64403880636240ce8db8880706940d08d84868320844ca834116c10d0e1a184028aa30d0c51a85970b1228fa1a1c5910b2e2f32192c11302fd0b161928343064a0b142c485911445153e2a4930b005113d627a822b11850e76552839d155515361d188da86a70d7411f83528a8f1b4c2ac83f286870b141a145359f120b8c16f452ba672274a293c9950c16260a290c0f31f450c260b3816d142d005600a8308859300541644465802a1192199c0150665146e00a88f68a33005446f4511802a45e2168c01505a113ee00a913085470054151413b802a04ea16fc01505bd13de00a874685230054148405b802a016a110c01504410af600a82bc872300541c8428f802a0a3a045c01501150fd600a83f489cb005497344e1802a3dd226ec0152255135e00a851087e700541f944a7802a129a260c015244d044e00a8112897f005491544b7802a12da252c0152311128e00a90aa891700548964487802a448a241c0152131021600a808482130054084447f802a20c223cc0151e3911de00a853488d3005431d4467802a1ab2228c3bf05da3d3c83691a8889f190496943d986b20f62224d09523322a7a130c6bf062e0982223c0150dfe41b489583c888730eb48a644258752260220aca0d0b12283a1b9c59d006d08be117837288072fbc2c58bda87ef0ef477b43ef82ce488c5af437397ba162c5f84351946e16245204343972e165c512434182ce1cf213bc0150dfe0fcc79c425792f216244bb422f8b224b22114c3a312dd06a67aa932711f1068e11481a3035a069c0d78d8a834708a40d18e0b03523672114c229045e231c701422f834206946c642298346394a0f7c6b31021078e7a98f790d9225f20dad1131389061626a8184822b16240f1403b8cca00ea081c25f022903b61d2908e816f42ec22440a789de238200dc65b00350276335827680ab19ac114404d8d7a1572019c64d0ed1006e1cf8f40802b040c00a85b703690056081809d002a1a9c2d5804d07e23fa400d86210b860d0c0f78f9b06820154445870d201203b200ac033016e465c05380150d420dca053c3ef013b1a841fb4075855e4612019c04d07e218c43508621080600548ec815900ea01341f886330d42188412b8483014e00cc04e91f6802b08bc00a43438d4e01341f88350802b01d41a1801b009a33f467c8c19002a3132117c22f07df01d40268c8719fa31348e98c6880eb01341f886310c4201d4243841480eb01d41f780b7232e4d3c053c04d07e218c43508257249e029a1f7c6a104ae46c21a1c04d086e10e468f424184b20d0a00dc3ef0b6a10941f7855b02b6006c12043ef888e16dc3508257084a006c1f74447803601341f886310d421884201c4870805109600d804d07e218c4310848b0d4e0d467f4857a8037006c081c55b009a0fc42d88102803708bc02683f10d42006c2db835080371a8400d83f784ae479200dc01b0d4e0fdc02683f10c423fa445485b90af63e6c1a0888b006e0b121f7c24123ae0fbc88141b5809a0fc40da44158d42100e12b857a87ef01341f886a10b4e16ac1a8c257020509061a8824087df465c05b43dd913e32221bfc82b1aa50dde4748d7886e7095c88143518316065c6034349a30a0d1a185c7dd13e90c26288922a860714ec28b42a584260a9a150c2bf00ff01fc451429f90ea34e40c88db2852f21fc6e381991aad0a4e78f8424849b146c12642618aa20e320bcc17905264802127d13300d6497a104cde9031e385a0e5c27320d1033e8c980ce813f063c6c5407f832e0654695403987a239fa015d191007201fc01583e30af616dc2ce809f030a06ec5019300830b12148ca88ab238d027e01583e30af616d42db859d11160614015859d0b6a1b4c501854309e6114489c809f080506161f187df120a06cc0dd81bd07122c3c7548da109323ab203fc03907320e4c139802b07c601fc2da85b70b3a04dc0de827d071a3cac501857b028b121429f8822819f09bc0a282aa80ff06cc01cc03900fe02668c8885c80ff464404c803910820fbc2d8802b0b3a0e4c1cc829d07c615ec02584d508ee02841a08f1d0ca601fc0678d9f21ea0c3c0c283590856328c2bb8050830b355404683cb089d01fe14e82a1054a09cc2d8859d03b20de41df813500fe1b4c07c8341030a1bd404f84150baa02841a4418581f2115421385d50cde442a03fc6d301f216c434a86970dc61b9c2a18447094a01b426a8477221609842f4866e8097012c58f85771645012e2be8571166d00e68c88039005620240c281c907de00e44049169115e13542d8802b0b3a0c0a01cd19112220e4c04c83ef0b6200ac01c839900fe0dfc2d886d302f6157c26c85a5070204d438889350412012c0fd8349049e0dca03fc02b0b3a16941c08099026a072c14b807f013e)) (q (ReplayFast.packedGroup 6 0x2c2076c0790bba17d437f89732096257418b83f5135226b42b780b080df01e42ee85f50c8a0be4140865703360484423884310961ddc3c087f11dc61c642cc80ed05764294430806f130e107c1ce8263059a26b42bc80b0857718cc076c59d0242212c38c88470fe2210c7718777100a4bd403785dd0bee195c7a884c50f0201e415d904b01da0e74321898712ba1bfc18b83f50885190e06484bb0812332410c82ed13190aee090884b0e32211c3f888431dc61ddc40292f500de1c5415d45998242210c38a83a907460aee329896e824301e42ee910902420e744b982e712fa17dc4bd41218cae17742fa8079075a44240f190a512e502c64da90a513c901e603c839d016205541d68281060e195c37c859d024220ec42391090c864a42090c2630c8a0be43c087f1059a3d44249849919b63c22058d0631e7a02c203cc12102aa418c42387770fe2210c771884b0e3201e432287150b3217742fa86570ca61b2482582bb0b7a1abc35f916d12d5194e37f89811dc2434c4ab89750c270c5c1fa407980f205e642d806f12dd0486322812100f225bc133915508be25e203cc6d30bba17d432b8b5b10863b8c7fc80790aae0aec37a4121877e0a042ee85f50ca60e647f281210aae49ba090c3bf0ca60a041cc827924fa04841ac8fe7051a05e44bc89810ade184a329c6ff0bba17d435f831707ea16f41ac828d12f225d42b789808c6717742fa897d2096259c35f82bb0b79107e1df812104f21b5482c92bb083e08ac014817b0186098487a807d0d323b3481885bc8bbb191417c823d102e205438a8ecf221217744bc864323691776319864505f208f440a8ecf2212206440185930cae194c1d781550bba19764bb92a512f117764b982e712de25f417686c50bb9194e32282f9047a20547679109102e1c5445086438cfa417c4c046338c8a0be411e863b102a3b3c1ce83ad252220dc10c877b0cae098c16693090df21a1438d849b221218cc0f1463b902a3b3c1ce92910d8e189a319cf7712e518c6073927a8c53273c4e6898912ee13344e44627a21225da16ac2d5231906162cf81848c4b13b48c884588c433e64109461d8b36155c4a3461989e20c7c233453f8da20fca234c27902420efc33590ef0a7e11a2309d0ed11cd184601589d48c1f2aa45558aa70cae0e748a588331d9e2d6c54a460d80ba01fc0d7901e8acb02842b24609910622a408b8402882f36d420b427184e247f2302c59b0a85180e5ba85e90aee26622c9c6570b2517a62f48bbc8be30d641cf45e9963e2ee488488430e2a2edc2168bba80af1e8c02b40858c5e189c079808482ab249449385e910663b3c2f889288277155c0aa813a8be3442448f45e9a022248a2f1c53f0905022e0458f248bc3195c44b45d59ee245ca2c9c705102a088a231c66311c9116688b85150246150a1cfc5f50b7909ae17b826a858f118c2ea426b8c821bf432d826b073e0b1c380867f0d06164c46b80af0f3a1fc430e928b08b23d7a163c26b0cb61bf441d88330f021fc477782c725161a2c05784c52435177e8008fef0439175e35f850508cd089e8278f7706aa089c09a806c8bab194423445d3a20e146a2e6c0dd01c6362c8758d468b930ebc58a44039e66100a037c657074601bc7b445c788ba04522e1c33108cd162e015839c8a47052c3f341b3865e0fd20ccc10d036641da08fc4750332133c944811e84bf097c29143f787ee162c51045bd8aae4bc215ac2b5230e1bd22d2c66d0cd61ef22c9c39f110e235a2bcc2f30ae649722b5c6d307e501be238806e8ad33bbc767858d21b115862fa8942885b1ac442442438c7e1b142fb88a1226a174206cc0d901ce128210fc5c9104901be32b864504ce087c17c880b085a0f4c33b83d7048610fc0a4806e8abb102419e43f796fe0fdc5bd442b8d6a0c441ad855d0e021824215455d877a1b2441c878d075515461ad86b513760f4c304916b0f4d0fde2a88a1b162e0fdc421871520222de22a8c037133512d60db91ce815b3b8c38a80ad11ad122636986bd09da119a1dcc20b0a8d0e764aa894112a6455c947893e838b224c0e243438d6a42dc77041ff8aa20d0c52741f38d8e3ffc2c484e91e4501a64ea89eb124a1a1c4c8405f83fe13540f9909509da154c94281db073a0ee44a0806901ea28449aa9301005615041f98aa71556263c0e282f900bd01a60f9859b0aa64a140a884d508c6485488a870f01de01a40f643b9873a29540ff8941091215dc1dc4489873a1b340f98a59212a295c2fb8553250a135407a8a1126aa2974980840914a60ea4868439d83e613542a99285096a07fc2318489014602844a09355005614141fa862b00d107ce0f981ff0aba2b0c5698ab915ae27fc32b894103ba0e720f9c1ff0aba25048a286470aee07ca2aec1ff006e25020f9cabd15822b1455a89f90d62195c1d781f28893417c17c8f8c87f71a4c3518516873b2a8c0b382b085871b1c2c4916c83ff07fc1ce836d0586294c5518aa1153a4cb449f83f100321b942fb844885870fec2ae8ad315ae3f144a9816d058515761fd855d15962b1c94786c9076a28048ab455d8d624a3c2ae43fb95862af43588a9b251e2b120ffc1ff15862af43588ac525262a6a0ffc39d06da07fc00c856083ff0fec140836d0aa64a140f883c3038a0e540ff856087f7) (ReplayFast.packedGroup 6 0x15bc4af855b0d7a0ef434f86ab1f221d5c4ab827702b20fc4364926f12ca46d42fa86b120310ef64b1896912da15bc4af86ff0912258495288430e2a0ef21f7c969077b10b44b242c392d625a44b6865712c619041f783bd058625821dec9630ade257c1de812112b10fbe3588964877b0ef44ad896912c625b402788431dc61c544b58641042242b41ce83dba33205521dec96b0ae6258a1dac9a500de27a2150c5f3089617ba02ec05d05421fd21d9c6c925310d4e1d4835280bb0174404426d86da09b215dc69705750d961d485508207018c08140858c6e021218ec6ff0c3105f60e3817c861b42947bb82530842155c33484c305c208b436a8f4500c24812126c3fb04990a6607b829885db1bfc27242df85be0ef41d98ae085bf28141da8a08859f3f3c65142cd8a0a175c25185190ab10abe1f782ae85970b5c78842c189620b7c04284a683cf47940f3918482cb1bb40b6816513e50aee34e84ed097d0abe1848a40850f16bc420426981de06ec9aa4255859607b2122c2cf02a908ee2ab878684530ce482642278e5e44020f7c02b10a1079e29984a283c70964217921883c313b422c41df8b8216fc7da41b9833e05520d4c255061905e69818ea482431b4c27683e307e64642085c5f524cd03b632b8659176101be037846d0af501be03789ed0ae62762058c3f3078901be03783e3055e01bc17a846d0ab61af4057c12320a101be160806f0e1a02c44e68f612672211c4f287f10da208ec33580ae81630b042b9806f01621b4429589c6816315cc4e385731ec24ce442389d30fe2113c2fa865908b61f2c24f840920b202be7cb839c815b2714001893081272054767804e80f3006c886406f898e06e4436401b90661c54767801a809f006c884806f12de013c1ce80ad1301013e32b910900de25bc1d18f5311fa078c027897305ce01e2027d10900de25bc1d1804e80df000c884892d00361c54037839d012625cc8318155077e41b44ab910d1301024e8848003125a006c38a86570126078c1cd906d12ae4434212409380de0e74884865d0cae0b9c058406fa2121974001892d0cae0eb417b930903c6161403789730cd2429421084e112f617d417a8971228225d2037d309221216344bc401ba212205c037801b073a4a2c32089808037442400d865d000624b4139806f102e1f2432b80930d8a25f405780b182aa43cc4bc40af8cae0efc173897912e6117c2c6849f09421024057915b00fa17d40f340938dfe195c7a98703261e25e42c6897309ba3d3c178867b0ced006e00d80b0809f3e3c4bc401b81261df488486570452013c879815501da25bc7bb82e70432006c1ce406f8cae01bc08586290d8e4a943798f52821713148848657016208a438480ed0b0a41942ab842108d6251c25d8559224e0f52076c65703c502c6884804f016244242c68972816308a497e406f80de195c03cc15521e6013a037d1090cae013c7ff8977098a44240278817100201bc94891b5073a25cc17380c905da25f497988ac80df000c884892d098a013c37f86570d861b144be806f12e63e3c26383ad12e20e7432889810c8211a2037c5a108420b9c8738226809f44244bc40038006210c07640038bba01e400180b10d8e0484037865d00061c5482f86810eea00c4808910d0bba01e405886c70242191417c8657108e211442587f10fb21c647a8885b009e042c1ed8fb30b1225e2085c2f90c8a177403c800301621b1c09087750e2a4434808803110961c6432b88470fe23d4442d804f098a21143ec905f0d02434c0ed814b0a5216142c485b90ab617a2027c179009e09141258287050a0f6c1348475012a042c4274179887e18c41ed83650f221e4c3ca875f1e6a0c74989828504ca0812090c2f90cae0ea45ad8753051a048442388450d06092c1af83d70eee1fc43c692cd006218c47a840b1800601e403785dd05f2195c432886301623d444bb83a9051a0484125835f0c620f5a058c06f102a3b3c313400380de2734058807900de177432b8179073a18ec7a889d70cae0eb43639291108e1e0441f80dd0eee000c21f803b047e00fc27485890d8e4a4442287d9075a40543a1845282f31b1c32282f913ae05e42c485e082f305e413c807902aa0efc14089d724fa058c08a846f08be26948cc89b482f302c4076884710861ddc3f88ee302f23fe44c940ed80de024a058c06f0f4a3b3c049d1090cb901e60378657075e01e43d28ecf035101e61d7806f00f2273447e88110d62272203cc3af0d8e024c82580b103de01e2058c093209625ac35f83af0cae4c9c4218ee31ff2264c2ee85f505f20f4c1ac89df0bee279436886f507e615142718500812717744c083af0cae4c9c4218715108e20143bb864505f21b1c2cb85e1087e443480883d707a600c40ef81e104960d943c987d301263cd203cc3af0cae4c9c42387770bba191417c86c70b2e178421f881107ae0f4c01886810d06077c0f0824b00f2216c79b4079a64e21143c686c70a024b34391406f8bba01e42fb89df00de05541d780791ef2212c38c85dd0bea191417c900f07a61abc1ac85bc80f301bc0aa83af00f217742fa82f90cae03b4058859b02420f5c1e981db06b20f542de84c50d5e0f82090c6570f4e1e9438a8ecf2652417a076c12100f203b44c341218bba17d403c865711ca)))) (q (q (q (ReplayFast.packedGroup 6 0x62e0c58196839f16740e78f330b360f8c44541cf8b3a16bc2d5853d118204347998297104e073c24b8256832f065c60441fba1d63ccc0fd42579e66095a04fc34d032a027a1a6cd870316361212bc8c100fd07a60f48195032e35020ffc2c104ae0b040ff82c1024215dc59a85f91621095e001897e83ff0d340ff803704ad07fe0ff8414869b0d344bb8037141a2cac1d785070cfa451a1a6c34d0cae41221a6c6c7034a04b2160ca650582298a169c61d1eee10842cd84f4858315dc496428582a203f213ace631cfe0a0c6bc418d9c3e37e40c68d8284cb054c27242558fe2250c92c421f8f5a1c1a10dce87079e3922102c2c10a6905fe15e817e82e7443c39b40398faa05cc1e6803883cb0f1420b4169a39e05ec2a34027804e007c166413185a61f8c1d085c88217406c0988da7093a3aea03bc27d04aa0e3201dc54d0f1d00d63628274806300c40f28035075a0be4322865700762cfc88486c9108e22843f880031ea2451c03b403b83ca0eb432b86d1021600ec3349089108e2d6c0b48f54807707941d685bb05f2191432b86f9163a412c88486c9255a0a345748847108a228401d8b4f069a0fcc3bb84e3043e086a085c3ad05f219140858b1d20961b241468ae911420d6435f839e82173ddc08590a4816b098c3bb85b316cd01de13186570df21e0494f92f901ba01dc05a873f0f8a11bc93b41e584c60eb42dd86450cae1be40f2928b102e20544078ecf0ef64bf424d92f883cb098c1d685bb0c8a195c37c81e5108e4bf42488499101e1df441f41e584c61e04988849325f100c632b8003070a0e941118f51025a10fc17c8645209644241d4828d108e212c1af835d0eee201438c803105160a141eb826503ca08143b3875f0fae0d3c38e85ff008233221d2c65707790e1617c83cb070a195c1eb83a50f490f2e0cb8002877b20541d2cecf16b604b21c2c3a902590d5e343815486a316342f0431385f2195c423884b0fe21c647a8822307ae0f4c21f80e7049649ca0ffc19b0b2e16440ff405fa332017a152c2a51cae13fc6e242eb8b1e164417542e9897a00a2162c47d08990a9627e85031b950a1e1438ec50a0637ea143c4ff09fa37da0fdc2870e6107862bb85e883bf191c4ee4175866a42040fd41738faa3a641e78e7682e315ec0f081710aa61af4057c0af05e905c615289ed13ae18a44f492a5108a1e344238993134a117408a817502e60ed424786570cf61b1c2c48171033621bc43983a3000624ec0ef839d019209bc3368981062a0b0c17882e9057308641ab41df8fe21e04208928b25a203740ef41e182e20a942cf83b482e30a944f689d7134a11744c9857b02aa16440b8909f22e627342a981e10b360ed20f0cf3303c10a961528573134e268c02788430e2a40444cf42a593b227540278843053f1c5480889d085131afc2e1427f8d7e0cac233408b8db21bc404542418c564ada096c97b167615dc598406d8b3610842ab904f0976449c2dc406b80d6018c2f2806d025a090212ac27f0051080612d828882b7154c0ad41f78e22159c4f5806f134d07b61ce8439074a260a0e0cf3307c505de2bb815482bb05740fb4131893212546d240fda32200ac6fe86eb16e603f40cc829e81fb00ac6fe86eb16e607dc8a780fd0b5e1cc409881c112220f2c0bb40fd8b6a00ac0f680fd01de37f43758b730402161436983e31e8a280c11442018b0a0b14117870f242615fc1004229890a15ea109c61f11dd07de0158254836f4604152415f813a06f40fb409d84e602741c5869f004a03d40f6815f0dd61bfc34c91cf08fe44947c8821320ae19442bd409d83ee009407a81b704e648bc15c875d095602720fbc199218907364e58bcd0aee2f62012c02504e621c42ad857a804b073413982a703ee0e14012838b036e21c43fd8dfd1eda0d42012c0250b7107360128229039a16e2114c2a7230241b41149072839b0c4c0db81cc86270a9c1399125239e0e2c114c2a504b249ba0e6c1cd239e0fe425541cd854e02763758620804b16dc012827310e21bfc04e926f039a0896244857a839b0094153809d227208a44098025231a0c4c139809d24de0e2c26c8225103644e44388385039a3db40bf810706a341fc2bd41cd839a130c091857b0d7a144a189c273004a027493783850716204c1538313006e1c344894313a27214841e492bd04530d2c29f8efe813b0a9c139887103ee1bfc288800b045215ec28a84ef23650096153827304b2115430386d106261aac1c2838b03921bfc153825908aa09cc30386d1103621c42db86e306261aac1c58113070a1bbc04e84ab0d560d4418692d900490d4685981290e220b14489409d854e096422a82730c0e1b4443883130d560e14409834b054a1234080809d07910c4e12c86ff07e6174a100c20107ee2e1a117c22f06a22942100c0fb0b2e162450e41ff979e2f441008bd103fe28cc18983af10210d4e19784d6864724f449d86cd0d6224e402788430e2a212213ac5f711410836244833107c50696325832281431afc4d086510d7e419c0508275034a049c18140a18ca2419c15482ad041a0284051853b0b010b0e3648f53108a1e34966884b0e32211c3f8823d0cee0f5c1038353029218c213bc27712b20b0c4ae896312da25ac2b4883307dd09de4b5896d12c60b0c4ae89690c82) (ReplayFast.packedGroup 6 0x1594014405782e201a44f689e9009e210c18189df00ae270c35b85bb1302275c18a86c909cd015e03489ed13d2013c42387f1000624ec18183a300ae26d44eb806f05ee017c1ab406fa65a0ff432892150146156c05386bd0c7e08f401a85f513ca1b4433490950bda17bc37a852d020605640c9824c80af01a44f4863f0b7627b4001893b0ca2013c425871910863b8c42387f10f961ff432b8303074621cc437816b073a01bc02b82770d223f1c30d89d7244616340938207047a0f5c1b0836301b1049e137863f00d20bc40a2812680af0c0c03489ed13d20e8c001893b0ab6013c423863f0b7605ac1ce806f10961c643f887cb0cae21cc43789810d821ecc30d89d72446163409682f105f60bf405081450ce613142648056828b17dc33889e50aba127a096c63f0cae081c11e83d706be0d7406cc5fb01b2114a037c06913da27a4001893b009e211c181863f0b7605ac1ce826f0ca21fc43fe85f524ca0bc4037812784ee0e4c35c90a7055101be03489e913da013c42387f10c7e195c2fa86730992131493282fd05f60bc4001893b0ab602844c0805789f211b403489ed13d2013c4258719108a1f6418183a310e621bc36486c113ae488c2c6815500ae18a42ce820d06020f5202bc4e90b061d0c02b406980d201dc0a289e080d30c0c034827700f21b744bf4069860601a44ee84cd12fd01a602788430e2a404411b89bd009e210c38a901103ee123c037899f0ab60c0c02788430e2a212433e81f70cc60e8c32087971dc620bc1b79011108a1e34108839d0d7e123c03480a7053e21a4343858d02aa04b416182f10142082c369820d20fa16743158337024e0bd4684804d03a6179c95e420b8c820c0c108839d0cc61e5c096861b091e18a43a289db0da219ac15c82a083bf19040ef41f783ee082c4bf804f10861c54808812c84170c0c0fb820b062a1b2426690e5073a0c0c4e8868707b61daa105c973099a26ba0fbc069136e02742b989a704164cb440e89e080d31dc4181832306e2210c03481f7063627aa0fbc0031ef2278a034c32300d20c0c0b8826b03ee26cc23189ea83ef17e40fb426b8606167c3349199073a09ac14c406986060554034893d0d0e24ca034c30300d217e418dc1f702e10c0e4c98991132a263497f804e860306f468442d380f209da14cc9e913d61d8c4c8427186360c6428283e50efd070e0e18ab084b327544f48573134506de82092e5207d002e00581b684431b9c1104255877e40fc37f839083ef0be44f681f710761fc44f086b10416095430b8f68841717d403b41f793da40444f041878dfe0e3c013414593d60224094c2d3053502260da89ed0bea1bbc14d84e30d5613b4278843b139e27642848129030e24f40448144830f27b432386b105f2417c4a686e51076185c3bb87f104aa0a2c89d8678828b27b43588526811327b40c38259041607dc0a2830080ef0a6c16981b513b213b44e784f109de1a7435584e30ab61af44f589ed22721ee44c1835906d207dc4f086b10c1626542b1807722a224f41c791cf20da15cc4d3865101420224486829904e101de4f686b113060e6c1d381ed20da01dc7978155127a05ec19a833720be0c0c28a883b244a0fc43bc42d3836a27ac1698276860315cc4d342d393da443441c84ed139e138c37b89e10a1e260a14dc9ed13d606d42ad925b022e0b4c13b86b5221a20e43c2829b13050b4e0da86bd0ab6144c1f882d306ce0c041a686f485a706d42ad86bd0a260fc44f682d3036a156c92d812903ee1af428989eb13da0d341f986f50ee20d641a9933b1a0a33ec3388ffb13c10d360da855b0d7a144c1f889ed13d61b444f389b113c10c064f682d38bea1b944f0406d85a601b2176c985169215dc5a342d194d215bc533429b8622424204ec9d900a30274059802b05360b441b980510b721afc83e812920a21b4c17a8fb105da1ee42b391b285db0fc45f885f50dca2f92168c03701650a6e05981978aae00da059ca4301660b440288be517de065c35e905305350b465f8857d0bd202cc5f786bd14862f940cb829b07e2435428a429b97e2404441e87190dca17d437a83590a962ce2059c55b00a102765f780b3006e290c0ed8bf116720e9c04e8a8108921ac45f2409d97e2290c59c931f15fe0e9c0ed8be5202220cc41e8eef0e324a041eb8b610b5e0bc41c7809c832f1af45f8869d0da22fac4dc851281670a1435f805109da1b4c1f98b610166290c0c08341074205440cb8c6f09c902ce02884ed050a1b4c1f98b61012e09a45f782f50d7e154c0ed80b303d606f45408b390bbe02bc2898ac50b020c042d2909a84db12d483640b393b200ac01b80b310663bbc0288b391ff22d8412bc6ff0c2502ce0598bf084a73f3c1368b6c82bb0cdc0ae40af8ab61af42ce80ae810709e4041424583a604e20fdc0031275073e0708fda8387120427e84ff1be1069e14d82d0834305840aa419f833e06840d381ad1c01068672181a11c2d067e7568e19033e392a0cbc151037a0bb41e241918aae3ddc85281350b72094c38840978b3a3ccc2ce809707c609120c5c18b18be064460640978b3a166c04b81cf0b0a07ea04bc1cf0b5616bc2d3859b0b3a077429e851f032e362c7028e071c12173424b8097111611b427c81c3028e3ccc6d64197831e3ccc80e81c11115)) (q (ReplayFast.packedGroup 6 0xd1484081530d7e0cac2f58039894a13ea00ac007002a00e40dd90be8073005401f8e290072074c73983cd079e39b4735815304b605ca01cc03f1c52001c00a8f1101a639ac00e803f207e036200ac03f002a074c73981bb1c5200e41e683cf1cda47d47354039807e00540e98e73037638a401c83cd0db639b201cc039007e00540e98e73037638a405e80411cea32fc00383cd079e39b47388e6b02a6097c13f82dd0bde075201cc03f002a074c73981bb1c52010473a8cbf0a8214e41e683cf1cda39c4735825b04fe0daa00ac007001200e401f8e29002a39cc00390eb1ac605f47068189037100e601f8e2904f200fc00a8e73079a06dc7364015807e0b6473580151c5201c41e24015800e002604a929c800f00fc01c8015000e383400480c9008e0f147394047808e234c43b81670605011e1d0821110f1002601f8007001239cc00a80168013074c00a83c0800f001c1708072800f001c06484130012005400380c9017e011c06281bb0082005c75e80591dfa1fb202cc41d084214141a44047808209448408059002e106475e4009800e02fc064800904a242041aa805880134644003802b0192005401c80170012386c7508e671bea02ac05d88b1114e22d43b1888c800f0054020800702623af2003c007129243040a0802300871e2c3f64007896612b4799801520ca14c477f80670046043c3c59187068e1fb400380c11d59001e7998015091e001c0218045008e04c40518ebf1bea03ac08f8d7e81833ccc30082df1149019e25984ad20ca41dc81f813900ce08cc16b87ec802b00e400a80c9018e09e406082e104fa0e3418f90bb0052106c23940c1802a09e433680c7019200e401f80411cea12b4060827d071a0c7c2a790ba8183005401f80c105b239ac8e68e29007e01c612a80d8802b01c4039801501de4732039c1d300e6032c00f801d08d608d4186814080e7018c030822d0046091200ac07103a601cc1bd86ff007e010473a8e29096e005403180f11cd6016c01f80d987a239b200ac03f1c52074c065801d207e39b4908801480e301cc37f803f008201c406c8e731cea38a41e783cd1cd639b4078829123fd036601c827d266e1cac3f6407181de06ec0384095803a41da039c04100e612b47594073807201cc04a906f20ed025601c803f012a37cc1708e70812b00e403991ed1e6606841e4819e80e7449437f81d3019203143168387218a0e2434c869f0c5e153c23280d880e341dc00e80ca8073071c10540179122005c45c83b711a1005e44883bb0762236200ac3d11cd5004e06382e8801f2ffc1d68ad2801b1ec439280da801705944fb4005807200140078e2d002a354c6448153001a1b6c37786f10722393410d82490882005c0388d97038e38040398013054e3894141809500163f9a04ac02d081e214c0e7401382a6004c19685c480e30924070802d007a01c415f84af05020a0c39c8e250e42085c2074017801e00e400a800d02a90056644815303361b9c272400f801e00141e78d6701be00b400b803902a60d143778e691d1600fc11f813d0de2147c10d814b250d004e1c38056801f001401c86bf079e1b6c665800d08ca134c02b400d800a00341e78858801b00e4644800d0db6003c0ac84c0801f00ac644816103de0af487c81b6801b00e440481590db61bbc005ce4d0d7e38b46a98c8906720cbc1538e25002a0a0c2e58e44800b0ddc002803900160034002803900ae4604107827502d624ca006c0050072003449d805704ea4604107400d800a00e41408176800b39fc7218d7919e6039435f8039012a003413a811d000a37a4082832f00263aac0a5800f00823a9c25292a880270cbc0f3400581ca0c840a18005001d003601c8e43012a1afc1968013023a0ce46f481431af203940068281001d02561248094823b1bbc3788eaf08823aaa04ac6ef1d5d003619c8de9028635e4072800f05e60032009ccf3008200fc7538e6f094a07d48c385eb08c900360728321067237a40a18d79005a1efc2d485d90e4213e439387490e5a04740068013012a11b43788eab02f2078c9228eaf1d4e39743dd8e6e801f00b419081cf0e3e1d3c00787651bd2080c19c8e6282ef24ec005c00b00ad04560bb8115143e219c0aa4115830605dc528902d146e08345228f6110863dc442388050ab6055435f863f25ee292436881150bea1bd45208a1306b213a422f894f0b5904567b088470fe2055432c8f69047a27dc17880a114820e3c22f83090229060e0bb8a51146e08345038f61108a1b1c37c8a45148213a40c18a1282ef05dc106823710663b3c7b08206846f40440aa8577147505de0bb8a42842305b40aa420d82aa28a42bb8a24841702047c34207a21228320fbc2612505064e2bb857d0bd1061e14782a3004901462bb805082d300dc1914165864605a42be85770bd202cc0b28a731d82210c38a90110d9905960c384ed02d20b041d386d307e605c41e280690302059470b4187830e1b4c35e831d0aa641441f183f11fce16f42fa88c4830f0e5c0b4806903ba06040b282851c0105c61ca83f3073105ae2bb832282d305542bb89f2828b00ac02b406b80d61ee2096c08b0b71049e0b486d3030d040e1d48aa281b30b2409e9203007102d666282ee814f196c05a40a382de223a037c6410c7e277a02fc65120ce) (ReplayFast.packedGroup 6 0x55400e80b30016283c98687530d6228ea00ec1550aee002e0038a45142629441d486c90df23d54421800b140e143435c84e3003a28c435e8a51140e1b241d48f55108a0d6c18887850652045c15b401d9426294436483a91eaa002c503835b062221143c2811b02a9002e5288a130d920ea47aa88470fe2291400e86ff0d7e0c5c01882790046122451b81150cda00a43688a4922ca002c8e782c702c6287c2e38a408053122408a848f146e05545288f5510961c6442287d9108e1fc432b887d10f6119c2718a41045e15d450f84dd13ee0be41118f510e86087c2fe85fb0819008e5288a130d920ea47aa88470fe21ff4522863f003a28c40118039149200a42fa8223006900e631f91650bee00d600585d10c9207f47828a1e8053008c018801d062e1afc5288a130dfe1b443358029231a473c4fb87bb051a0d641a386f5021214ba018c01d14a20f244ff906d006227da014c6ff0da21afc089831708ce19ac19e918d07d608ac01483ed010e42cc83a84770952061c2004023803a0c5c5288a130d920ea4522863f05e200544508a490bea008c83689f7060e3b3413c8055071a4bbc9718003220634ea011c3c905b60b5200ec0071426285c52886c1055e015a00bc007002e00e4183803500462b5c0818a5b20762a8c561859d0c8a1b248258e910da647144508a910b1a134c0bd83810bea0c5c5578547214a007201cd06d0b1500d601b839c802f005c011c39d006e04840c940178b16005c020839c802f008c1cd800715463bdc44c889d0b16005c18b86ff14b640ec42387f10cae3d44262884b0e32066c18983d706e6076c0964023873a132c0908036802f0c5c37f839d002e132c2448036802f0e741c786bf0736001c00b8aa314b640ec3648645051a22842f88036802f001c1cd839d062e1bfc8a588331d9e3bdc7aa8f790d8e2a7c54c9163002e2a5a00ec6bf02ea16f200bc56f1535005631f8034801f1a8c15d40098336100a003c009002e001c2bb89ea8013002400b8591000e412401189dd03be1ac48154009802a00240078b21000e00fc00e897f007207fa020c127006d00fe5a18009800e00242bb8016801327ac00489b3002a00fc8cc8258807f001c364839d2522210c38a901113b9008e00b8577000d002600e8009002a008c54589eb007300dc093802a8047001c00b858d0cc615dc0ef89dd0d6245b4364897e803b005c003857700d100260048a4f004620cc777801d11962daa00ec0430dfe003c5e280070da613b424483e307e62d0c1878117003a2c2a011c00720222fda004c0170b1a198c00480070aee001c0e686c7034a2772004c009002a00fc00b858d091e008c2ce84ed0aae1b4c28f8281001e05c46808eb700a61f6c39a8039037a06640dd85b721863ab470c8da301ae029201cc4ed0da60a040b8855707aa093c3a583e30c4a0ccc8bd40238b3a04d417a86bd0aae0a04247801720a20ff43de802300aa159c2e783d4801300e41318667002e117c003800909a22f4a004c0390082010c24780170012199c003845f0d8e19341d6928d0cfe06fa021c03713d501061598281060e00e4003801708be123c51a830b0b0e293c32686c70b46336c0df4039801e00e40e08a2e807300e401fc007002e003c2bb89c0807316741598281002e008e18384ed0da604840b881c507863ab473f858d1cf500761ad8342802f005c51f801d006e275200bcbef003a2f3400380171d81007659a800f000e17a4276801d004628fc36983f315f610ac04e402397de2cd4011803915823e0400bc8430e2a005a01cc01d077e41b43084023803a003c2f484ed14fa008c01c856b15f500e65f7801d166a001c35a836507660bc47a78ba2804729f459a8bef0d92001c560933313a900765ae8b35000e13ac5f74017800e40445f0401582aa001c2bb8a3e801f49ac0034009811e44745d740078012001c5b4400980122ffc5f6800f149a27a40248bad0aea46645c5400f97fe1a1c5f6400997fe00245f68ad3001e42744218ee3000e00545b4400797da001c4f4857102422f0a00ad26113d100265f68009175a16345ff400997da2ffc2c88a4d002a2ffc5a083a9000e155c3698bed0b2229342c286bf00122da400b83d5250a064426c84db17162fec46a864f0b7a2a242fa876121a24cac56984090432181496d905b0222152200bcbed000e16dc4f4806d07fe2fec7d6884b265d00265ff8b410d92001c5f68591149a049c544800903b607ac10a845115a500265f68bff0b2229340038127151227a45a085570b0a0f54942819109b62e2c5fd845113de2b4a003cb41000e00245264015805627a2004c03713d1001e5ff8bed17b2165c4f4816703ba06c415887510c2a1752002c005002a001c004903f12920d1400b80d1004600742a382e102623422004c015000e00140688015000e001416582e100121fb200bc25100b5001600a81bb03a6001416b803900821fb41a281530d7e1b6c01f8e9519ba005c744403f8d7e054c02083cf1d7a342400b8eac8073005400282d703a606ec0208e5919321fb41a281531c961afc36d8017865600e2002c1d30376071c00a8005002e09f499b8042800b00542098005000e20d40e981c70336011470d8d7f1cce046474882831e7500160dd8c9900823964003883503a6005408c80050fda))) (q (q (ReplayFast.packedGroup 6 0xf2403d800c806b008402b82570369005602b89ed03f6008403783170dfe0e3c045906d04e600cc00a839d13da013c42387f1251613148b785b8802b27b401083170dfe09e40fd804f20da0e3c423839b0116277c3fe8035076a194401c89e5002a090c17880a1138500e68e786ff0d7e41c433586d10226178a01ac9ed004207ec83683bf239e058c2238039006a2692010c02113da09dc02788450f1a26041d486c9075500e64eb86ff09ba2694090856d138500d64eb85c7139900c602b800300f209dc1c7816480130604004401f806204a2002c035001205447998dfd0dd62dcc3988009000a00e400f8f3302a2453c6fe86eb16e600fc020800703b60be48609077021e010c8e78277091206d403c88cd1301010e0b2893a807f00fc6b8404180ae00247998dfd02a21bac5b98730807f16dc6ef8e9709fe11d401f4039801216d4004802d00723ccc0c6403980723b24004802d1b0611d402081c10af6121450180428083002400f8005005a360c01c8ec901c611d492087330f8a001c6fe80410da2010c02292771d961b8c27b40458812123c32c84230f8e0fac242829b01f607cc4ce4043801200b46c18ec7024a09a46d54041801200b46c18ec901c637f402084cf091e10a413480a8808310c421b8ec71e0e3b0a01cc5b7001100b63758dfd0dbd00160048035005a001400f85b50b6e001c70f8e1d087a00e470980e90ce2388437186d70dde38540a682470e4613e427f84871b7100b6017802d1b7205bc6a64005807a00146c8403983ae002201ac009003e054401a86bf09c900d6005828504ee00d4094401f9e1e1bfc005801f1a1231ec1d78340803f0024005801f035a06ac1348c3a803f00240058c6f035e09a461640098016002437f83c51175002600f800b007215ec00381a3078a00e411d801f001600240ce85b909aa17a41758609036a02b44e191cf05a500e611d800b003e002408b81a3078a0484285402184ee01e4094401f9e66122c00f884100ad007e00f8557003e01042458841098a010c0108039040a001c31e81210da606d42a186570d2e09942de85f5012619ca010c541094a0c1425681f700423e2417082e306761b8c8454043a05e002c34c869f0d560c7c18b837508e640fc13b81b5060a12b401a80211f120cec3358101090609740b8891280830f5400fc01f0f0e16e2012c13b0b71007e020801f08ae009485a90bb0716081430f902f003e0e6423c857b0ab61454480925a8083122c35f884100ae473c02185b9000e010428b8045040a1aa2022c5170a2a0f9c23d40438916210402b91cf0ab6001c020c323000606d201fc147044d00e6239838d004b18bc31c808304f2021425c400d834e0df41398025055a0a9c006803f00721b441a58537016100fe77f803984260f22006c03f06fa020401285ab001a09cc4388383000e1bfc140817f00720dfc3e6867110b2026c39987c524ee123c11285a280730df41c186ff054e020401f8273004a169c43880390082168c06684890772019403084070c0604bc14340418b363e1201cc081007100fe1be8081004a16ac37f817f06fe11d43e640398dc61b5c19240358b22275c215897880670e3c2d7826d02be08e48a781570955008e2aa82f50d7a008c8288fb107aa4a148d940238da6155424482f5009a1d5c3de8123084e137c1ea401f828a06041c9801f0132015a00fc28500ad007600c86bf0016008c1ca855b00ae0dcc01b82f5003a0f8c27686d31f62094c679801f060e40ec73f40238032002c01186bf00ae0e542ad8373006e0bd400e86d307c613b47d8801f19e615dc01d401f8b4a1afc2eb846706a6007c061827b016a49ba014c1e100ad008e00c830700ae0e540e285770f4239fa00cc00b004600641e186f70736005c32d82f700521acc88988490ea6204428383df10760b043428781014e22f4923894d0b2a4bea014c3170dfe00a424480370062000c0b4403180ee02244f04029832602b200cc00b077e008c00c8029006e0c0a014c3bf073600c4014803323320b9c26c84db05da263c32a86410d7e23542de85f50ce620547678f790ae62d82019c02900620efc2db8033003a07241818395058a1182019c2d10c8200cc17c867d0d662d4c2f48351169500ce1f08657081500c626280298b3a06f41ea402380320e6c35f800b0046195c01483bf14d62c4c32282f90d923bdc4508847109617d43f887191ea21314018859d07aa16f40ed83d8806300640058031004500a60058019004600a4018c03703f500a60118029207607ec11880170d7e16741cd855700963bdc423884b0fe21c648b383d303b60d642dc85610b7900a60fd803702420f0a011cb6d0dfe0c5c6518489006e27b200cc02905f200a4133864500460db41cd801907862d147fc879d0eee0a2c0188b8d0122015a018c00b2332027448b891b01da2ec413386450dfa117c94b87a7102e0f5c1e986750cee0524073824b087e114c0b6923e803300a4011839b0d7e00c432b82670c8a0db400587050b2611c43d288150bea0f5c1e991550cee05241ac845f087e1d6c2de80188063195c13387b3166d00a60118a7f0582008c546836d07363bdc4218ee307fe015a011c02306da014402b40238736195c01982c10cae00cc94786b10d9900762a990510a2a1afc8c8400b800e) (ReplayFast.packedGroup 5 0x6f400a8009001a00dc1f185af0b6e005c00882690af6000425d8a0303090006004800d006e0f8c2d785b70b6a002c14e82690326328c0258295000200ac00981db0032222c00f810b0f4a280c10e81c280330024134800d005600dc36983e30d7e16bc2da85b704820b9403e82b506321294085888a802f0824008c0010012002c006802b002600dc1f18010802b0004004800b001a00ac009803707c6066c1ca8019041200ec167856f0051004e0cd826d03960c5c0f8801907190036004802d0017002c00481990b5e001401b83e30b6e08a2005c009033200048e685af000a00dc14286d304c20f8c13485b714064c044458193059e042a004c001002e005428e801b00123db481380211012002c83a83811f46410c0068025021a048417f80128043005c46080148037005400b80971f09005600b80050b56215c000885d1082025c00d8021039642d41bc802f1aaa19c437f809f01ba00f42d385370442146c046812b0ff2091c00a87ce8043005c013401b9082005c24590eb0dfe43740988416802f00ac01b86bf002e00844208033003616c483e819303a60b3c20b4021838e005e00b801b006e0dcc01583e9032e0f8c3698137026a494445481d9259e0e6c04f8193009615ec6518ef70ace1b2442380550f7220142fa802109aa222a010c659093a16342ed8be8803700dc1b9802b07d2049c8b48020802f00dc01586bf06e60004404901f00fe006c37f8317071e048425281a9052e017424e801708a2222a00dc841006e0f8c0e48d3b002300ec2bb82ce800300c407c85b70b5603cc0058841039200c407c85b7101200041ca80ff01e634ec06781c4800300c42db85ab01e603e4005802b0d7e16c401b907d0a3e066c03f803d01fe1fd480f81e91012210426f80d500c6019437f805d062e0e041be8017094a01f436982e5052e000483081f90866127400886ef01721f843f9873900a6092429182a48017002c00d80088063018401885af03d63d240024031806600c40308f49108100c603080f5006200cc0028097027d00c607a803100670dcc1ea8036806301847a4402f81ee0a740d48398804f04c40f2402183360064907401f9d9e10147c0860e803718344044015805e06540c78e0909fe0f1a006cf852169000e003800d0006008400a801f006202da001c01f001a23f432b802100ae0c5c37f80150c82006c876808b073a07b47a988470fe2000c01981d1064d006e02b8021071e000e0018322801b015c01a800d004200543208127024202b4359801b0e01003602b803500421b4c37f831707e6128c27980030086473c019906d071e009c16683ed086a)) (q (ReplayFast.packedGroup 3 0x1afc01b8373001a002c2a990510abe16e4162818b09110036004800b000216dc2da85af02ae057400280fd1e5a00dc0f586d3001e16f42a18289084e479413486230c6a24540578fb1052500260058001001216d42d78157000a03f4796819b006e07ac369800f0a860fcc8f2810504d2007482880af1f6204cc02f827104021112004c00100ea002c1ee8001000a00ac01b91e5020a0022005c00b006e3e12005c001020e025c0ad8f33232247940a7819903361afc82885b900121b4c09082f50c4618dc352881f003a002c19f83370b7a1494155400b80d60ab407f84448013053c0d98022800300240cc8009001a) (ReplayFast.packedGroup 1 0x6001c004800b000200342d58005006e02bc8f2400d80023ccc006803280130004799800123ca0004004802b0662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27047 : (runProg 6 (evenMask 217) (s27047,get4 s27047 0) p27047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h75 h78 h91 h96 h109 h112 h114 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s27047 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z4936 u127 127),Z882,Z882⟩,⟨(R Z1761 u114 114),Z5903,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2691 u60 60),(R Z7297 u30 30),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z4122,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1076,(R (R Z5171 u109 109) u127 127),Z1076,Z1076⟩,⟨Z1969,Z6298,Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R Z7644 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,(R (R Z4646 u109 109) u127 127),Z387,Z387⟩,⟨Z1209,(R (R Z5406 u114 114) u126 126),Z1209,Z1209⟩,⟨Z2151,(R Z6560 u30 30),Z2151,Z2151⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1481,(R (R Z5681 u109 109) u114 114),Z1481,Z1481⟩,⟨(R (R u46 Z2370 46) u48 48),Z6871,(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5001 u127 127),Z940,Z940⟩,⟨Z1808,Z6006,Z1808,Z1808⟩,⟨(R u117 Z2738 117),Z7395,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z264,(R Z4251 u127 127),Z264,Z264⟩,⟨Z1119,(R (R Z5218 u91 91) u120 120),Z1119,Z1119⟩,⟨Z2001,(R Z6362 u30 30),Z2001,Z2001⟩,⟨(R u121 Z2939 121),Z7702,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z464,(R (R Z4743 u78 78) u109 109),Z464,Z464⟩,⟨Z1288,(R (R Z5469 u91 91) u120 120),Z1288,Z1288⟩,⟨Z2190,Z6662,Z2190,Z2190⟩,Z3353⟩,⟨⟨Z709,(R Z4844 u78 78),Z709,Z709⟩,⟨(R u32 Z1556 32),(R Z5727 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2445,(R Z6992 u30 30),Z2445,Z2445⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5034 u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6078,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7441,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z317,(R (R Z4338 u91 91) u109 109),Z317,Z317⟩,⟨Z1139,(R (R Z5288 u109 109) u120 120),Z1139,Z1139⟩,⟨Z2028,Z6442,Z2028,Z2028⟩,⟨(R u121 Z2982 121),Z7788,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u91 91),(R Z4770 u78 78),(R (R u75 (R Z545 u67 67) 75) u91 91),(R (R u75 (R Z545 u67 67) 75) u91 91)⟩,⟨Z1335,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1335,Z1335⟩,⟨(R u75 Z2235 75),Z6743,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3393⟩,⟨⟨Z739,(R (R Z4864 u78 78) u120 120),Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5782 u127 127),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7072 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4007 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1018,(R Z5086 u126 126),Z1018,Z1018⟩,⟨(R u53 Z1888 53),Z6238,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),Z7514,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4545 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z5339 u127 127),Z1172,Z1172⟩,⟨(R Z2079 u120 120),(R Z6494 u30 30),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z592 68),(R Z4790 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R (R Z5565 u109 109) u127 127),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6794,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3491⟩,⟨⟨(R u32 Z766 32),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u1 Z1666 1),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z7119,Z2645,Z2645⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z891,(R Z4951 u127 127),Z891,Z891⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z7302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4181 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1099,(R (R Z5188 u120 120) u126 126),Z1099,Z1099⟩,⟨(R Z1974 u110 110),(R Z6312 u30 30),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7649 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4686 u114 114) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5413 u120 120) u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2171,Z6592,Z2171,Z2171⟩,(R Z3235 u64 64)⟩,⟨⟨Z654,(R Z4817 u78 78),Z654,Z654⟩,⟨Z1497,(R Z5700 u126 126),Z1497,Z1497⟩,⟨Z2413,Z6898,Z2413,Z2413⟩,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3841,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z950,(R Z5010 u126 126),Z950,Z950⟩,⟨(R Z1816 u67 67),Z6030,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u117 Z2742 117),Z7420,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,(R Z4282 u109 109),Z277,Z277⟩,⟨Z1124,(R Z5233 u126 126),Z1124,Z1124⟩,⟨Z2008,Z6390,Z2008,Z2008⟩,⟨(R u121 Z2943 121),(R Z7735 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z482,(R (R Z4750 u78 78) u127 127),Z482,Z482⟩,⟨(R Z1311 u30 30),(R Z5476 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2212 u11 11),Z6702,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3372⟩,⟨⟨Z719,(R Z4849 u78 78),Z719,Z719⟩,⟨(R u32 Z1560 32),(R (R Z5741 u114 114) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2487 112),Z7006,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3885,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z989 4),(R Z5049 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z7448 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z327,(R (R Z4354 u91 91) u120 120),Z327,Z327⟩,⟨Z1150,(R (R Z5301 u114 114) u126 126),Z1150,Z1150⟩,⟨Z2036,(R Z6455 u30 30),Z2036,Z2036⟩,⟨(R u57 Z3012 57),Z7834,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4775 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R Z5530 u126 126),Z1339,Z1339⟩,⟨(R Z2264 u48 48),Z6767,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3417⟩,⟨⟨(R u75 Z743 75),(R (R Z4870 u78 78) u114 114),(R u75 Z743 75),(R u75 Z743 75)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5790 u109 109) u114 114),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2575,Z7076,Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4025 u78 78) u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1033 53),(R Z5107 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1909 117),(R Z6254 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2844 117),(R Z7568 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4582 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,(R Z5371 u126 126),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 Z3092 124)⟩,⟨⟨Z605,(R (R Z4795 u78 78) u120 120),Z605,Z605⟩,⟨(R u124 Z1436 124),(R (R Z5582 u120 120) u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2310,Z6820,Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u112 Z791 112),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1698 65),(R (R Z5830 u109 109) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z7128 u30 30),Z2658,Z2658⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u114 114),(R Z4961 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z7334,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z248,(R Z4195 u91 91),Z248,Z248⟩,⟨Z1104,(R Z5206 u126 126),Z1104,Z1104⟩,⟨Z1979,Z6322,Z1979,Z1979⟩,⟨(R u121 Z2930 121),Z7657,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4706 u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u57 Z1239 57),(R (R Z5423 u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,Z6610,Z2182,Z2182⟩,Z3321⟩,⟨⟨(R u46 Z661 46),(R (R Z4822 u78 78) u120 120),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5709 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2417,Z6929,Z2417,Z2417⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z967 u67 67) u91 91),(R Z5019 u126 126),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u4 Z1825 4),Z6046,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7428,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,(R Z4307 u126 126),Z301,Z301⟩,⟨Z1128,(R Z5275 u126 126),Z1128,Z1128⟩,⟨Z2013,(R Z6410 u30 30),Z2013,Z2013⟩,⟨(R u57 Z2951 57),(R Z7743 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4758 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1320,(R (R (R Z5482 u91 91) u109 109) u114 114),Z1320,Z1320⟩,⟨(R u75 Z2224 75),Z6732,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3378⟩,⟨⟨(R Z728 u11 11),(R Z4854 u78 78),(R Z728 u11 11),(R Z728 u11 11)⟩,⟨Z1564,(R (R Z5752 u126 126) u127 127),Z1564,Z1564⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7057,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3975 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z5056 u126 126) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z6138,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z7456,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z332 u67 67),(R (R Z4367 u91 91) u127 127),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1157,(R Z5306 u127 127),Z1157,Z1157⟩,⟨(R Z2054 u48 48),Z6459,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R (R Z4780 u78 78) u120 120),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨Z1350,(R Z5549 u126 126),Z1350,Z1350⟩,⟨(R (R Z2268 u48 48) u60 60),Z6782,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3462⟩,⟨⟨Z747,(R (R (R Z4877 u78 78) u109 109) u114 114),Z747,Z747⟩,⟨(R u32 Z1623 32),(R (R Z5795 u109 109) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,Z7083,Z2582,Z2582⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4042 u78 78) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),(R Z5146 u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z6262,Z1928,Z1928⟩,⟨Z2878,(R Z7594 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R Z4613 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R Z5386 u120 120),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6534 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z615,(R (R Z4801 u78 78) u91 91),Z615,Z615⟩,⟨(R Z1469 u30 30),(R Z5661 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u46 Z2355 46),Z6826,(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3506⟩,⟨⟨(R u1 Z823 1),Z4907,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R (R Z5837 u109 109) u126 126) u127 127),Z1712,Z1712⟩,⟨Z2663,Z7137,Z2663,Z2663⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z4978 u127 127),Z917,Z917⟩,⟨Z1797,(R Z5990 u30 30),Z1797,Z1797⟩,⟨(R u53 Z2732 53),(R Z7359 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z253,(R Z4245 u126 126),Z253,Z253⟩,⟨Z1114,(R Z5213 u91 91),Z1114,Z1114⟩,⟨Z1986,Z6340,Z1986,Z1986⟩,⟨(R u121 Z2934 121),(R Z7688 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z452,(R (R Z4730 u126 126) u127 127),Z452,Z452⟩,⟨(R u121 Z1270 121),(R (R Z5452 u91 91) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,Z6634,Z2186,Z2186⟩,Z3339⟩,⟨⟨(R u46 Z670 46),(R Z4839 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5721 u120 120),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2421,Z6937,Z2421,Z2421⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z5028 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6066,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),(R Z7434 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z306,(R Z4315 u91 91),Z306,Z306⟩,⟨Z1134,(R Z5283 u126 126),Z1134,Z1134⟩,⟨Z2024,Z6426,Z2024,Z2024⟩,⟨(R u57 Z2955 57),Z7771,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u91 91),(R (R Z4764 u78 78) u120 120),(R (R u75 (R Z540 u67 67) 75) u91 91),(R (R u75 (R Z540 u67 67) 75) u91 91)⟩,⟨Z1328,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1328,Z1328⟩,⟨(R u75 Z2230 75),(R Z6738 u30 30),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3385⟩,⟨⟨Z735,(R Z4859 u78 78),Z735,Z735⟩,⟨Z1569,(R (R Z5764 u109 109) u120 120),Z1569,Z1569⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7065,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3990 u78 78) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z5069 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z7471,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4419 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,(R Z5318 u91 91),Z1163,Z1163⟩,⟨(R u112 Z2061 112),Z6474,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u68 Z586 68),(R Z4785 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R (R Z5560 u109 109) u114 114),Z1394,Z1394⟩,⟨(R u124 Z2276 124),Z6787,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3472⟩,⟨⟨Z755,(R (R (R Z4882 u78 78) u109 109) u127 127),Z755,Z755⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5812 u120 120) u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,Z7109,Z2623,Z2623⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4091 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),(R (R Z5166 u109 109) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z6282,Z1957,Z1957⟩,⟨(R Z2884 u64 64),Z7634,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4634 u109 109) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1197 32),(R Z5392 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2136,(R Z6546 u30 30),Z2136,Z2136⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z637,(R (R (R Z4805 u78 78) u91 91) u109 109),Z637,Z637⟩,⟨Z1474,(R Z5674 u114 114),Z1474,Z1474⟩,⟨(R u46 Z2365 46),(R Z6839 u30 30),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),(R Z4929 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R (R (R Z5862 u114 114) u126 126) u127 127),Z1735,Z1735⟩,⟨Z2669,Z7164,Z2669,Z2669⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,(R Z4937 u91 91),Z885,Z885⟩,⟨(R Z1762 u114 114),Z5954,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u124 Z2700 124),Z7298,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z213 65),Z4126,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1088,(R (R Z5181 u114 114) u126 126),Z1088,Z1088⟩,⟨(R Z1971 u110 110),Z6302,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7645 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4647 u109 109) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R (R Z5407 u114 114) u127 127),Z1211,Z1211⟩,⟨(R u46 Z2154 46),(R Z6562 u30 30),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4812 u78 78) u91 91) u127 127),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1485,(R (R Z5683 u109 109) u120 120),Z1485,Z1485⟩,⟨(R (R u46 Z2374 46) u48 48),Z6875,(R (R u46 Z2374 46) u48 48),(R (R u46 Z2374 46) u48 48)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z5003,Z941,Z941⟩,⟨(R Z1813 u67 67),Z6010,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u117 Z2739 117),Z7399,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z270,(R Z4254 u91 91),Z270,Z270⟩,⟨Z1121,(R (R Z5220 u91 91) u126 126),Z1121,Z1121⟩,⟨Z2002,Z6366,Z2002,Z2002⟩,⟨(R u121 Z2940 121),Z7707,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z466,(R (R Z4745 u78 78) u114 114),Z466,Z466⟩,⟨Z1302,(R (R Z5471 u91 91) u126 126),Z1302,Z1302⟩,⟨Z2194,Z6666,Z2194,Z2194⟩,Z3355⟩,⟨⟨Z713,(R (R Z4845 u78 78) u120 120),Z713,Z713⟩,⟨(R u32 Z1557 32),(R (R Z5728 u109 109) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6998 u30 30),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R (R Z5035 u109 109) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1839,Z6082,Z1839,Z1839⟩,⟨(R u53 Z2756 53),(R Z7444 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z321,(R (R Z4345 u91 91) u114 114),Z321,Z321⟩,⟨Z1141,(R (R Z5290 u109 109) u126 126),Z1141,Z1141⟩,⟨Z2029,Z6450,Z2029,Z2029⟩,⟨Z2999,Z7809,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),(R Z4772 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1336,Z1336⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,Z3412⟩,⟨⟨Z740,(R (R Z4866 u78 78) u126 126),Z740,Z740⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5784 u120 120) u126 126),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7073,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4013 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z5094 u91 91) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z6242,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R Z7522 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4566 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1175,(R Z5355 u109 109),Z1175,Z1175⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z599,(R (R Z4791 u78 78) u109 109),Z599,Z599⟩,⟨(R u32 Z1406 32),(R (R Z5575 u114 114) u126 126),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2299 46),Z6815,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3493⟩,⟨⟨(R u32 Z770 32),(R (R Z4894 u78 78) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1680,(R (R (R Z5826 u109 109) u114 114) u126 126),Z1680,Z1680⟩,⟨Z2647,Z7120,Z2647,Z2647⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,(R Z4952 u91 91),Z895,Z895⟩,⟨Z1768,Z5970,Z1768,Z1768⟩,⟨(R u53 Z2722 53),Z7304,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,(R Z4182 u126 126),Z225,Z225⟩,⟨(R Z1100 u30 30),(R (R Z5189 u120 120) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1975 u110 110),Z6314,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2927 57),(R Z7650 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4689 u114 114) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5414 u120 120) u127 127),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2176,Z6594,Z2176,Z2176⟩,Z3237⟩,⟨⟨(R u46 Z656 46),(R (R Z4818 u78 78) u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1498,(R (R Z5703 u120 120) u126 126),Z1498,Z1498⟩,⟨Z2414,Z6917,Z2414,Z2414⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z956,(R Z5011 u127 127),Z956,Z956⟩,⟨(R Z1817 u67 67),Z6038,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2743 117),Z7423,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4290 u114 114),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R Z5234 u127 127),Z1125,Z1125⟩,⟨Z2009,Z6394,Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R Z7736 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4752 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1315,(R (R Z5477 u91 91) u120 120),Z1315,Z1315⟩,⟨(R Z2215 u11 11),Z6713,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3373⟩,⟨⟨Z720,(R Z4850 u78 78),Z720,Z720⟩,⟨(R u32 Z1561 32),(R Z5746 u127 127),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7028,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3886,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z990 4),(R Z5050 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6126,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z7450 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z328 u67 67),(R (R Z4361 u91 91) u126 126),(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1151,(R (R Z5302 u114 114) u127 127),Z1151,Z1151⟩,⟨Z2040,(R Z6456 u30 30),Z2040,Z2040⟩,⟨(R u57 Z3013 57),Z7846,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4776 u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,Z5532,Z1340,Z1340⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6769 u30 30),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3418⟩,⟨⟨(R u75 Z744 75),(R (R Z4872 u78 78) u120 120),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨(R u32 Z1611 32),(R Z5791 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,Z7077,Z2576,Z2576⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4029 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R Z5113 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z6256 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2845 117),Z7575,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z358,(R Z4586 u127 127),Z358,Z358⟩,⟨Z1179,(R Z5376 u114 114),Z1179,Z1179⟩,⟨(R u57 Z2097 57),Z6514,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u124 Z3094 124)⟩,⟨⟨Z607,(R (R Z4797 u78 78) u126 126),Z607,Z607⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5583 u120 120) u127 127),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2321,Z6821,Z2321,Z2321⟩,Z3500⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u65 Z1700 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z7129 u30 30),Z2659,Z2659⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z914 u114 114),(R (R Z4964 u91 91) u126 126),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1789,Z5981,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z7340,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z249,Z4199,Z249,Z249⟩,⟨Z1108,(R Z5207 u127 127),Z1108,Z1108⟩,⟨Z1981,Z6326,Z1981,Z1981⟩,⟨(R u121 Z2931 121),Z7661,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4713 u120 120) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5429 u91 91) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u110 110),Z6618,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3325⟩,⟨⟨Z663,(R (R Z4824 u78 78) u126 126),Z663,Z663⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5715 u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2418,Z6934,Z2418,Z2418⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z968 u67 67) u91 91),(R Z5021 u109 109),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u4 Z1827 4),Z6050,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7429,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,(R Z4310 u127 127),Z302,Z302⟩,⟨Z1129,(R Z5276 u127 127),Z1129,Z1129⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨(R u57 Z2952 57),(R Z7751 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u75 Z520 75),(R (R Z4760 u78 78) u109 109),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨Z1322,(R (R Z5483 u91 91) u109 109),Z1322,Z1322⟩,⟨(R u75 Z2225 75),Z6733,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3380⟩,⟨⟨(R u75 Z732 75),(R (R Z4855 u78 78) u120 120),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨Z1565,(R Z5759 u126 126),Z1565,Z1565⟩,⟨(R u112 Z2498 112),(R Z7058 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3979 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z5058 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z6142,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z7458,Z2806,Z2806⟩⟩,⟨⟨(R Z333 u67 67),(R Z4391 u109 109),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1158,(R (R Z5308 u120 120) u126 126),Z1158,Z1158⟩,⟨(R Z2056 u48 48),Z6462,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R (R Z4782 u78 78) u126 126),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨Z1363,(R Z5550 u127 127),Z1363,Z1363⟩,⟨(R u112 Z2269 112),(R Z6783 u30 30),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3467⟩,⟨⟨(R u75 Z748 75),(R (R Z4878 u78 78) u109 109),(R u75 Z748 75),(R u75 Z748 75)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5803 u114 114) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2583,Z7084,Z2583,Z2583⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4043 u78 78) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R Z5157 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6266,Z1937,Z1937⟩,⟨(R Z2880 u64 64),Z7602,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4625 u109 109) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1184 32),(R Z5388 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),(R Z6536 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3098 124)⟩,⟨⟨Z618,(R (R Z4802 u78 78) u91 91),Z618,Z618⟩,⟨(R Z1470 u30 30),(R Z5664 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u46 Z2356 46),Z6827,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3527⟩,⟨⟨(R u1 Z825 1),(R Z4913 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R (R Z5856 u114 114) u127 127),Z1724,Z1724⟩,⟨Z2665,Z7140,Z2665,Z2665⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4993,Z926,Z926⟩,⟨Z1802,Z5994,Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z7367,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z254,(R Z4246 u126 126),Z254,Z254⟩,⟨Z1115,(R (R Z5214 u91 91) u109 109),Z1115,Z1115⟩,⟨Z1992,Z6342,Z1992,Z1992⟩,⟨(R u121 Z2936 121),(R Z7691 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z459,(R (R Z4731 u126 126) u127 127),Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5456 u91 91) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),Z6642,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3341⟩,⟨⟨Z705,(R Z4840 u78 78),Z705,Z705⟩,⟨Z1553,(R Z5723 u126 126),Z1553,Z1553⟩,⟨(R u112 Z2432 112),Z6941,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5030 u109 109) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6068,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),Z7435,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z307,(R Z4322 u91 91),Z307,Z307⟩,⟨Z1135,(R Z5284 u127 127),Z1135,Z1135⟩,⟨Z2025,Z6430,Z2025,Z2025⟩,⟨(R u57 Z2956 57),Z7776,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4766 u78 78) u126 126),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1329,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1329,Z1329⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,Z3386⟩,⟨⟨(R u75 Z736 75),(R (R Z4860 u78 78) u109 109),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨Z1571,(R (R Z5766 u109 109) u126 126),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7066,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3991 u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z5071 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6162,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),Z7480,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4474,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1164,(R (R Z5319 u91 91) u109 109),Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6481,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u68 Z587 68),(R Z4787 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),(R Z5561 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6788,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3475⟩,⟨⟨Z758,(R (R Z4889 u78 78) u114 114),Z758,Z758⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5813 u120 120) u127 127),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2634,Z7110,Z2634,Z2634⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4113 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),(R Z5167 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,⟨(R Z2885 u64 64),Z7638,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4641 u109 109) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1200 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2145,(R Z6548 u30 30),Z2145,Z2145⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z639,(R (R (R Z4807 u78 78) u91 91) u114 114),Z639,Z639⟩,⟨Z1475,(R Z5676 u120 120),Z1475,Z1475⟩,⟨(R u46 Z2366 46),(R Z6845 u30 30),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3536⟩,⟨⟨Z859,(R Z4931 u114 114),Z859,Z859⟩,⟨Z1743,(R (R Z5864 u120 120) u126 126),Z1743,Z1743⟩,⟨Z2678,Z7165,Z2678,Z2678⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,Z4938,Z888,Z888⟩,⟨(R Z1763 u114 114),Z5958,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u124 Z2701 124),Z7300,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4130 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1097 u30 30),(R Z5185 u126 126),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1972 u110 110),Z6306,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7646 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4678 u114 114) u120 120),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1229 u96 96),(R Z5410 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2164,(R Z6564 u30 30),Z2164,Z2164⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4814 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1495,(R (R Z5685 u109 109) u126 126),Z1495,Z1495⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5004 u109 109),Z942,Z942⟩,⟨(R Z1814 u67 67),Z6018,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u117 Z2740 117),(R Z7401 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4255 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1122,(R (R Z5221 u91 91) u127 127),Z1122,Z1122⟩,⟨Z2004,Z6370,Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z7733 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z470,(R (R Z4747 u78 78) u120 120),Z470,Z470⟩,⟨Z1304,(R (R Z5472 u91 91) u127 127),Z1304,Z1304⟩,⟨Z2195,Z6678,Z2195,Z2195⟩,Z3357⟩,⟨⟨Z714,(R (R Z4847 u78 78) u126 126),Z714,Z714⟩,⟨(R u32 Z1558 32),(R (R Z5730 u109 109) u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2485 112),Z7002,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R (R Z5045 u114 114) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6090,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7445 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z322,(R (R Z4346 u91 91) u114 114),Z322,Z322⟩,⟨Z1146,(R (R Z5291 u109 109) u127 127),Z1146,Z1146⟩,⟨Z2030,(R Z6453 u30 30),Z2030,Z2030⟩,⟨(R u57 Z3010 57),Z7810,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4773 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1337,Z1337⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,Z3413⟩,⟨⟨Z741,(R (R Z4867 u78 78) u127 127),Z741,Z741⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5785 u120 120) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4015 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1030 53),(R (R Z5100 u91 91) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1903 117),Z6246,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7528 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4574 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,(R Z5361 u126 126),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6502,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z602,(R (R Z4793 u78 78) u114 114),Z602,Z602⟩,⟨(R Z1418 u60 60),(R (R Z5576 u114 114) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2302 46),Z6818,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3495⟩,⟨⟨(R u32 Z772 32),(R (R Z4896 u78 78) u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1689 65),(R (R (R Z5827 u109 109) u114 114) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z7123,Z2648,Z2648⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,(R Z4957 u91 91),Z901,Z901⟩,⟨Z1776,Z5972,Z1776,Z1776⟩,⟨(R u53 Z2723 53),Z7329,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z228,Z4191,Z228,Z228⟩,⟨(R Z1102 u30 30),(R (R Z5192 u126 126) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1976 u110 110),Z6316,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2928 57),Z7654,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z4690 u114 114) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5417 u126 126) u127 127),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2177,Z6602,Z2177,Z2177⟩,Z3317⟩,⟨⟨Z657,(R (R Z4820 u78 78) u114 114),Z657,Z657⟩,⟨Z1499,(R (R Z5707 u126 126) u127 127),Z1499,Z1499⟩,⟨Z2415,Z6923,Z2415,Z2415⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z964 u67 67) u91 91),(R Z5013 u109 109),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1818,Z6040,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R Z7424 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4298 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R Z5256 u126 126),Z1126,Z1126⟩,⟨Z2010,Z6402,Z2010,Z2010⟩,⟨(R u121 Z2945 121),(R Z7738 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4753 u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1316,(R (R Z5479 u91 91) u126 126),Z1316,Z1316⟩,⟨(R u75 Z2222 75),Z6716,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3375⟩,⟨⟨Z721,(R (R Z4851 u78 78) u109 109),Z721,Z721⟩,⟨(R u32 Z1562 32),(R (R Z5748 u120 120) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2489 112),Z7053,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3967 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R (R Z5052 u120 120) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z6130 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z7451 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z329 u67 67),(R (R Z4362 u91 91) u126 126),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1153,(R Z5303 u120 120),Z1153,Z1153⟩,⟨(R Z2051 u48 48),Z6457,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4778 u78 78) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1343,(R Z5534 u109 109),Z1343,Z1343⟩,⟨(R Z2266 u60 60),Z6776,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3420⟩,⟨⟨Z745,(R (R Z4874 u78 78) u126 126),Z745,Z745⟩,⟨(R u32 Z1612 32),(R (R Z5792 u109 109) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2579,Z7079,Z2579,Z2579⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),(R (R Z4033 u78 78) u120 120),(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨(R u53 Z1041 53),(R Z5136 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨(R u117 Z2848 117),Z7585,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4587 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,(R Z5382 u109 109),Z1180,Z1180⟩,⟨(R u121 Z2112 121),Z6522,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z609,(R (R Z4798 u78 78) u127 127),Z609,Z609⟩,⟨Z1447,(R (R Z5586 u126 126) u127 127),Z1447,Z1447⟩,⟨(R u46 Z2353 46),Z6823,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3501⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4903 u78 78) u126 126) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),(R (R (R Z5833 u109 109) u120 120) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7132 u30 30),Z2660,Z2660⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u114 114),(R (R Z4965 u91 91) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1790,Z5982,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z7350,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z250,Z4214,Z250,Z250⟩,⟨Z1110,(R Z5208 u91 91),Z1110,Z1110⟩,⟨Z1982,Z6330,Z1982,Z1982⟩,⟨(R u121 Z2932 121),Z7670,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4714 u120 120) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5430 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2184 u110 110),Z6622,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3331⟩,⟨⟨(R u46 Z665 46),(R (R Z4825 u78 78) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z5716 u127 127),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2419,Z6935,Z2419,Z2419⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5025 u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u4 Z1828 4),Z6058,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7431,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z303,(R Z4311 u127 127),Z303,Z303⟩,⟨Z1130,(R Z5277 u109 109),Z1130,Z1130⟩,⟨Z2021,Z6418,Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R Z7756 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u75 Z526 75),(R (R Z4762 u78 78) u114 114),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1325,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1325,Z1325⟩,⟨Z2226,Z6736,Z2226,Z2226⟩,Z3382⟩,⟨⟨Z733,(R (R Z4857 u78 78) u126 126),Z733,Z733⟩,⟨Z1566,(R Z5760 u127 127),Z1566,Z1566⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7059,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3982 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z5065 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6146,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),Z7459,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z4406 u120 120),Z334,Z334⟩,⟨Z1160,(R (R Z5309 u120 120) u127 127),Z1160,Z1160⟩,⟨(R u112 Z2058 112),Z6466,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R (R Z4783 u78 78) u127 127),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨(R Z1364 u11 11),(R Z5551 u109 109),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u124 Z2271 124),Z6784,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3470⟩,⟨⟨(R u75 Z749 75),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u75 Z749 75),(R u75 Z749 75)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5805 u114 114) u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2585,Z7107,Z2585,Z2585⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4046 u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1059 117),(R Z5161 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1939 46),Z6270,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2881 u64 64),Z7615,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4627 u109 109) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R Z5389 u127 127),Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z6538 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3102 124)⟩,⟨⟨Z619,(R (R Z4803 u78 78) u91 91),Z619,Z619⟩,⟨(R Z1471 u30 30),(R Z5670 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u46 Z2357 46),(R Z6829 u30 30),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3528⟩,⟨⟨(R u65 Z840 65),(R Z4917 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R (R Z5858 u114 114) u120 120) u126 126),Z1729,Z1729⟩,⟨Z2666,Z7142,Z2666,Z2666⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z4994 u109 109),Z935,Z935⟩,⟨Z1803,Z5998,Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z7385,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z257,(R Z4247 u126 126),Z257,Z257⟩,⟨Z1116,(R (R Z5216 u91 91) u114 114),Z1116,Z1116⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨(R u121 Z2937 121),(R Z7694 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z461,(R Z4734 u78 78),Z461,Z461⟩,⟨(R u121 Z1279 121),(R (R Z5462 u91 91) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),Z6646,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3351⟩,⟨⟨Z707,(R (R Z4841 u78 78) u109 109),Z707,Z707⟩,⟨(R u32 Z1554 32),(R Z5724 u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2434 112),Z6943,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R Z5031 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6070,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7436,Z2753,Z2753⟩⟩,⟨⟨Z315,(R Z4330 u91 91),Z315,Z315⟩,⟨Z1136,(R (R Z5286 u109 109) u114 114),Z1136,Z1136⟩,⟨Z2026,Z6438,Z2026,Z2026⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7779,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u91 91),(R (R Z4767 u78 78) u127 127),(R (R u75 (R Z543 u67 67) 75) u91 91),(R (R u75 (R Z543 u67 67) 75) u91 91)⟩,⟨Z1330,(R (R (R Z5498 u91 91) u114 114) u127 127),Z1330,Z1330⟩,⟨(R u75 Z2233 75),Z6741,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3388⟩,⟨⟨(R u75 Z737 75),(R (R Z4862 u78 78) u114 114),(R u75 Z737 75),(R u75 Z737 75)⟩,⟨Z1572,(R (R Z5767 u109 109) u127 127),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7070,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4002 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z5072 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6234,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z7502 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4498 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,(R (R Z5325 u91 91) u126 126),Z1165,Z1165⟩,⟨(R u112 Z2067 112),Z6484,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z589 68),(R Z4788 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1399 32),(R (R Z5562 u109 109) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2284 124),Z6790,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3488⟩,⟨⟨(R u32 Z761 32),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1659,(R (R Z5816 u126 126) u127 127),Z1659,Z1659⟩,⟨Z2635,Z7113,Z2635,Z2635⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4115 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R (R Z5168 u109 109) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,Z6286,Z1963,Z1963⟩,⟨(R u57 Z2914 57),Z7640,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4642 u109 109) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1202 32),(R (R Z5395 u109 109) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u46 Z2147 46),(R Z6550 u30 30),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z646 u78 78),(R (R Z4808 u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,(R Z5678 u126 126),Z1476,Z1476⟩,⟨(R u46 Z2367 46),Z6851,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3538⟩,⟨⟨Z864,(R Z4933 u120 120),Z864,Z864⟩,⟨Z1749,(R (R Z5868 u126 126) u127 127),Z1749,Z1749⟩,⟨Z2679,Z7295,Z2679,Z2679⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z890,(R Z4950 u126 126),Z890,Z890⟩,⟨(R Z1764 u114 114),Z5966,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2715 u114 114) u120 120),Z7301,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1098 u30 30),(R Z5186 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1973,(R Z6310 u30 30),Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R Z7647 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4685 u114 114) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5411 u127 127),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2166,Z6570,Z2166,Z2166⟩,(R Z3234 u64 64)⟩,⟨⟨Z653,(R Z4815 u78 78),Z653,Z653⟩,⟨Z1496,(R (R Z5686 u109 109) u127 127),Z1496,Z1496⟩,⟨Z2412,Z6886,Z2412,Z2412⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z5007,Z947,Z947⟩,⟨(R Z1815 u67 67),Z6022,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u117 Z2741 117),Z7402,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4259,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1123,(R Z5231 u120 120),Z1123,Z1123⟩,⟨Z2007,Z6378,Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R Z7734 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z476,(R (R Z4749 u78 78) u126 126),Z476,Z476⟩,⟨(R Z1310 u30 30),(R (R Z5473 u91 91) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2210,Z6682,Z2210,Z2210⟩,Z3359⟩,⟨⟨Z715,(R (R Z4848 u78 78) u127 127),Z715,Z715⟩,⟨(R u32 Z1559 32),(R (R Z5731 u109 109) u127 127),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7003,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3884,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z987 4),(R (R Z5046 u114 114) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6106,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z7447 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,(R Z4350 u91 91),Z323,Z323⟩,⟨Z1148,(R (R Z5299 u114 114) u120 120),Z1148,Z1148⟩,⟨Z2033,(R Z6454 u30 30),Z2033,Z2033⟩,⟨(R u57 Z3011 57),Z7824,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4774 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R Z5524 u109 109),Z1338,Z1338⟩,⟨(R (R Z2263 u48 48) u60 60),Z6764,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3415⟩,⟨⟨(R u75 Z742 75),(R (R Z4868 u78 78) u109 109),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5788 u126 126) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7075,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3652⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4018 u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),Z5105,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6250,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),Z7536,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4581 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,(R Z5365 u109 109),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6506,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z603,(R Z4794 u78 78),Z603,Z603⟩,⟨(R u124 Z1435 124),(R Z5579 u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2308,(R Z6819 u30 30),Z2308,Z2308⟩,Z3496⟩,⟨⟨(R Z780 u48 48),(R (R Z4897 u78 78) u127 127),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1694 65),(R (R Z5828 u109 109) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z7125,Z2649,Z2649⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,(R (R Z4958 u91 91) u109 109),Z911,Z911⟩,⟨Z1782,Z5974,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z7333 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z242,(R Z4194 u91 91),Z242,Z242⟩,⟨Z1103,(R Z5202 u114 114),Z1103,Z1103⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z7655,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4701 u126 126),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1235,(R Z5421 u91 91),Z1235,Z1235⟩,⟨Z2178,Z6606,Z2178,Z2178⟩,Z3319⟩,⟨⟨(R u46 Z659 46),(R Z4821 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1531,Z5708,Z1531,Z1531⟩,⟨Z2416,Z6927,Z2416,Z2416⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z966 u67 67),(R Z5017 u120 120),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u4 Z1822 4),Z6042,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7426,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z4306 u126 126),Z281,Z281⟩,⟨Z1127,(R Z5266 u126 126),Z1127,Z1127⟩,⟨Z2012,Z6406,Z2012,Z2012⟩,⟨Z2946,(R Z7739 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z490,(R Z4754 u78 78),Z490,Z490⟩,⟨Z1317,(R (R Z5480 u91 91) u127 127),Z1317,Z1317⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,Z3376⟩,⟨⟨Z725,(R (R Z4853 u78 78) u114 114),Z725,Z725⟩,⟨(R u32 Z1563 32),(R (R Z5749 u120 120) u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7056,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3971 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R (R Z5053 u120 120) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z6134,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z7453,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z330 u67 67),(R (R Z4363 u91 91) u126 126),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1154,(R Z5305 u126 126),Z1154,Z1154⟩,⟨(R Z2052 u48 48),Z6458,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u75 (R u68 Z574 68) 75),(R Z4779 u78 78),(R u75 (R u68 Z574 68) 75),(R u75 (R u68 Z574 68) 75)⟩,⟨Z1346,(R Z5540 u126 126),Z1346,Z1346⟩,⟨(R (R Z2267 u48 48) u60 60),Z6781,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3443⟩,⟨⟨Z746,(R (R Z4875 u78 78) u127 127),Z746,Z746⟩,⟨(R u32 Z1614 32),(R (R Z5794 u109 109) u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,Z7080,Z2581,Z2581⟩,Z3690⟩⟩,⟨⟨⟨Z175,(R (R Z4041 u78 78) u126 126),Z175,Z175⟩,⟨(R u117 Z1053 117),(R Z5140 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1926 46),Z6260,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2857 u120 120) u127 127),(R Z7588 u30 30),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4606 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R Z5384 u114 114),Z1181,Z1181⟩,⟨(R u121 Z2117 121),Z6526,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z612,(R (R Z4799 u78 78) u91 91),Z612,Z612⟩,⟨Z1464,(R Z5655 u109 109),Z1464,Z1464⟩,⟨(R u46 Z2354 46),Z6824,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),Z4904,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R (R Z5834 u109 109) u120 120) u127 127),Z1706,Z1706⟩,⟨Z2661,(R Z7134 u30 30),Z2661,Z2661⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z916 u114 114),(R Z4977 u126 126),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1793,Z5986,Z1793,Z1793⟩,⟨(R u53 Z2729 53),(R Z7353 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,(R Z4238 u120 120),Z251,Z251⟩,⟨Z1113,(R Z5212 u91 91),Z1113,Z1113⟩,⟨Z1984,Z6338,Z1984,Z1984⟩,⟨(R u121 Z2933 121),Z7675,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R (R Z4729 u126 126) u127 127),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5445 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),Z6630,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3337⟩,⟨⟨(R u46 Z667 46),(R Z4838 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5717 u109 109),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2420,(R Z6936 u30 30),Z2420,Z2420⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z5027 u126 126),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z6062 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7432,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,(R Z4314 u91 91),Z304,Z304⟩,⟨Z1132,(R Z5281 u120 120),Z1132,Z1132⟩,⟨Z2022,Z6422,Z2022,Z2022⟩,⟨(R u57 Z2954 57),(R Z7760 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u75 Z532 75),(R Z4763 u78 78),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨Z1326,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1326,Z1326⟩,⟨(R u75 Z2228 75),Z6737,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3384⟩,⟨⟨Z734,(R (R Z4858 u78 78) u127 127),Z734,Z734⟩,⟨Z1568,(R (R Z5762 u109 109) u114 114),Z1568,Z1568⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7062,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3987 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),Z5068,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z6150,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z7463,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4414 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R (R Z5312 u126 126) u127 127),Z1161,Z1161⟩,⟨Z2060,Z6470,Z2060,Z2060⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z4784 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1367 u11 11),(R Z5557 u126 126),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6786,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3471⟩,⟨⟨Z751,(R (R (R Z4881 u78 78) u109 109) u126 126),Z751,Z751⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5809 u126 126),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2613,(R Z7108 u30 30),Z2613,Z2613⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4067,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u117 Z1062 117),(R Z5163 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,Z6274,Z1954,Z1954⟩,⟨(R Z2883 u64 64),(R Z7633 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4629 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1191 32),(R (R Z5391 u109 109) u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2131 u109 109),(R Z6542 u30 30),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z620,(R (R Z4804 u78 78) u91 91),Z620,Z620⟩,⟨Z1473,(R Z5672 u109 109),Z1473,Z1473⟩,⟨(R u46 Z2358 46),Z6836,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),(R Z4919 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R (R Z5859 u114 114) u120 120) u127 127),Z1734,Z1734⟩,⟨Z2667,Z7150,Z2667,Z2667⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5000 u126 126),Z938,Z938⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z7389,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z258,(R Z4250 u127 127),Z258,Z258⟩,⟨Z1117,(R Z5217 u91 91),Z1117,Z1117⟩,⟨Z1998,Z6358,Z1998,Z1998⟩,⟨(R u121 Z2938 121),Z7700,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z462,(R (R Z4736 u78 78) u91 91),Z462,Z462⟩,⟨(R u121 Z1280 121),(R (R Z5465 u91 91) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,Z3352⟩,⟨⟨Z708,(R (R Z4843 u78 78) u114 114),Z708,Z708⟩,⟨(R u32 Z1555 32),(R (R Z5726 u109 109) u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2436 112),(R Z6972 u30 30),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5032 u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6074,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),Z7439,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z316,(R Z4334 u91 91),Z316,Z316⟩,⟨Z1137,(R Z5287 u109 109),Z1137,Z1137⟩,⟨Z2027,Z6440,Z2027,Z2027⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7784,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u91 91),(R (R Z4769 u78 78) u91 91),(R (R u75 (R Z544 u67 67) 75) u91 91),(R (R u75 (R Z544 u67 67) 75) u91 91)⟩,⟨Z1331,(R (R Z5501 u91 91) u126 126),Z1331,Z1331⟩,⟨(R u75 Z2234 75),Z6742,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3390⟩,⟨⟨(R u75 Z738 75),(R Z4863 u78 78),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨Z1593,(R (R Z5778 u114 114) u127 127),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7071,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4005 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R Z5080 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z6236,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7504,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4506 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,(R Z5338 u126 126),Z1169,Z1169⟩,⟨(R u112 Z2071 112),Z6486,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u68 Z590 68),(R Z4789 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1400 32),(R (R Z5564 u109 109) u126 126),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6791,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3489⟩,⟨⟨(R u32 Z764 32),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u1 Z1663 1),(R (R Z5823 u109 109) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7115,Z2639,Z2639⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4118 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z5170 u109 109) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6294,Z1966,Z1966⟩,⟨(R u57 Z2916 57),(R Z7643 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4645 u109 109) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1205,(R (R Z5396 u109 109) u127 127),Z1205,Z1205⟩,⟨(R u46 Z2149 46),(R Z6558 u30 30),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1479,(R Z5679 u127 127),Z1479,Z1479⟩,⟨(R u46 Z2368 46),Z6853,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3539⟩,⟨⟨Z871,(R Z4935 u126 126),Z871,Z871⟩,⟨Z1760,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1760,Z1760⟩,⟨(R Z2690 u60 60),Z7296,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27047 ok27047)
