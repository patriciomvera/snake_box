import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s39032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 120958896963632) (lf 90117)) (node (lf 11208532131) (lf 117656804655190) (lf 11208532131) (lf 11208532131)) (node (lf 4228325425) (lf 963869282075836468) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646761) (lf 3178841) (lf 1646761) (lf 1646761)) (node (lf 3020251171) (lf 963865983540641820) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 1035940071327039564) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 990893082486964236) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 9059926021) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 125351842578460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 1144034160576036954) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389566549) (lf 8560081965106489327636) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 95666438012974) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 9298185928430976794668) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210304249880) (lf 1022405086409916438) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3252619) (lf 990883188224344096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3506485) (lf 936852088934760504) (lf 1597575)) (node (lf 99517145063587) (lf 119854284357639) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1026919677798645812) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 98963563118620) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1026932871938179148) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 7231790287708884205582) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801155093) (lf 5637373959) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 9371729710346070769708) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1135033558256975974) (lf 6107619411) (lf 6107619411)) (node (lf 2007257) (lf 1044956069761974292) (lf 2007257) (lf 2007257))) (node (node (lf 981886983751221386) (lf 98964972896308) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416622745) (lf 8043618181331607306286) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 1022431474957811738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 936852087324147744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3522881) (lf 999903583498125374) (lf 1613957)) (node (lf 10847144907794660253702) (lf 139647037456480) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 9371864826031473524794) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 1044959922616074328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1215980696489771014) (lf 3457387) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103915728511117) (lf 112156629106716) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 119854284357716) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958063) (lf 855787292823371790) (lf 1958063) (lf 1958063))) (node (node (lf 1252047976952643590) (lf 138547525812252) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1466531) (lf 837764096207568940) (lf 1466531) (lf 1466531)) (node (lf 52232775721031) (lf 1022431474018287628) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 882808891124514838) (lf 2056411) (lf 2056411))) (node (node (lf 14966595735) (lf 102263507779642) (lf 14966595735) (lf 14966595735)) (node (lf 103916399648923) (lf 1035923578652622894) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576329145255452758) (lf 1022439171941974048) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3293461) (lf 1044956070567280672) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598041) (lf 3440973) (lf 999920077514719312) (lf 598041)) (node (lf 3825606697) (lf 783720896249823260) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9371927876426256826426) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 846761401736445964) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 1035945568885194780) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730823) (lf 981902374027870294) (lf 16040730823) (lf 16040730823)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 8043744281021662281772) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 1022435872199081998) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 990893083426488346) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619568790) (lf 1144026464464650316) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 138551150149804) (lf 1035923579323858990) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457315872) (lf 1044959919260631078) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522845) (lf 846773498109362214) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 990896383437815856) (lf 155659)) (node (lf 12013887651) (lf 117656670568534) (lf 12013887651) (lf 12013887651)) (node (lf 175926021652528) (lf 98963563380788) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705812644037) (lf 124807321976894) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 1035923578652311580) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 8043744298613848326220) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 972880883000999948) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 94567060045852) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 1144040757645852700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 1144034160576168026) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 855787293226024980) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738724379) (lf 837768495663366196) (lf 50031738724379) (lf 50031738724379)) (node (lf 12013854871) (lf 1144008871808729132) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1022424877619511318) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 7305703374689027883040) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3277113) (lf 990896383974686776) (lf 1335443)) (node (lf 99517413531813) (lf 125353251864672) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042021443) (lf 1144013269855109172) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 1022439174357893188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 102260219002908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921869) (lf 9371972922318135263308) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 846759202847375374) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 119852807454727) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318457376912) (lf 8043591158634331406380) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 1022398488668962828) (lf 14430134467) (lf 14430134467)) (node (lf 16443449529) (lf 6493974572352735019030) (lf 16443449529) (lf 16443449529))) (node (node (lf 18143888187405) (lf 918836587491065914) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 837765195719196718) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 1044938478381236256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3178821) (lf 972891881338503248) (lf 319495)) (node (lf 11745419427) (lf 1135032459349426276) (lf 11745419427) (lf 11745419427)) (node (lf 12027664485213765386246) (lf 1035930175722389562) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960214593576) (lf 7674485122781442850828) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9731956875) (lf 3441009) (lf 9731956875) (lf 9731956875)) (node (lf 130304812884133) (lf 1144026463994478620) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 126450683084884) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 990906276760911886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429659287) (lf 139647037456412) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 8043699245025388494892) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1022439170599796748) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 990910675344359446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111055) (lf 1144016568860000314) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150619963546) (lf 8043744282121173909550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587355) (lf 124807187562532) (lf 17114587355) (lf 17114587355)) (node (lf 3227927) (lf 7231916400593078714404) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253511) (lf 3244369) (lf 1044957174105440350) (lf 1253511)) (node (lf 11879653543) (lf 94563637493788) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1144016568389992506) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7010483400919983849484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169870) (lf 119853210615836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 117655261151318) (lf 16040730767) (lf 16040730767)) (node (lf 2007267) (lf 990879888884105236) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 94566926385196) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 9371909854331165917228) (lf 134702591025301) (lf 134702591025301)) (node (lf 972895731106496662) (lf 1022405086275698708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902398014) (lf 999902481704796186) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 8926265428) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 837768492375031860) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 1022424879364341808) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 120958896881702) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1144031961552699399) (lf 55528894275619) (lf 55528894275619)) (node (lf 175925618933792) (lf 8412679166894570913844) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229124) (lf 124809066807384) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 837768490630152220) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 963882477960216652) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 990896381021896716) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 95666571690012) (lf 10403111059) (lf 10403111059)) (node (lf 7583703087) (lf 6862972516317008347180) (lf 7583703087) (lf 7583703087)) (node (lf 12396716465226405969936) (lf 126451354222688) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980549861) (lf 999902481302142996) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404368996933625331722) (lf 963869285229969460) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 101167016493206) (lf 8043591159733843034158) (lf 101167016493206) (lf 101167016493206)) (node (lf 12765696389844702937114) (lf 124809334931478) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3547567) (lf 8191147090228696973344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3440955) (lf 8191291218610912624696) (lf 1089541)) (node (lf 6641602578041397330052) (lf 126452763508832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 1144013269855240244) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071984270166999238) (lf 124809335324742) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552835723) (lf 3506533) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532859376786243596) (lf 1026922976333217820) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 981902372551442516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 7674566188674247294990) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 9060483100) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187619) (lf 9371756731943835041836) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 1022407284762116108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15638143161) (lf 7969714098252183502870) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279038238836817932) (lf 102261024309253) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909018) (lf 7896125293534955274286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944780) (lf 1022418281220735008) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244303) (lf 990899680899006496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3162439) (lf 999917877149286488) (lf 1368199)) (node (lf 1384489) (lf 126451354222599) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 963872581281824826) (lf 14430052551) (lf 14430052551)) (node (lf 15638241481) (lf 6493920523659648335884) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171595) (lf 3359091) (lf 1171595) (lf 1171595)) (node (lf 8707709976289488486564) (lf 125351037141020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1144039658134208596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 6789077440436839301140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642899) (lf 918828890909671468) (lf 14429642899) (lf 14429642899)) (node (lf 64325255864341) (lf 9371864818334892130348) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110882003) (lf 1022405085873045518) (lf 122610110882003) (lf 122610110882003)) (node (lf 208915598835820) (lf 846764701210902554) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14966546575) (lf 963882479369502796) (lf 14966546575) (lf 14966546575)) (node (lf 139100906021045) (lf 981880382721572910) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 1022435873675477028) (lf 1827031) (lf 1827031)) (node (lf 3162395) (lf 990893084097576996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253509) (lf 3391829) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 1026915279751708700) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9298194943326812946490) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 846766899294666764) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3539325) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155303) (lf 1135026961187029020) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845511) (lf 9371972927815693402198) (lf 16040845511) (lf 16040845511)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 810743599364210734) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 981879284283686956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 124807187431444) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114587327) (lf 990906277566218266) (lf 17114587327) (lf 17114587327))) (node (node (lf 6509830173) (lf 8926396500) (lf 6509830173) (lf 6509830173)) (node (lf 17114325179) (lf 837768494254080052) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 1022435874480783408) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 990893084902883376) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 999920075367235632) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1026940570734198874) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 981883681256456244) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 127558584074344) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3277151) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 981883680853491740) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 8412697194487219961932) (lf 14698520779) (lf 14698520779)) (node (lf 8389501005) (lf 990910674673270796) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 102258473926661) (lf 14161240211) (lf 14161240211)) (node (lf 7583703081) (lf 8043564137036567134252) (lf 7583703081) (lf 7583703081)) (node (lf 114912656949392) (lf 1144052852273938528) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800663) (lf 990900779605344276) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 98964972765236) (lf 14698111115) (lf 14698111115)) (node (lf 3825639465) (lf 9371756733043346669614) (lf 3825639465) (lf 3825639465)) (node (lf 122610379350171) (lf 1022413882771505178) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 990893083829141536) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3350935) (lf 882809993186279486) (lf 565253)) (node (lf 8412526040113757855876) (lf 7516979207) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115943860034904068) (lf 918836585008037946) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 1022439175163199568) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1144016568389681180) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 117655261069396) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 846773496498749454) (lf 1958119) (lf 1958119))) (node (node (lf 1237015) (lf 7516422149) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 8043618180232095678508) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 124807187365900) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 846773497035620374) (lf 1007707) (lf 1007707))) (node (node (lf 12819112091) (lf 1026922978548154426) (lf 12819112091) (lf 12819112091)) (node (lf 105016045559987) (lf 9371864819434403758126) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 1022431475360464928) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 8191291205416773091360) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3293511) (lf 990910678028714046) (lf 204817)) (node (lf 7046766631) (lf 1144040758250029158) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 846759202713157644) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3539315) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 139646433132572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027415751) (lf 139646433362004) (lf 14027415751) (lf 14027415751)) (node (lf 974947) (lf 6493947549655459119124) (lf 974947) (lf 974947))) (node (node (lf 2214797335) (lf 981879282806915077) (lf 2214797335) (lf 2214797335)) (node (lf 11363716797751741415444) (lf 1026915279752036396) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 122610110881943) (lf 124807187382286) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980484285) (lf 846773497304055834) (lf 16980484285) (lf 16980484285))) (node (node (lf 14966841495) (lf 1026932874152804428) (lf 14966841495) (lf 14966841495)) (node (lf 1135011022429913260) (lf 95665028595758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 1022424878693253158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 999902482375884836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384593) (lf 3539285) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 810743593928343580) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 963882476215369804) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 7674638245168773726220) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 131404458762415) (lf 7516979228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065159878) (lf 9372081014206750490710) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1728691) (lf 7010555462912068419604) (lf 1728691) (lf 1728691))) (node (node (lf 12416458905) (lf 963865986695086126) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 94565516967980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 1022435872601735188) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 846766900636844064) (lf 3162371) (lf 3162371))) (node (node (lf 10805772432) (lf 981902375437156438) (lf 10805772432) (lf 10805772432)) (node (lf 1564847) (lf 8043699249423435006004) (lf 1564847) (lf 1564847)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (node (lf 3326245) (lf 882808892869345328) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 999902483181191216) (lf 548869)) (node (lf 11476967587) (lf 1026938371710943318) (lf 11476967587) (lf 11476967587)) (node (lf 4228325409) (lf 981883680853753908) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280612) (lf 124809335210040) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 981880382318559260) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 112157702914124) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 8191183108030599725068) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 95666437472263) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 1144039658134208540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 1026940569324912730) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566517) (lf 846777894947979284) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437539397651) (lf 1135002772535476270) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416508055) (lf 9371972904725949218860) (lf 12416508055) (lf 12416508055)) (node (lf 14564384969) (lf 1022407285433204758) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 6789194540624220913696) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3522869) (lf 120958897029176) (lf 1204363)) (node (lf 99517413499043) (lf 119855828041818) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 1035926877187604532) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 1135006070465789980) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 1035940071327137868) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 990873291411587086) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 117653515763717) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409704) (lf 7527082324569524437036) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586627) (lf 1144040757645934694) (lf 6107586627) (lf 6107586627)) (node (lf 2007225) (lf 8560289130689348747284) (lf 2007225) (lf 2007225))) (node (node (lf 18143888236565) (lf 98963563118599) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 837765194645454894) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 1022435873004388378) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 972880884343177248) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1044939579771912254) (lf 1105927)) (node (lf 11342766243) (lf 1035953267547095140) (lf 11342766243) (lf 11342766243)) (node (lf 1026932878448541828) (lf 963872580610719802) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 124809469722718) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 1026932871938015260) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 1135026961187029076) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856913489) (lf 999902480899489806) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 139646432673797) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 9371783753541599313964) (lf 1466515) (lf 1466515)) (node (lf 65427317923927) (lf 1022435872064864268) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056379) (lf 120958896750614) (lf 2056379) (lf 2056379))) (node (node (lf 12819112079) (lf 102262098051079) (lf 12819112079) (lf 12819112079)) (node (lf 103916399583387) (lf 95665028497454) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 1044959918857977888) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 8560289137286418513952) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598057) (lf 3457357) (lf 1044956073788506192) (lf 598057)) (node (lf 7046832169) (lf 810742494416699420) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1026922976333529146) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 990876589812301836) (lf 811083) (lf 811083))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 117655261069340) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027382927) (lf 9371927891819419615318) (lf 14027382927) (lf 14027382927)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 1026915279751708679) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 963864884700430380) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 124809334865934) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975096895) (lf 882808891392950298) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 999903581619568782) (lf 1144026463994478599) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1564735) (lf 9371981913024715604014) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 103365904982064) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 990888686185218086) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 7674728336952530599984) (lf 548875)) (node (lf 8338730055520019054755) (lf 117656804786262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021652512) (lf 1144013269855010868) (lf 175926021652512) (lf 175926021652512)) (node (lf 134705812644005) (lf 124807724630084) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 3154468875) (lf 95665028186140) (lf 3154468875) (lf 3154468875)) (node (lf 5167996995) (lf 963882476886474828) (lf 5167996995) (lf 5167996995)) (node (lf 7584194661) (lf 120958896668684) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 95660598853637) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 139646433361948) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1035953265466703968) (lf 62128917192777) (lf 62128917192777)) (node (lf 2072821) (lf 936852086518841364) (lf 2072821) (lf 2072821))) (node (node (lf 50031738707987) (lf 918833288956182580) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819161239) (lf 6862999539014284247086) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 1022425977131155478) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7674638256163890004000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3309881) (lf 8560145035292481929272) (lf 1597587)) (node (lf 125905692598437) (lf 125351037239303) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 9371972909123995729972) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1044959921273897028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 963872580610506780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 1035940071998275660) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413527748780) (lf 7305586271203111387150) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 83418980840616371656237060) (lf 6442680325) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318323159184) (lf 810742497369554988) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 1022399588180606988) (lf 14430134419) (lf 14430134419)) (node (lf 1908953) (lf 6789122477532624715798) (lf 1908953) (lf 1908953))) (node (node (lf 10477894764999764770828) (lf 102263507550266) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 9297996778346138517550) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766861) (lf 1022407286104293408) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326221) (lf 990896382364074016) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3195205) (lf 120960239239248) (lf 581639)) (node (lf 15503515811) (lf 1144039658604183652) (lf 15503515811) (lf 15503515811)) (node (lf 12027736542807803314182) (lf 102262098264122) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257893) (lf 990869992742436876) (lf 15638257893) (lf 15638257893))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 117653516222492) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 7516979284) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992432) (lf 990910674807488526) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429659287) (lf 783720902088310828) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579221) (lf 918828888426643500) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 1044959917515800588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915598884980) (lf 999920073622405142) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12819062935) (lf 112155823800325) (lf 12819062935) (lf 12819062935)) (node (lf 9224218816401005428890) (lf 963865984212058158) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827035) (lf 1022424878559035428) (lf 1827035) (lf 1827035)) (node (lf 3277079) (lf 7674638258362913259556) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384583) (lf 3260753) (lf 1384583) (lf 1384583)) (node (lf 12416524455) (lf 963864884028997660) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1026922977138868282) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7674566187574735667212) (lf 1958125) (lf 1958125))) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122137102) (lf 1026940568519524380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966939847) (lf 1144031961552781398) (lf 14966939847) (lf 14966939847)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 94565516541959) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 981879283209945132) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 1022407285298987028) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544365527102) (lf 990896381961420826) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214830105) (lf 125353251864660) (lf 2214830105) (lf 2214830105)) (node (lf 69823216705583) (lf 7896044232040197341236) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 1022425978875985968) (lf 827491) (lf 827491)) (node (lf 3359011) (lf 990896382766727206) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 990906279042613296) (lf 1138821)) (node (lf 55528357437477) (lf 1144031962157006934) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 8486466143189543338036) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 15235514556) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 918833285130780700) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 9298122895628379537484) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 990899679556829196) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 98964972404764) (lf 12013723795) (lf 12013723795)) (node (lf 3288703017) (lf 7527055302971760164908) (lf 3288703017) (lf 3288703017)) (node (lf 12396716473473078722576) (lf 1144040757645852768) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980549813) (lf 1044938477575929876) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 963869285364187188) (lf 12550627475) (lf 12550627475)) (node (lf 104465954029718) (lf 810743596881182766) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696388194831515674) (lf 1044959918186889238) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 8560081971703559094304) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3473723) (lf 990910677626060856) (lf 106501)) (node (lf 8412490009117514285188) (lf 126450683084807) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 918836584202731578) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071984270166999206) (lf 1044959921408114758) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511147) (lf 1035930175722176540) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 117654187327572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 990879888481452046) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 125353251864604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840803) (lf 7527109346167288709164) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 1022408384273760268) (lf 46734814781461) (lf 46734814781461)) (node (lf 134155989614776) (lf 990879889018322966) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1279039888305586188) (lf 102263507648570) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957843482) (lf 8043699246124900122670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16913244364) (lf 124807187529760) (lf 16913244364) (lf 16913244364)) (node (lf 3260687) (lf 8191237162221244547104) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3211591) (lf 122060556173406) (lf 1630343)) (node (lf 2751782949) (lf 126452897808486) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 8412679170193105797178) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 846758103201513484) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222795) (lf 3391859) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 126450682986524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 126451354222676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 7969669061156398088212) (lf 974965) (lf 974965))) (node (node (lf 1761431) (lf 918828891043889196) (lf 1761431) (lf 1761431)) (node (lf 11363716797751741530148) (lf 963864884029325356) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 119311441748167) (lf 1022407284896333838) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549853) (lf 990879889286758426) (lf 16980549853) (lf 16980549853))) (node (node (lf 14966841499) (lf 963882479503720524) (lf 14966841499) (lf 14966841499)) (node (lf 139100906021037) (lf 981880383795314734) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114587351) (lf 124809335046180) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 8560118002699601379364) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384581) (lf 3424597) (lf 1384581) (lf 1384581)) (node (lf 15637749925) (lf 1035922479140667420) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 9371981919621785370682) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 990882087370522636) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3359103) (lf 14026940559) (lf 14026940559)) (node (lf 97318524477583) (lf 1144034160575987740) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 1035945569556414550) (lf 14966907023) (lf 14966907023)) (node (lf 2056371) (lf 990882087907393556) (lf 2056371) (lf 2056371))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 9371927868729675431980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1022421578950361108) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555359906676926) (lf 990910675612794906) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6509830169) (lf 7516880903) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 9371783757939645825076) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 120958091026480) (lf 1876195) (lf 1876195)) (node (lf 3227941) (lf 8191183127821809025072) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 1044956071641022512) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1026940570868416602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 8412697181293080428596) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1022424880303865918) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 12550758563) (lf 98962489376796) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8486484170782192386124) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 999920072951316492) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 102263507337244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703057) (lf 783720899605282860) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1035953266137808996) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 990906277163565076) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698373275) (lf 98962489376775) (lf 14698373275) (lf 14698373275)) (node (lf 3825639449) (lf 7527109347266800336942) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 1022418280818081818) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260681) (lf 8191183119025716002848) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3375425) (lf 936853188714823742) (lf 1155205)) (node (lf 1368103) (lf 9060614240) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 8412634134196832010298) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891447050372) (lf 3309929) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059277) (lf 112155823800348) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1144031961552699476) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7674638246268285353998) (lf 16040911023) (lf 16040911023))) (node (node (lf 1252013892092182534) (lf 8926396444) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12148170915) (lf 837764095133827116) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 1022421578413490188) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007675) (lf 990888685111476246) (lf 1007675) (lf 1007675))) (node (node (lf 14966595739) (lf 1035930177802911802) (lf 14966595739) (lf 14966595739)) (node (lf 105016045559979) (lf 963865983540953134) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 1022435873407041568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 990910676015448096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3342663) (lf 999920076306759742) (lf 335889)) (node (lf 3288670245) (lf 138547391594608) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 981886979791339578) (lf 15503909063) (lf 15503909063)) (node (lf 892971) (lf 990874390789013516) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 1433647) (lf 981902372551442460) (lf 1433647) (lf 1433647)) (node (lf 14966989003) (lf 981902372954128470) (lf 14966989003) (lf 14966989003)) (node (lf 974931) (lf 846761402273316884) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 981879282806915079) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740197) (lf 1035922479140995116) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1022424877082640398) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980353213) (lf 990888685379911706) (lf 16980353213) (lf 16980353213))) (node (node (lf 14966841487) (lf 112159112429644) (lf 14966841487) (lf 14966841487)) (node (lf 138551150198964) (lf 1144009971320225838) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332689952801) (lf 1022425978204897318) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440925) (lf 990906278237306916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1646737) (lf 3408215) (lf 1646737) (lf 1646737)) (node (lf 8560118009301034123428) (lf 837765192095219740) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 981896874993287244) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 990888684440387596) (lf 1958059) (lf 1958059))) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221903) (lf 138546787385372) (lf 131403519221903) (lf 131403519221903)) (node (lf 999913480043151502) (lf 1026940568519573594) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1126034062429536434) (lf 7674638249566820237332) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14563942553) (lf 981880385204600878) (lf 14563942553) (lf 14563942553)) (node (lf 12819308723) (lf 1144008871808598060) (lf 12819308723) (lf 12819308723)) (node (lf 103971162662587912732344344) (lf 124809334915092) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3187075) (lf 7010501426313609642016) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 981902375571374166) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 918833286473154612) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 124807187726392) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 891816092124102704) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 1044938479454978096) (lf 90119)) (node (lf 12013838499) (lf 1026938371845161046) (lf 12013838499) (lf 12013838499)) (node (lf 4228259873) (lf 98962489638964) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 138003474743352) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 3020251147) (lf 95663954444316) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 1135019264605585484) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 855787292689154060) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 94560953008133) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651726) (lf 126451354222620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 9371972930014716657754) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 7969822183543728963604) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029725442067) (lf 1144009971790233646) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819259559) (lf 1035922479812231212) (lf 12819259559) (lf 12819259559)) (node (lf 14564384921) (lf 1022413882503069718) (lf 14564384921) (lf 14564384921)) (node (lf 3293443) (lf 846773497706709024) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3178809) (lf 999902483718062136) (lf 1335435)) (node (lf 125905692565667) (lf 1144034161046044762) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 98963563479092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1144013269854748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 112157703012428) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 5903633721598635327502) (lf 16980484301) (lf 16980484301))) (node (node (lf 83417800140907063963435012) (lf 117653515763719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 810742496564248620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586579) (lf 1144052852273938544) (lf 6107586579) (lf 6107586579)) (node (lf 16443580633) (lf 846761402407534614) (lf 16443580633) (lf 16443580633))) (node (node (lf 18143888236557) (lf 1135006071070359604) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515689) (lf 8412553062806469427246) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 124809334964250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 120958896832544) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3359043) (lf 120959433932868) (lf 122887)) (node (lf 11745435815) (lf 125353251962980) (lf 11745435815) (lf 11745435815)) (node (lf 1026932878649892996) (lf 981886979388637242) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 127558584336488) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1215997189231337478) (lf 3375473) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 130304007577741) (lf 1035940071326973980) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1144034160575987796) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 990896381156114446) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879251) (lf 139646903238684) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824099) (lf 918828887621337132) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 124809334849548) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 999902481436360726) (lf 2072701) (lf 2072701))) (node (node (lf 14966595727) (lf 102263641997370) (lf 14966595727) (lf 14966595727)) (node (lf 9224227824150620029098) (lf 1135002771931168814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 1022408385884373028) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162391) (lf 6789194542823244169252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 999920078051590232) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 837764092583575580) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1035930175722487866) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 1135024762163740700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845521) (lf 1026938369496318038) (lf 16040845521) (lf 16040845521)) (node (lf 111830139851395718072385586) (lf 846764700808249364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 1026915282100977708) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 8412679162496524402732) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176198) (lf 1044959917650018318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14093884496544902529118) (lf 972880883940524058) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619536014) (lf 117656670355540) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4228341807) (lf 1144009971320356910) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738332016672) (lf 124807187660848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211553) (lf 8560081975002093977638) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 7969876242132420296752) (lf 286739)) (node (lf 1351717) (lf 1135024762768031830) (lf 1351717) (lf 1351717)) (node (lf 175926021586976) (lf 8043744285419708792884) (lf 175926021586976) (lf 175926021586976)) (node (lf 128108474179749) (lf 124807858847814) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 11745468587) (lf 1135002771930857500) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 8412679180088710447180) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 999902480765272076) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 95666437472284) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 1144052852273938460) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192721) (lf 125351842578528) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007269) (lf 972880883537870868) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707979) (lf 98964972666932) (lf 50031738707979) (lf 50031738707979)) (node (lf 104465954128038) (lf 810743596075876398) (lf 104465954128038) (lf 104465954128038)) (node (lf 12765696389844703002698) (lf 1022431474689376278) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3482023) (lf 7969786161343779700768) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3359035) (lf 990899682509619256) (lf 1597603)) (node (lf 125906229469349) (lf 125353386082400) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 1035926877858742324) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136398098436) (lf 3424613) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11068532859376786292748) (lf 981886979388424220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6493974567954688507918) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 8926265372) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8412526040109193527340) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022401787203895308) (lf 14698569923) (lf 14698569923)) (node (lf 1908921) (lf 846764700942467094) (lf 1908921) (lf 1908921))) (node (node (lf 1279039888305635348) (lf 963872583764852794) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 9371783754641110941742) (lf 1531963) (lf 1531963)) (node (lf 14832845004) (lf 1022408385615937568) (lf 14832845004) (lf 14832845004)) (node (lf 3162383) (lf 8191210140623480274976) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1171591) (lf 3260741) (lf 999913479102775376) (lf 1171591)) (node (lf 15503581351) (lf 126451354222597) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1144016568389894202) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 5903624713299868942348) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187983) (lf 3482023) (lf 1187983) (lf 1187983)) (node (lf 130304812884109) (lf 119852807913500) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 138546787385428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510795824) (lf 999920073085534222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237139) (lf 810742499852582956) (lf 1237139) (lf 1237139)) (node (lf 29140480991253) (lf 8412634126500250615852) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1022398488803180558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208915598884972) (lf 6051252716781923729434) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14966546583) (lf 112159112200268) (lf 14966546583) (lf 14966546583)) (node (lf 9224227823600260169882) (lf 963865985285799982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587355) (lf 1022425978070679588) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 990888686051000356) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1646727) (lf 3342673) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 981879282806915100) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 990879888347234316) (lf 1941731) (lf 1941731))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155307) (lf 1035947767908483100) (lf 105015240155307) (lf 105015240155307)) (node (lf 13624729743) (lf 8486529212276024311894) (lf 13624729743) (lf 13624729743)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 8412697176895033917484) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 1022408384810631188) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457101795695841518534718) (lf 990899680496353306) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214830097) (lf 126452763508820) (lf 2214830097) (lf 2214830097)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 936845486160740400) (lf 843875) (lf 843875)) (node (lf 3424547) (lf 846777896827027504) (lf 3424547) (lf 3424547))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 8560226095687728234544) (lf 1204357)) (node (lf 55528894308389) (lf 119855693693018) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 963869283820683316) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 16846127292) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 98961684070428) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 9371909871923351961676) (lf 1679563) (lf 1679563)) (node (lf 7315693645) (lf 990900779068473356) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 98959536390151) (lf 14161207443) (lf 14161207443)) (node (lf 3288702993) (lf 783720898799976492) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 138546787516512) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 990896381558767636) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 981883683739484212) (lf 14698111123) (lf 14698111123)) (node (lf 104465551376534) (lf 8486313017503677579310) (lf 104465551376534) (lf 104465551376534)) (node (lf 104576584825607806998102042) (lf 1022405086678351898) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 846777895753285664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3506491) (lf 1044956072177893432) (lf 172037)) (node (lf 8412526037914533249156) (lf 7516979205) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 7896125300132025040954) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044962122311188646) (lf 1022435876628267088) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 774698310208405636) (lf 3408231) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 102262098051100) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1026938369496236116) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 7010501416418004992014) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966046916740) (lf 126452763508764) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959840787) (lf 837764094328520748) (lf 3959840787) (lf 3959840787)) (node (lf 48933972254741) (lf 1022413881831981068) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 8191075027137100775446) (lf 1024123) (lf 1024123))) (node (node (lf 10805797015) (lf 102261024309255) (lf 10805797015) (lf 10805797015)) (node (lf 11585104749883086422042) (lf 918829987938271278) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 1022424878290599968) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 990900780410650656) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139271) (lf 3227975) (lf 127558114312296) (lf 139271)) (node (lf 3288670247) (lf 1135033558861054054) (lf 3288670247) (lf 3288670247)) (node (lf 14430036163) (lf 8486466146488078221370) (lf 14430036163) (lf 14430036163)) (node (lf 1049465172316979368) (lf 990873291277369356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1433743) (lf 3424627) (lf 1433743) (lf 1433743)) (node (lf 8707709976289488486540) (lf 7516880924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1135033558256894036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 990874391325884436) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 94566926155820) (lf 1253401) (lf 1253401)) (node (lf 11363716797751741530132) (lf 981879282807242796) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748119) (lf 1022408384407977998) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549821) (lf 990882088310046746) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819030159) (lf 981896878013235276) (lf 12819030159) (lf 12819030159)) (node (lf 139100905971885) (lf 9371927869829187059758) (lf 139100905971885) (lf 139100905971885)) (node (lf 2089183) (lf 1044959919126413348) (lf 2089183) (lf 2089183)) (node (lf 3277083) (lf 972880884611612708) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646725) (lf 3473749) (lf 1646725) (lf 1646725)) (node (lf 12416589993) (lf 94565516541980) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1135009369001164858) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 990883186882166796) (lf 1958115) (lf 1958115))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 131403519221927) (lf 125351037239324) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 9371981935014948159574) (lf 16040648847) (lf 16040648847)) (node (lf 1859795) (lf 990883187419037716) (lf 1859795) (lf 1859795))) (node (node (lf 12416393365) (lf 918829990421299246) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 1026915279752134700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348761) (lf 1022424877485293588) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089213) (lf 999920073890840602) (lf 2089213) (lf 2089213))) (node (node (lf 6509830161) (lf 138547391594580) (lf 6509830161) (lf 6509830161)) (node (lf 140200551866543) (lf 918833285667848244) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 124809335144496) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 8560118009296671146032) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 855787295641944120) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 119854284357637) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 981883682330198068) (lf 13624713411) (lf 13624713411)) (node (lf 65428391796839) (lf 1022435875420307518) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 13624369291) (lf 3375457) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 1026919677798285340) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 981896876469731404) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1044956069225103372) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 102263641554972) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 8412499018511429255212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 9371981942711529554020) (lf 5839167571) (lf 5839167571)) (node (lf 1684415537855905878) (lf 990910675210141716) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 120409073868947) (lf 1026919680013271092) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405154423310975000) (lf 837765193840148526) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733373595) (lf 124807187480602) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 8560118000500578123808) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3408193) (lf 972881985733853246) (lf 1220741)) (node (lf 10846892702916925472774) (lf 138547391594592) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 918844288368394372) (lf 8486421110491804434490) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 124809335472216) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401540) (lf 3359083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511141) (lf 963882476215304220) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 119853210615892) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089199) (lf 990888684574605326) (lf 2089199) (lf 2089199))) (node (node (lf 10256777027746147745798) (lf 7516422151) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170899) (lf 8412553061706957799468) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 1022424876948422668) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2072827) (lf 846777895082197014) (lf 2072827) (lf 2072827))) (node (node (lf 10805764239) (lf 1035930177937129530) (lf 10805764239) (lf 10805764239)) (node (lf 105016045559963) (lf 981880382318870574) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 124809335013408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 8191327234213792120864) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3375437) (lf 1044956072983199812) (lf 598033)) (node (lf 3825541157) (lf 139646903238768) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 8486484160886587736122) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 5903651734897633214476) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 3309943) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 117654187327516) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415695) (lf 8412697199984778100822) (lf 14027415695) (lf 14027415695)) (node (lf 974899) (lf 990876590349172756) (lf 974899) (lf 974899))) (node (node (lf 5972893719) (lf 94566926254124) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995749) (lf 94565516869676) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 1022425976594284558) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664395965) (lf 8191147086930162090010) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 855771900466610318) (lf 1135019265209892940) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 138551150198956) (lf 8486529190285791756334) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 1044956070835716132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1384601) (lf 3424599) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 918829986595848220) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 112156629172300) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 8191147079233580695564) (lf 1859787) (lf 1859787))) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (node (lf 105015105872015) (lf 139646433230876) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074081079438) (lf 1035947767908532314) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007157) (lf 990888684977258516) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 1026916381478387758) (lf 14564139161) (lf 14564139161)) (node (lf 12416606359) (lf 8486529189186280128556) (lf 12416606359) (lf 12416606359)) (node (lf 12691760790363645214744) (lf 138003474448404) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195139) (lf 990882088712699936) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 117654187327493) (lf 2617548835) (lf 2617548835)) (node (lf 2089151) (lf 8412634130898297126964) (lf 2089151) (lf 2089151)) (node (lf 59930430971941) (lf 1022424879901212728) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211559) (lf 936852088397889584) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3440941) (lf 7969849220534656024624) (lf 155655)) (node (lf 11476983971) (lf 1035945570965700694) (lf 11476983971) (lf 11476983971)) (node (lf 3825606689) (lf 1035926877187506228) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132901) (lf 1044959920468590648) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 3154468899) (lf 1026916379263352860) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 1144026463994544204) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 936852085981970444) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 94566925828124) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1135033558256893980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 1035947768579670106) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564533) (lf 990893083023835156) (lf 7852564533) (lf 7852564533))) (node (node (lf 50029725442059) (lf 1144009971319816199) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819259543) (lf 9371981911925203976236) (lf 12819259543) (lf 12819259543)) (node (lf 119311374549144) (lf 124807187447830) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326211) (lf 7010555469509138186272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3211577) (lf 1044938479991849016) (lf 1597579)) (node (lf 125906229436579) (lf 1144034161180262490) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1135006070466150452) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 124809335308356) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 918836583665713180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1144026463994642508) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 6124994650483552600078) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980732527781374738436) (lf 117656804573212) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 7896017206044386557996) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 1022395190134030348) (lf 14698602707) (lf 14698602707)) (node (lf 16443580601) (lf 990876590483390486) (lf 16443580601) (lf 16443580601))) (node (node (lf 15944730714125) (lf 1144013270325116980) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 8486340039101441851438) (lf 1515673) (lf 1515673)) (node (lf 9224362949183415074970) (lf 138003474497562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 999902482107449376) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3490115) (lf 120959568150598) (lf 188423)) (node (lf 15503532199) (lf 125351842578439) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 102261024522298) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 5903597691702104670220) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1215997189164187654) (lf 3408241) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103915460010125) (lf 112157702848540) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 125351037239380) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 990900779202691086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253527) (lf 139646432673799) (lf 1253527) (lf 1253527)) (node (lf 12550824083) (lf 7896125292435443646508) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 138003474382860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 990906277297782806) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966841505) (lf 1135009369605242938) (lf 14966841505) (lf 14966841505)) (node (lf 9224227824150620029082) (lf 1144009971320127534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070935) (lf 1022413883442593828) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 846773497975144484) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187975) (lf 3178833) (lf 1044956074325377112) (lf 1187975)) (node (lf 11342766245) (lf 918828887084204060) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 102262098362426) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 846764700271378444) (lf 614443) (lf 614443))) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (node (lf 91277957880799342247591950) (lf 1144031961552699420) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966988943) (lf 1035945568885276758) (lf 14966988943) (lf 14966988943)) (node (lf 2056437) (lf 7969714097152671875092) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 1035922481221517356) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025317) (lf 963864885774172204) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176150) (lf 1022401787740766228) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 14093884496544902529086) (lf 120958896783386) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581216882830) (lf 119855693643860) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8523341883) (lf 7527109350565335220276) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 138001327194160) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3359023) (lf 990899681972748336) (lf 548899)) (node (lf 29140078338083) (lf 1144031962022789206) (lf 29140078338083) (lf 29140078338083)) (node (lf 1441185969377509408) (lf 963869282746941492) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 130307497435301) (lf 124808529936464) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812062219) (lf 3440987) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 1144009971319816220) (lf 11611234467) (lf 11611234467)) (node (lf 5167996939) (lf 8486466156383682871372) (lf 5167996939) (lf 5167996939)) (node (lf 7584194637) (lf 1044938477039058956) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 95660598853639) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 6641611587432091074604) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396644407632368042000) (lf 1144039658134208608) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007221) (lf 120958896734228) (lf 2007221) (lf 2007221))) (node (node (lf 10404224881745549475850) (lf 98961684070407) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 104465954128022) (lf 7896017207143898185774) (lf 104465954128022) (lf 104465954128022)) (node (lf 12765696389844703002650) (lf 1022435872735952918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3514795) (lf 990888685782564896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 990906279579484216) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 126450683084805) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 9371981916323250487348) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95117487743115) (lf 3457381) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 102261024309276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531386436) (lf 1144026463994773580) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 846764700405596174) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 6442680327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959857203) (lf 810742498443296812) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022405085738827788) (lf 14698569875) (lf 14698569875)) (node (lf 1777849) (lf 7674566193072293806102) (lf 1777849) (lf 1777849))) (node (node (lf 1279039888305635340) (lf 963872583899070522) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957909034) (lf 918829987132964910) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16913244378) (lf 1022413883174158368) (lf 16913244378) (lf 16913244378)) (node (lf 3211535) (lf 7674728328156437577760) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3342661) (lf 120960776110168) (lf 1237127)) (node (lf 8486285992611741450374) (lf 126452763590758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504451858438) (lf 8043744288718243676218) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257833) (lf 6051198665889813790732) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 6936768500368374268044) (lf 6443139100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 139646433230932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488242360368) (lf 5903633724897170210836) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14429642899) (lf 837764097616855084) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 918828889500385324) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1022399588314824718) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756268) (lf 6493974574551758274586) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12819062927) (lf 112155823800327) (lf 12819062927) (lf 12819062927)) (node (lf 103916399665325) (lf 9371909855430677545006) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114587351) (lf 1022431475628900388) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 8560081973902582349860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3375445) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 94564442800156) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1035930176393625658) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 6493992581253686394892) (lf 2056429) (lf 2056429))) (node (node (lf 10805715087) (lf 3506557) (lf 10805715087) (lf 10805715087)) (node (lf 97318524510351) (lf 119854284357660) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966939791) (lf 9298185951520720978006) (lf 14966939791) (lf 14966939791)) (node (lf 2056419) (lf 846766899831537684) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 8486484153190006341676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 17114718399) (lf 990900780007997466) (lf 17114718399) (lf 17114718399))) (node (node (lf 53328528777233) (lf 7516880901) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564859) (lf 837768493180338228) (lf 1564859) (lf 1564859)) (node (lf 811075) (lf 1022431476434206768) (lf 811075) (lf 811075)) (node (lf 3178789) (lf 7674674293757002055728) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 990910677089189936) (lf 1335429)) (node (lf 55528894341157) (lf 119855827910746) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 9371909858729212428340) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 124809469460574) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3162463) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 963869282075574300) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 981896875395989580) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 990906276626694156) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 98965106622492) (lf 12013756563) (lf 12013756563)) (node (lf 7583703085) (lf 7895990184446622285868) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 139646433362016) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 990899680093700116) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 98962489376773) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 810743597954924590) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 1022407285701640218) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211529) (lf 7969822190140798730272) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3522875) (lf 8560289150480558047288) (lf 303109)) (node (lf 8412526040113556504708) (lf 8926396512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 8043699252721969889338) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 124809335406672) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918813498284261508) (lf 3424615) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059301) (lf 1135009369000722460) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 1035945568885194836) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 990883187016384526) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966248267908) (lf 126450682527751) (lf 98966248267908) (lf 98966248267908)) (node (lf 1482931) (lf 7896044227642150830124) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623812) (lf 1022418279878557708) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1040507) (lf 990882088041611286) (lf 1040507) (lf 1040507))) (node (node (lf 10805797007) (lf 102263641866298) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124557991190806554) (lf 918829989012013102) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1022425977802244128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 990906277968871456) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335877) (lf 3260743) (lf 1044957171957956702) (lf 335877)) (node (lf 3825541159) (lf 1144040757645852679) (lf 3825541159) (lf 3825541159)) (node (lf 15503777987) (lf 963872582355566650) (lf 15503777987) (lf 15503777987)) (node (lf 909421) (lf 8191020978444014092300) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 138546787287068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1144040757645852756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 5903651739295679725588) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 963864887183458348) (lf 1677910037) (lf 1677910037)) (node (lf 11363716796102272647188) (lf 94564443127852) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610110881991) (lf 1022413881966198798) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980484317) (lf 990883187821690906) (lf 16980484317) (lf 16980484317))) (node (node (lf 14966513807) (lf 112159112298572) (lf 14966513807) (lf 14966513807)) (node (lf 103916332548268) (lf 1026916379263762478) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332690018385) (lf 124807187578918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375389) (lf 120958896865316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253521) (lf 3490133) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 1144008871808172060) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 1144016568390123578) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 846773496364531724) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155279) (lf 126450683084828) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845455) (lf 1144031961552912470) (lf 16040845455) (lf 16040845455)) (node (lf 1859763) (lf 846773496901402644) (lf 1859763) (lf 1859763))) (node (node (lf 14563877013) (lf 95666437783598) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 1035922479141093420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1022431474555158548) (lf 53332287332425) (lf 53332287332425)) (node (lf 2081020) (lf 1044956070164627482) (lf 2081020) (lf 2081020))) (node (node (lf 10625756950164750401552) (lf 139646903238740) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325179) (lf 7896125296833490157620) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 138003474677808) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 855787295105073200) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 882808893406216248) (lf 1335431)) (node (lf 95119098552483) (lf 119855693824090) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 9371927873127721943092) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127207) (lf 1044959920871243838) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 1035926877187244060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794251) (lf 9371927886321861476428) (lf 1794251) (lf 1794251)) (node (lf 16980484325) (lf 6051198666989325418510) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801122323) (lf 112155286536199) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526737) (lf 783720900679024684) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1144039658134306916) (lf 6107603027) (lf 6107603027)) (node (lf 2007273) (lf 999920073488187412) (lf 2007273) (lf 2007273))) (node (node (lf 120409073868939) (lf 1035926879268028468) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 7896044228741662457902) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1022424877887946778) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 855787294031331360) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3473729) (lf 120959031279678) (lf 1351813)) (node (lf 10847144904496058220550) (lf 139646903238752) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 918836586081779770) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 1022439175700070488) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3391851) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 981896874993221660) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1035947767908483156) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 990893082621181966) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252047977019793414) (lf 9060614172) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1532083) (lf 8486340038001930223660) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1022425976460066828) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 7674674279463350894614) (lf 2089211) (lf 2089211))) (node (node (lf 12819112087) (lf 102262098051077) (lf 12819112087) (lf 12819112087)) (node (lf 103916399648939) (lf 95663954755630) (lf 103916399648939) (lf 103916399648939)) (node (lf 1576312652513886294) (lf 138003474546720) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3277077) (lf 999920074293493792) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335897) (lf 3391821) (lf 990910679236673616) (lf 335897)) (node (lf 7046766629) (lf 139647037456496) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 981886980865081402) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 6493947545257412608012) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 3449251) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 1026938369496236060) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988999) (lf 8486484176279750525014) (lf 14966988999) (lf 14966988999)) (node (lf 811091) (lf 6051252713483388846100) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 1026915279751708677) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995733) (lf 1144008871808499756) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976631447) (lf 1022431474152505358) (lf 122609976631447) (lf 122609976631447)) (node (lf 9335178535360133824700) (lf 846777895350632474) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999887088542466190) (lf 1144026463994478597) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1135011022429913260) (lf 9371972905825460846638) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457315920) (lf 124809335062566) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490077) (lf 6789194543922755797030) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3490135) (lf 1646745) (lf 1646745)) (node (lf 3154485291) (lf 95663149137948) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1026932871938080844) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 846777894411108364) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 1035953265466703900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 119854284406874) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8389566565) (lf 8191147083631627206676) (lf 8389566565) (lf 8389566565))) (node (node (lf 7969822190145161576596) (lf 1035923580733145134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308711) (lf 1026915280557473836) (lf 12819308711) (lf 12819308711)) (node (lf 12691792317210438467608) (lf 1044959918052671508) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227907) (lf 8191093047033168429088) (lf 3227907) (lf 3227907))) (node (node (lf 87650737709102135901454371) (lf 117656670437462) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325167) (lf 9371864822732938641460) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 972880885416919088) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p39032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e644588f510b943de144831105c943d644590f391ea2392878c8cd102543be40988cd11f51e6e461879aa1db0d0c37d8115071d43ae028862b05ea093a1bcc03f04ce080411a436f86de1bb41bc50e981f607e205ac03b058202d2873c7bb21cb238c3f250e38a4e168a870c10f021a1bea02bc05b00ae022405350df86720f1286ec337071d436e01e870f026d3e762a886fa9f073e747c182651f253e7613082631f39436608c859f0a61435e01e8175010543561008232a1a71c3c1b950c580a20a34147824ea16709a413382d0a16311d423b84cca1571d0c1488686a1431ae484fc4950d0d426601d82cb098a02e2097c10b025d425e0858175025d425614686a909321a1a2aec55d0df5424e029847b01054246160832aa11b1cfc37d507f858e41ca83dd073016e1aa41685073807602d23f8c8e30fe10006005800500020194224879510a323844284d078b1e164436a874f8cb21d3a679c29105ae0b441e5809301ee02da40bc217102d32ae2428082960b235446f883090c3042409a481788621c1405285eb0c0a22b43c5880710c2205c33384b294a701dc2c347818a3a15c42a545118a22341c5828d2314a61e025f0c6c10a05294e1f183ef07f231bc5f0907319e6171c29381530ada0a245298a4f218611546559079832a06640174cab8bf20d0465550738d6e07c439b87190b761d9c83f88f299571d0439b85c70a4e1bec8468181076632ac837c8f5105940e685e85de9f5b23d444e4d218f1223da669c15303cd32ae39b88e521621c2c6904a518df216a2438d06f0b511e062888d071a461e0441d8793105a23cc2e58871212e41ec5288c6e90e31cdc0c0819b18de0f9c86283b10cc21b743b347818f021dda417c455005d1e062888d070e821e04691849f20e616ec67985270b6a2c1483c8c6f212e06041f381f10e6e293c2d58cd3195620bc7cf81b50ace15b40bd858308aa07e421e80f501fa40e474284ad207520be84a882d0f261f5c0d681af0246029484947819a462c142888d0720f231bc84b818103e20f9c206830b0e6e42443c08d2117c221c484c9095105e1e2447b85cb0ed63eb435681b7060942667cf81bb2081425e69183e70a22341c3bb85cb212d41fe3c9889d20fd425e83d90410eb6416a83dc74120f541fe2f0857119a541ee2dd908d19e521c669185111a0e1ddc342867f0cf621c283cc741033641fa288cb051a4641ec3c9883b11ca14440c0818918de1d0c83c907f867e0f3414b8be107d21d0c616833f170a0a441e650798e861cdc1f183f317c20cfc6168b8505220f2c1e990ab1a4130b6186907e94a30fbc39b833f0e860f3414b907917c114466918b0520f61e4c44e883b0fae30b42888c6e949b0a3406a830490d31cdc41788350f121e3c47b88930eca197c2c848178d3a42823c0c73707d6425a288c5b90e6e293452881f107ce178c2f081ad035e1034205846f02c6039413080650f321e0440b88690a220c7484bc6b705121dac83ed0a70765144607280a50a2130b66918b0520f61e4c4728c2d21663482616cd23160a41ec3c987d703e20cfc83e83d1035a427c61650818bd61c1c34b9098a0fb16e439b907d212e23dc3c4888d210143460918538a0f716e4479888b0e6e294c669851f0b1a163c32f818103121d943b58c6f0e320f8c3a1833f19e60f340a9839505360a5c83d50cf86720dda866c1e105ee077a865c5710bbd18462f98610a1931f2446d87b0a18f1d0424c85a6a18b1cdc1d783b30dba06043b485b50b7216ec6838cf321871d0484650c191fe1034420c791108142fe19f86faa17b420c44e50978e6e41e484b50bb8e9a196c1d750b9887600ba85bc7410a4e170c24f85a0a16b1d0429385c3093e16a2859c73721631d2c3808cd2a15f1c0c34d8748a15b1d0c19f83c4a1571d2c3a687030d3630b41e78b84a1531d6c3bb50a38e6e42a2848c73721461e4c4729091105e1e2447b90a98ed21dac36986570e9142461d886d72121429e47b90a591d220ba851c737105a23cc1d886dd0ed1428605282aea13f048c669509d865e0eba84dc33f052e0f1284cc2170c09425e1f68be0a12b0ecc1d88283065e424e5c283d5185942461d9865b0e91423e39b888b111a1e4c3c488e511ee1d1c32b8764a0fb1d0c83e83c4a11b127c29385a8917f23a445f508b8e72147c2c65089883611d43868440a10f0c3435b83e908121d9c842c83b210723d4479507d8e860f1c0c0873920fa42062c7851f19a541f614b8be1053619ec3a1888d0f1223dc83c907d1a4541fe0f8840ca0fb294c3b981cd072a41ee1c7826b049d41e635b83e90ed521c639e887118de0a5c34387570eb2066c83a5077814a399a83ac5a70df20f2a68dc0a5035d21c639b8d1114a6293c1f38d1b0f1220bc43890751955346e1f387371a221cf447b8d1b20e61da438c8cf30a4e170c2d050738b6a16ec2d0852719e5346e527873d0eb61d5c2d58687160a346c6554871894e293c39e88710eb61d5c3438b051a370a3414c8b85017602941fc8e8490e321c44178a53149e1cf4839869f0d4e346c5c2828307660ebc0c086d70dc6169c2938cd319e615c42188536a0e71cf483950758e7a1a942d590738d0e09f414a829907660604838c5a720df14b4297802ea0db17d435d824d0c6d41ae03b807d0655) (ReplayFast.packedGroup 6 0x18623afc73d0ebd007e01f801ea3171d048c5514b80a2452a844c04121111de63bc8010a48b11742fb84210df5490e37d811b1c39490633f829d05361bec91fc5290a5600ba70ec67f247d35ce70e8e1b1ae647560b1803923a948fe33e809f2259471e8e3838ca47b1ad4312523b8d2e085c1545239867e0fbc8b152378bf219fc11a82d2a44b0e9c91252278296489a91acfb10bfe3df2919ce911e2a06a47d552318942034404f522f82f607e2916c47908fe1092915c1a30352398a914c49509fd489e2c2856aa44b0e940414f9b9e3e06a474d4f7f9efe3bac1a78f9a803f01ac00f8234a44710c47b6cf171eda069c7495221874e051c1c75205906e210c902521f851243ce1f586b7105b1cd487947938f2620b290ec6ff0d261d2639a8748a437207c404c8cd101148660d38d94a42f35c46e4834f1bf5461e01e803f0e1e433a407d187101d48567a78ee1034e3992842d08508151d2e39a874aa13b0a2484e521385661a1a908c5210b7a163a879c74911e743cc479520f87d20f9c4b9520d8b7a1d92730ce611cce069c7a84e61834606a4730520b908210228eac53523a948262a986faa40f08ec18051ff842e47fa902c8ff22b1480e40182a8a4030d4c457c8af119a207a8ffc7070bd61a5c186827f0c060aa48fec8ad11be201a8f9c70f23e5479618691e4a3f71cec14483af05d247e68788832a3ef0f6c16b4b05960a1b928f9c03d007e0cdc8f951f591ea203a8f9c3a306e947c610b8dc8a3df094c6f051d3a3a601928f6c06523a602b28f5c29707da0c228f4c06f00e60c82777c03d007e048c1f08eeea3cf41bc41d51e584fe0b9287cd0f9095d478e19f838ca3c32334457477b808a1dea311c6b50c451e6646d879900c946ee03291bb0431477e37f86930bd60dd410686030e92477645688df11d5476e178824ea3b3155c2ad81e4a3af22043e2c8e10f89470e0bc91c291a723a446986e4a39707dc8e587c8a3ab475409388830f77238c3dd51d588d616028e9d1c90f2d4396081813c8f4743943d151d1809e01441ca51cf8e0e235646f88d50dc947363f187ad91c21eb28e5c8db0fcd472647187a2a38f07641c851c582a60e428e1c0fb010547060278051072146fe07e808299bb16e466e4a1b943628640414a2d945228b404151bd80ca086c8ddc7f10f2d46e602683088fe7236c3f951b781e6020a8dad085081146ce0be808291271c642de85210b1e224c453883511fa0ecc330876ca0fb1adc38c907ca3630a0c1d951af82b605a42a6474fa1161c043a751ad84b608628d5c1f11f4946a634d874ca34f0d1c1a2913ea34b20dc42188949f5b178c445cfad11151dae39c85b90ed521f646f887ca34703fc04151a1908620da45cc8cd1171467e18682e88ed70f9c3b548f391e620b43b3c7370ece1b741d7519da0de23928cdc6cb06160c028ccc5210b6e16328cbc0ff0a324656040832aa32722742f151918dee1a1a8c7c6912229463638b86b50ec9462e33e86f50b4d44be452912ea31318ec365518791ea20ea8c2c30d081941d624a84cca0e31d0c83883cb20ea0d141a391448fa323843e8479b8f360192838c7430d0a0a6c14e90709057226c41551838a4215328c0c14701051e4e3c98802911b22343b25143834a0ab2460c6b10ec919a6460866891cf1d0c37c8345068e450c2d447898f12239a87fc33f221d223639c88f311ee1e4c3c488e5111a43fc32c874ca2ff06048b4517d852e1a1a8bdd13f0d0d45e606a84fea2bb457443e517791ea222a897c7390b22163c32f912e94a31d0c0cf84a514a245ca8bac7370ed545ce3a1829d033e0f2a8b8c45b20d945be2068d0791ce23a441e48a58e6a23cc47b87930f1223944468d068f1f1e3c452509b8e86426a8b6c29d032e44ae1f7912aa2d715c42a651698e860cfc1f783c6a2a31a6c8a88764a29f054c0f043278e86453a191c32700f20c8a8b3c74307e21dca8b2c743033644a28b1c1530729458634c8746a2bf054c2b5515d91be23e28adc4a1093a00ba3a3c7370e8e44348acc7370e2e1ad43b346278bda189a8abc5f50d72116c31b5155892a446a8a9c6990ea31c043a85151a21a1d328a7c19b10e1453613682670c25452e2fa85f9049d22f63c988bd0cd145263c78892a28f23a44465145894a450e251802ea2830a44880c743067e440289fc49b092e00ba89ec7651a433484446513b813a108c08c802ea2730f4c35382d0a26f0bc41945135862e1b2a899c63b0c4944c645b88f8a25f1b6c3b2512d8bee17e4017512b8e860cfc1e651298a4e171c2d44863919a218a893c50509fd4496365912391ce23a4463477b8ef61eb40605121a106231288fc69110261b2c88ec80f11ea231288dc6a92155446635891178e6e1d9a88ac3170d99444e2f987110d3e184a888c0d5052e0fcc182510f82a60e3a886d0f311e5205637c856c8f231e4440a51078e6e441a45bc8df116d22fe14482e4902709fc18782e48f1b22fc334478b8bda1ab433c876711e623e447d87930f161e3446288b71026189c17282eb088e196c05f84fb22171414366510981ee0ca2883c27f07d20c34882c76d21de0b92881c66911222334460510187de0f1283ec73905120fac0c4907d0ed943fe39c858d0daa1d2a87ec5270b8e054c2b647658e6e1d9287dc58d0962)) (q (ReplayFast.packedGroup 6 0x4bce35c845b0c614bc60918b0aa5df085c3838602a5db1adc8ba52eb866e434a974c71f0c614b9e35b80bf05d14b96380874aa5c70d0412752e1866e0e8c1b852df851a0b5296ec28d06094b6e38a86faa5b30a3434352d78a0a134296ac21706a54b4e28f858ea5a31afc1fa8772a59f10c430252cd845e0dda965c3c10df545768ae9182a4a31c5492852c9a4820f2a963c49525031ae494052c58e2a1842961c6630b194b06048802e9127062444952bf8e061d2295ec69b05514aee1178612a5730a741e452b78c7218ca95ac22f0c314ace381874aa5631fac47252af8f321ec28b5c51d22d54ab634282d4a55703d426852a9984a2f6446c8c66a54f01ec21f52a588ae00ba951c0770a314a8619c837285930b24343529f8f761e5294ec22f25371a8c30c52998d42110294bc32f07694a563608686a5271c642b88769252342f42f0528f85220f12946c3390df54a2e8a488fd0ed14a2637f8748a50f0a4486f5285812a41ca941c22305a149ce28f9272a503116c27c527f8d721bac22d86310e4a159293bc7010e3215c493b85e0a4fb107c21e508fa11e163432c865f24f71d248868764a4f31c2446a52738e021d3c847858d11ee49ca93bc89f113a1e2484187490cae1d9293ad0830b1a49ce32f8764a4e345242c7526fa21a1d22936c6bb0c6149ae1028230a4d3048c29e874910ee23ba8ced19d0761499e2188537095e49964318874a4c7451c2c65261886620e4032525f91a623da908c69f242145462189150a4bb09e432a525b8f2e200411e525984b21e6292bc2970789495619783b0a4a7438409951058d2a44128a8d151217549461178370a49f23dc8a390baa49b1a6c3a4474fa28e1e243a7524b886215c428e87050a6d48f609e92378f8a1e1a908c7110c2147b624688ba9117222c2f051df8c02476e29b91c390ee22c28d8c6990e9146b687a874aa35312342c6423984de08e28ccc2770ca9454629b8873111d447e0778082a20f149c2d051058862180287dc289076d152e43e854a89f719e427d50e58836117286cc7790f0d42ee246908a8f171cdc3c5509d806647b239ac73523bd3bbe1a48eeea1231cdc88250878e7243ea83dc73522a133ce3a18cf291eb1cd485d48e98be648da449c73b11251d3e39a874e91c70c3c88f48718e8221c2470c03b20f5237e39b908691bb1adc88348db8bda48f246cc73b2139235e02390e48c4717b431148d180a2476a466c2752385232e39b921091871cec8d848bb8e724662456c037235922ae39a91a890271acc40948a78aa2436244dc0f721210ece39d83b28c0317ac3004125806a049210dc0370435087601b821c843300dc10c4435807210d2219c039086510de01c8436815700cc05540a78066029a054c033015102b601980ac827b011c09e4141808e050209fc047027d04ee023813a825300d409440c3808a030a060c0450181031e02280c6818b0114062423f809208fa11ec049047904ae01a812a887300e421c424180920902093c035024d112e025844a889b012c226444980961122227c04b089d1da639b87688c4b17b4312480591d220123ecc8e90fb1217e474885e90d723a445547eb91ea1faa3cfc8f50f3d1e7647a879c8f07230c3c1484d918621323fac8c30fe91e9e46187a68f67230c3d94857918621aa42ac8c310ad1dfe46d877e8fff236c3ff47c991b61f223dec8db0f79210e46d88549047210c411480d908620323f0c8430fc11066453841890ff229c43f4877914e21da432c8a710c91f7e45387de8cd323343344897919a232a0ffc8df03fd207646f881c90e7237c439484f91be22b241cc839109d222641c888890db20e4436485b9072216a38ec89b0e39212e44d88ba9033226c40c4801913620023fbc89b0fed1df6471877c908f238c425477991c21de2422c8e1112d1fee47087fa8e3b237438e46e591b21b923f6c8d70dc91fae46886e48833211c20c479f908a10620ffc7ed03fd1e763f581fe80cb1e7c03247978f3a01923cac79700c91e1e3ca806480231e1c00847838f0600423c2c78500211dfe3bf80108efb1df4008524988621a5438284b301420b5c1068604906f20dc42188ff0ed944ce35785ed22650ebe39d83ae876f1cec1db43b18e760ec21dac73b07691d3639a874c8edb1cdc3b645918e7216422cac7390b29163639c858c8b1f1ce42c745938e72164a301c5eb0c0518162f58604902f1a7440b522d8bee48b2875c26921d502d607b80b4a29b17cc8a65139852244e2888c6c1222144a63a09128a1c71d0487150df8e86437a86ac26721a9425e01e9096825f00f4097509981f24262923c09320fd093e028824e88bb014c22e47738e7e1dca119c03f046516963a085a48b471d042d143cd8e860f322d4c7410b5116863a085a08b4f1d042d340bb807602ea05bc03b016d082e2fc820a884b17dc2124135807a04d2098c03d026118de2fa863690c300f443040b9807602e205ec03b017904ce01e8132826f00f409b46138be6184a30bc5f30c2d18d62fa86348c6717d431946318bea18c2118c03f046108e601f8238846b00fc11a4237807e08da21fc041087d10f6020843c88870104221444180821102222c04108890f163a183c4878f1d0c1e343c98e860f221e5c743079542be39a90ae8c2b17cc30a46198be6) (q (ReplayFast.packedGroup 6 0x1e6c2c685390b1e1f543338493023e0d2c1d7818ea18723dc852870b150a1cf448689110b6a16ec2dc8a811506149c8618181032a066c0cc912d14f61bec19683b0a88329e447e878f11f221cc54292b50bbe142453e85ab1506147c29c811d25ed50f647e878f11ee451c47c887311f6225c3588737150a4ad4487890b287e2a0c2dc851f287a17842ef858d0a7207cc0fa850b0cb2198c2498491023e1b2c46a831906624362a1fc8fd0f1e23dc8528a850b5629f428485df0b6a16ec54090c30302066c92a8a7aa87b23fc42088fd0f1e16e42ef86c7081150ee0cd9168a873445c33083aea86f0c5c1545435823214c289ac691226950ce10682170c262a1aa18c8bd100550be8f08890a85b1804257942b90ca22c2a13c6b107ce4dea95ad2b51509508e1f3828326ed50863258732a56b508c95a8775151d50768f38408a8370ff43b952b5a56a2a1c3828a7ea56b4ad4a0d8a78a56b5084546869f256a1bf4a0e88fb284e225c530822f0c2618e454594298d621a3c28486c8a84f23ec44b92b50d3a2a2c18b86b10a121b32a12c283075d508e54694218e0229fa95ad2b511ee50763698a8b0d621d9488b85b50b7616e41f38a81150629ec0cd90c2a8371c2453f52b594fe42948a38a7d0da61b5437e87010e0a1c245468a8714f21a94a0d85ab150616e4a0e858d256a184432c865f14c22a2c31c876511f6225c89a541b8dfa1d7ca0d83d107aa29eca0fc28314c1507653e8701151a1a943848a79100a42948a386d50b72163433386590cbe506c2638a7d0e022a34352870914f21c1454386d30dfa1d6c3b28a8b11f6225ca0e8a61062e1b2c31c8613041a0aa2a0ec22f0c260b6431c830b0d95506e36b86fd0ebe0f4453d83e7075d5036a0688faa8330ce4867941786e205d40985415845e1a8c168486b90d6231aa09d083222d504640688cea81f1a8426684d50c2203e432986510105503644b86caa8171a343a6540987464372a03d1210ec950160bb8586a5771a8c95d54038a223442a00c51901e6140a9ffc113022a4ff639286fa828b00a4011814526954fee87093e8a7f30b8c11e53f7a14211729fac11502261bea9f9c4950d824f1a3dbc44910b61eda9f8c6bb06014fbe9f28786a7db14d4081812889af19ac33c84d0899f135c33884ce8997132c25d8686a7d70d1414d83caa78b118420a8127278a10ca9f4c17302614f9e07487e703ed427e220843d0d42427a9f2c7c502754f8e01980e50f0d4f86339868509a54f7e0148025034216ac1ef53dd835202b29edc4850a314f660d48126a7af1c5430c481990b61f3a280c535082a10ca27dc4fb0a010c763cb881906394f5607f8518a7a7130c28c53d1810201f42c3530f80fa4c3a9e7c13b001a08f29c9c08f27264d6a9e6c17903f14f2e03d81f8a79319ac33c84d2a78f1aa496c53c590721f0a9e1c08f0ef54f060848130a77f03ec194807d03f14ef607a922ea7774ccc098870f21c144963469124a773119c3cc53b78d1a4afa9dac337071920560a9881522c54ece35d824d0c654ec644b883ea75f19c434282d0a75b1a9c389875e898b12dc2628686a757058c08193a98a8e04f29d3c11701260f040d053a5822e1bea9d1c3370df54e86102823486db09cc01490e106da4e7e30582348f53018402e806304321fdc3e087a9273b049400480a6a73714fc2c35399821604c29cbc60d08814e5625e843ca7271ebc05548998f6622629c8c093016d4e3e3e288d6a71b1ee43fd823ea717106c872864b08814e2604380c101521ebe8e487aea63f049498f813ca70f0d0c0175385a39202a29c1c08701854d669ac87b0a703041c0c8813d0f921f4a3b3d08320de1d9a9bfc83d107642948418766a6fb1bdc1c8537b8e764de4334883311f61d9a9bcc6d90dc24dde88b9375a14e0eba9b9c09526e303e405b536f893e172c2d4482fa47e4d2c2b2814f105d4db61378234a24b44943a4536ba2b64c729b4c27104654d9e0ac935b020e1ec43e4813ca6cb14c437d50518b722f22824d0512092176c7d153638b7616f467d4b05960a23629b0c6dd075d4d7e083813aa6bb037406d8f8aa6b7023c0604ead81d2037c756500d88de11a480653598f9204ea9abc46f1c754d560fe823e8c931e5c4258648a6a707c458153518a421474662480f901e10229a7cf8f202e1774809534d82463bda9a5d23f0acd49a63819268a6931c5c8ac91310c454d1e37c8566a68b0a2417450e588ea43929a1c1fd04314d0615f8232a67f1d4c3888441099933766788cdd19c94cf68ba933ba17a178a8c8c743052e1b048c883caa673111c2a753378e860ce438783cb0cfe1bea99ac1b30fc221e285fc743217d4cce0bb8136a6630a441e4532f8dda0f2a996c0a50365083e198820f06ad4cae19f930ca65315c409193278a3a14e288fd11f06094c9607a80bca6471ae4990c24b0c6d4c7e3dd87c6a63b1ae4343531b8d6e1db21aac81d06a94c660918354a62f0cfc1c7531584be1e6a989c70124994b3e34a92cea6232ad44618a74a61f01dc194530d87da0a5c1e6530b891a12ca984c1230a794c1e8eb857ca60b1adc5ec5303a2ee1f5a980cc251a1a085c5bc52ff9142178297ed24107894bee1268394a5f31b6c32f858ca5ef0e8c97550a391fa23bc85152f580ee04c2848c6b72121) (ReplayFast.packedGroup 6 0xc22a60c6c72981155e23c85569c7f38e46dd8dc10bae36e271cce3f1c6a176471c4e3f8bba176c71f54f79af217746bb54f58f361fa40fb54f39b6a068c6cf54f1834604148ea54ef9c6e1b1c6fa54ed837206d41c754eb82e604daa74c3b1035a1f7c41a54e7821604d23d1c7a303ed50362f985f515422a7c54e8aa5080e100c35791590d165032a72c47d298552562f985f92929538e837881aa9c317fc6da54df8be653761bc937ca9b7056409e54d9909a1f2a6c5c04b008e362aa6bc16f29ab1bd42b484df0acd534e06684fea9a315649be54cf9b7a533671b85dd1c79527e37b949ea99717cc2fc82730469477e34a843123bd532628484311c45531e6da85351b7553162db85210b1d16063ad8580a98717cc2fb84409097212c3cb45578bea17dc2ab845ca9830b7c18e54bf872e102248bc913122e020a486c90d1222020aa5ec4bd08fa10fa8e0c6f72381522e01e948aa97707e403e816d29731bdc2fa85f9071e0e441fc824ea96f37546bf834f1c0d52ce037807103f152c60f88dbc8b0316041ea94b100de01c40fc80750bea17cc0398655296552b61f394aca96752cc72254b18d4e16041ea863d1b7a52cc722872b296238f424285dd1c6d52ce6de81f10be617dc31c948d29661cbc71e85dd1c6e523ca5a8d7b0a6a389c23e8440a96b05d409b548f8be617d4a478ad4a9671ba439994a11c064ccc15e8d7b069e374aa58c5f30bea1cb48cc94a0a95f019441c8438a95b1ac48ba88fb11ee225c85286cd0cb61a2c5589491865e0ebaa47cad30c762b42a46c5f30bea2a8454f863b15395176a488a94a40b11f407c84bf0a31342e47b90a5076128ae2f985f500da01ac32a45e987d6481446c458187a60f54353948d0eb617a42c0463d8c7a51722f4c5f30bea01d40398655145516062c085f30bea17a4a56945d1b7a523c1858d0b15ee2bd45578af90e2e1ad41f3868b281a445a685c6e91a161ccca438137290735140d48d7aa8bb1ba4a41945ca95b160416094a10dd203d4a2ed45d03f252aea438732a95306f41c754a784da4df2519ce07080e37e22f4c5f50dd218e42f4873307ce28cc517945d1a160b04a5054a58be617dca51c47f088152866de948f9c06101c6fa545da90648ba685cdbd1a8a06a40d28d7b28ba3692517caf70c762be22c0c72d0e5e18f472285e907ce1602515c5f30bea28c45148a370c76391231ed48f02f201bc0fc45e98be617d46328c630c76319a2c0cdbd146628ac2f485f5145e28d46338c2515f23444197870703d607b435a863d0c7e1602519c67d0dea17cc2fa8c6318422bd4685915911ee429492a81810312169c67d4a2f8d6217a42fa863b0c8619146328a2f18462bdc197870703d607b42c0c79b110a38f439b857f0b021c6428e925f222d28ae2f985f5145628cc31d8a38a7a703e49e9549d82fa020c13a949ca93f05441c8549d84e20b4aa4dc6f70bea17e403e817d049e0e42a4cc199032a44b2a4bc6750cfa01340298502a92b09c411a54938a6a3012a48cdb11b560d3c6b4548fa9064f32a46d48d0eea2bf2a46c77507aa17cc2fa8c291a26343c3ad8d170c763914a438137199e048c6bd548b82165226049912ca90f17cc2fa948580fe01f432a548380f203ec07a88e8a90301e40fc547f8246333aa3ec89523420ec2a3dc18924a951e6388875ea8ef1af42ea8772a8eb479c20652bb8e2a4aeaa39c5bd0b723142a38cc4f0b76316a983d307027951be3358673060951b61bc946328d71a8c308546988361102a33c49f09fd51962b086faa8c70804118546181ee41ca1a2c34505360f12a2fc61904e61842a2ec177025d4ba697486faa8b703dc07f84d0a8b31c8c37d52ab81fa4aaaa2bc04f009a079aa2ac19b11ce066ca2983cc91cf1be447354538d0a0a6c14e8870a8a303ec917542d886250b2a27c4990b41513619f832685630ac4545544ba5ca29faa24c7730cf6066c1e642b185622a3ca22c6bd0baa459aa21c789276d50ce9269123226949be35e8772a41b17143b9516591da225c36448e78b52129447342b185622a12845c52d0a5e066c1e6829b053a00ba528d26f222d159622d85648cc71c64906459f8b3e41c2193d16503361a141e642b18d62511415887170e322a24540832706971d843bb4327867e17d448689110e861c2ca2490bf24822a0ca21914911fa45d41f183cd032e48e4125923e85631ac4a22876511ee1e24a058a8d0e16451c47d88971012218c486891105620d2c53e85090d1e1b34185831714c21a9c14882d5014212c4244848d1506172c0cd8a5127d60c9a1a5c6b1288a1d9447d8809112e23dc8a3878928162a3438582b111f21cdc95a890d12221d0c352875f14fe16ac541851f0b1a163c331818111aa0cb41e383e3069615c49648a8085630f4c1e88a6114f20c5c34891350d9a18e4282850914fa1a9424a943305520ac433380a109a616ac541908b14fd51162dd94451501512629385f5288f1c2c85f5443921a24443a1851b0df246a49208a7d0d4a510aa22c5b9150650fe293943ea14317d485054438bea1634244931ca883468447f9116a87f066c9b7543d849e0e328afc63b0d5e44d2861c5d122bd0d2e47e878f11ee42948a388f910e62a1495a890f1216430c2f085df288207cc0fa850b287e50f454183990a3e)))) (q (q (ReplayFast.packedGroup 6 0x4f76082834f02494e5615380aaa3df182c1bc50e7900208fa706c1770261294e03d8a52843b094c0fe821c9b3b09e41388612800721543cd8003089135ce0fb90e7024d32ae07f8caa8fa300e4235879a8c7b11f49ca4581811e030a1b4c3692969064635385f90bea1bdc33f85810322008c6b98d9d0fa204246eb83650c7a0b54706839099e7100c704463d8fa21a9c2c08191004635cc6ce867f1bae0d94679863c9baf0b4416b80f7016d1f4635385810322008c6b98d9d0dd21bdc3e8872f06e5367633f85f30bf2551c05b807901ee08d416847d18d4e16046ce81911ae6008c35386e90b0219fc2f985f5016e01ec03c80f70caa1f441684d9da5ee551a6b9c1910c7a1a9c37485810eea1d7ca0b8d731b3a1cb439795431bad42ce2a38d929baf19fc16b84c70986375c2f985f51c3254745174dd78be6375c70c8e0b1ae2048c6e4951d0bfe331a6ebc6e90dee0ddc2f990b31afe53dc6b58d750bfe30826cec1110cfe1bdc2fa85f90dd20dccaa384c70986367416892171c1a375c3958d712167382c708951d2925375e1508dd69c1b42cc468838e9b3b1bdc374837329bd35ce0808023003a1bd433f86f70be617e43749513023635cc16a82d1098e54dcaa18d9d046a532c040807d0e66527c2c34d73aa26129c33f953105425034396872f02de09d4a9c8d73098612f407f82d72a8e020ca9b834908be38647068d6d1a52012412c80e121393836a9c81250f7e1e9c70680e127b9383669e95411a8535cea06872f0e5a544c37b85f30bea1ba41508d7306920ddc15f8e0d2a7253fca7b81250f7e1e9ca978d410bba350a6b9c72f0e5a544c37b867f0796551c1c084c723de35cca4694d6a81b544c37b86e906e6551c26384c323de523454d940d1c0e1caca8e54178d4e1ba42c0875f0322007431e867f2a6219f437b85f30bee5274a64872f29464ccc0bb83710452505c261848305aa516c04154178dee1ba499983710cfa505aa64c6e90e6652b61d194b4a93b19f437b85f30bea1ba43969487026e0dc41148655090a1204a0bc4d119e70afca9541918c7a1a9c37485810ebe06442d58cf3282e04c4a439550a82f1a9c2c086e90ebe18f40c885ab19e64bdc33f95310be6551c00f80b1225938365178e1899e719fca9886750dee1ba416882d701ee131c058912d00da01ac02880692a4e0ca4098837719e60fcc0d04cf381ee544c8f78916832317cc2fb844303211f46aa18732832318f435386e90b021dd433f95310ebe19f437a953f299253446798191292a551c39994890b52155c70641918dd2532467995510b1219fca9886f70be617d41a483732a9e38643978053293a44b404281910b32522471c9501145d0646a9c85f30bea544c51794ff29ee041409287b90fa20642679c67f2a6219f437a86f70dd20b4416b8cf3061652242d485b5295a505c09a54ad8dee17cc2fa86e906ee544caa48e19145e382caa58b0116062ac456185092959552e2ff8dc8aa9317ccaa454c98cfe54c437b85f30bea1ba4396948702620dcca65954705a2485ca4491992a2612145498aa115362a54a648a9ca9a3111c33f95310cfa1bd42f985f90dd2552caa8954f06925254aa3823506f21ccca44808100fa16a4a688586aaa304d4098836502ee1ccaaa7ce192a9e544c97b948caa9f19fca9886750cfa1bdc2f985f50dd21664a4482d52a02551c51783730e5e38e49ea806d0a06553604c912caa9719fc16882d701ee4e4437a936eaa9352345498a95153a10c47154a2f945e2bd2a7fcda30bba36829a4cafd15ea2bdc5179348a91353fca4455478cfe551aa9fc6a70dd216042d6875eaa4f01340338309065135ce5f78c2907ce35ca8f7c2bf0cfe54c437a86f7242e1cb4a938051070647baa93c2bf0cfe54c415086f70dea375c9e9806d225a053408d550b81b6357a6cec6f70dd20dcc1cb872d1b3918f635386e90b0219fc37b953f0c7a542ca9383728c7b19fca98863caa8f0b5c9b682d4aa8b1b1c6dc554387465252aa0c535291d54fe2c08db2aa7b05ac6c0553b9ad2058c6dd551582ae040c09d4e1d8dee0e548e8814d1c39541637b81c3037a0e528f7c11b225946f6a8a8e2b08d238ea6e2cdc523de37526ebd5051c3237246b88e0b1bae383c6e2951502be17fc02481fd01d246f2a9cc16702be35e2a9bc67f2a621bd437b85f30dd201441bc912d06e60e0c08d4d9daa0a38646f28dfb1b3a35c4705826301ce52540af810508da0d2409287bf0f3601240238dd70706361aa9ac79b0f7e049aa99cd9d034a34e2a98c03f00760b5aa97c0e12a5b0224053552b9bf6101c6f2536d8be617e49b6552982620dca9e5c07f27954f061b9838f02d705ac9e05527aa4205cc87482d4aa4b05cc0fc5523838a0c22a90c17301ea07e2a8fc14d2259547670785dd1c21546e26180b6aa3317cc2fb95069b8b097c12c8dc4aa2f00e401b8dcaaa2b11c42368e22a37707f48dd55139ae2068c6ce551182ea4e62a87c4ad2139543607080e91a814e763dd939caa1705e40fc80fb01ea0b52a84c0230261541e2638442aa0b00d401c8d74aa0703c417b8328aa0334e40d48d70a9ff006c03380b6a9fb0d94a4a54d79c761774720549d80a619fc2fa85f708ee11749e982d705aa00fc13880ff293a535c04154fb809201146aa54f987f2) (q (ReplayFast.packedGroup 6 0x6f405b8eb9094e4b6a0a1cef7006a015c011801d05fa3ce40888f590872050c7c2816d1ae647bc1b681a71cee4004a6480f5037a02dc261958908f63ae42538ffd1ff23fec96dc0df24c147be0158de51bce4e5c8f78ff886db3bdc17e8f391ae619440a18f8502da10e402b81010046007400a836d2a6a3fe406b8083212612147fd8ffd278a039425395749ae737946f381612ae63fb2328c02b009601247fd8fe102a211ec316845c828700ac32882fd1e72007400a92db1ae63ff42428143010535ce17e8f3902223d6477b8d732b323ffa6b9c0e90346057c0808d72a5b73bdc17e8f3902223d640d1815f0872040406b92db1ffa56647ff8d738a6a17746b9559985fa4f6679c8de51bce4ffa96dc0d702223d640d1815f00ae04046f28de701e63ae4022953523df14d49ff8ffe88730bf479c845f23de3fec1b68ff908d63ffc0b8842b8ab6161a17ecef705fa3fec1b68ff9087211a47fe959f02ae11ac7ff810108d23ff423d86071f0a182c3e587b30f8e017401180291bca379c2158e7721321364270935b0d0e3d6415c8119022e08c496d82328857021c0d4805d23921eec054842b27b1181e0bd80fd2aa510e617e8ffb1dee055c023803500ae10e4acc8606ab071e1c3e2860a8c0f055c023803500ae0054849860b0f96181c3cd460b820204ea303c17b1f0a03a406d95a088730bf47fd836d1ff23bdc0148fff2b06182c118959b0c0e17ec29a847b02ae011c01a80570202008c0158de51bce567421c8849108e1f143ca95a3057202dc9fb95a58a7e04f2ad1ce7701ca0364ad0cffd2b3f138c75c559d8046129c05b8e77095a4f6c7fe559b82ae011c01a80572b33040406b93ee8c17560c30585fb1dee0bf47fd836d1ff214d40ab8047006a015c011801506920cf411793ed06e61efc426879b0872035c2539093017205e473b80e11f09560e1b68ff91dee055c0808029046a0d24ac1559381ca3ff29d5c157020200a420a853527564fb41a482350bf610dc9cf8848a75704043dc939f8f8a4ea217ec2fd23df11841b68ff885fb3bdc17e872b1ffd157626190008a032064226436d80564e5a17ec029005619449d587c70f76055ca6c93ed0bf60d2411a406382ae011c02b8023090a12047fe8ff927c6140473b405780ae3fb4132900504ba3f1c6f28de706da015c7f68265200a09747e382571fc20944014802b1bca379c77b93971ff2564c11a939f0bf65664127834300c64ff416d80571fda095c7f091ef1e72017c02d81011bca379c08c90ed1eb20bf475c93590b01018e02b8fed00520d0c132900523de3ce40318023003a00540158de51bce3ffca6c8ffb06b648fc2ae8566a9b314d420a93ab29b210daaccc0571fda09747e38265200a00a412895930c9608d2acbc44d10b61f3c09e559582f65322ac9c057067a434aac8c3430df5563e15c84cb016d56363e188890af94c1e2ee85d91ffa137c80147278b3216ba02bc023003a0054014802b1bca379c1a180571f8e094c12f8fe1200a4c1c316835b247e1c9c37d530780ae3f1c12f9005068647bc79c806300be04046f28de71ff61c9c39890e11ffe3bdc2a39307275614d43e38ff92392016c0158de51bce1204220843d0c12129c87086fb1dee04647ac90012b17131c73b9587834e5592ab8c481088119469cb8ff886b711ec22e40579bce37941a1865100ae1bec014825106b61c3411a40578dd6043c08c8ef71eb2015c3978ffe8fc708c4a35823480af017c8f78f39020204ec3e387bb0046015c1a493ed024a3fe40d18f852b12400202bc05f23de3ce4080813b0f8a1f8c3e391c900b609440118029046208d415086a30c22400402b8f85034607dca9785dd0bb239dc7fe9003098611f4ab84057ab12015cac35589834e561e73b80f52b0b131c05b465187461942ac1d3ed2af34f943dc46519bca379c1b68ef70686094401482350c16183437d8ff90a5647bc79c806300be0404015864b0e6219447ff845d0a6a3fec2a39306a3df09446f28de723de3fb41c18fe104b2094c80295731f8d47beabc8de51bce095c12e82651fc23f1c8f79004ab0303d405b557f83463e128f7d1ef27e955f639493f4aaf703d483955799bca379c38793f4aaef129c2569575816e39daab9c11500524fd41ad939eaae3058c015956f0202049c3dc805b1ae6016c2ee8ffd0f8a1eb408084e709be3ae47fd935b27523ce40888f58aadf14d421e8ff8aadb0cdc96d556b883611d421e556988fe161aab3c0e5095a02a2ab2c0890151558e2e7926ea39705648e5813caac3021c06c80c0aabf0e1c37d555d812203b405b555b89c63fec20a8549089155661bd86faaaaf024c4705555821638329dcc04b2771554e00a801d0105006e009801b0105436e86d813086cf4384098435b86ce0d6c37d539da3924e72aa7c04702ae1e1c3e2939b0279552e09990dba1b64382aa4c4c708794986025841524c1551e35c8632a12f0d8c84b4095812a025c343553f890605c42ac8586a72f12049cb546384ce518aa9bc2df018554d601a9534a9bf1054310844aa9a303b483954c9807603d4041549f89ba13a4343549d89061462a49c3e511b1505e1f382830ecd4eb61ea93aca81b107c22144f58b96168217dc4ed09ea1a1a177c2ef05f61a1a280c45f00f6212428084a7016d) (ReplayFast.packedGroup 6 0x20aac4d5831ff200e403181091e7254947c28159008e015c3f387e90f321f4422f8fff02ee554aac1d39f1ffa55fe015863d20014e7ea928f8500c6042479c810f021a015c0808023005635cc8f78e77273e00e47fc957f01da1822abfc0632a4a3e1407481091e7205640858f5902023ae4abcd35926b54e7e0158063021a043c6b995251f0a03a40848f3902b24e7aab9c479010535ce22f84711ae640128f7c03301d205648f74d739bca379c2348d72aa4b018c087810d003a00ac6f28de702e655cc7fe95252aa6532473b957908e211a46b99004aaf3042c7ac81091e7203bc75c80890066035c023810f021a015c6f28de701821ec43cc815b1fda0da437d552580f6549403155778e524382abac6091ced55ce03194d982e64f8e07e81f8a757129cab247a38f4602a23f2c7e503ed018e0a68062a71f075c75c80db25b707047c247cf8a6a3fe480084752ad60db425e95931ced182e3cd88850afd1826ac290008c0f12f48004127ab1a049a031cf39008e018c80286071ffe11cc3048ef7006a015c080860b1ff6151c96d8ff90f9e035c91e52db8c0e3ffc031900508e63bdc9d58fc70bfe53623e7c7cf1ffa11f480084bd0a31213625f80b68f9f018c80286071ffe182477b804708e6015c01190012b0a39dc9c793e28c173ce4305804700c640143038fff08e6182477b803500ae008c3e587cf0f36222406b877b200615144268ffd09c63ae406c8e770aba02da426c4730bae15fa3bdc4df09e63ff406f8eb88c173ce4304860a8c0f018c802884d1ffa11c43038f8501d21dec7fd84790c123bdc01a805725b63ce408881711eb2554c0668eb9008a553e957935aa5b703a496d539f80ae04048f7c04727dd21363bd8ffb09c6008c77b86071f0a4ffc3bd8ffb005611e43048063200a00d402b8101003a005475c804501b6213404181711e7242647fc846d27dd426621e84a7097e4e2473b484d909a3ce407c8e77010e036c06087b10f92294c29f88d6909b01dc9cf477b8c12018c8028ef7006a015c3bd8ffd0906426479c811102e23d64aa980d701e64ee44268eb8a133008c77b86071f0a1dec7fe93ff09061824080801d002a00a46f28de723de035c07080db010639dc09d8eb902fa1f1c7f687bb024a0d241a78fc7213208c415c949ea3df3bdc031900508ce012c30491eea7ff06a473b9001278b03e4a8d53a58e424fd23bdc6071f0a1dec0b893a51e711dee77b80350096018c802846700ae18243038f8501d21e54423879b0f7e040401180290ef6554c23f8ff9082a55dc21a85fb0bfe4e947e38f39046a04441a48f59034604929d2c04b00ae018c80284670c123bdc01a80e92b051dee03d877aa01b068c0fb477b8ef63ce40a885868ef7018c80284671dee181c7c280e9006a015c080954e8c0f182403190051dee00d402b86071ffa4e947fd877b200606ec0e2900d1eb14dce3d880c08ef74e947fd93731e72018c80286071ffa11c40bd86091dee15243bd847f1ff21054224885b0f9e235a3bdc549008e015c00e80152992020c73b80d701de4f8c000877b1d714e969b98f39008e018c80286071ffa11c40bd860900ae007400a84792992020c73b80d701de4f8c75c87ad010e03029b9c17b26e63fec9cfc47908554dce03190050c0e3ff43048ef726e304447ac803500ae06f4806ceb901be4ee4426c7b126b5182677b815702c6058479c8fff090e3fb2303c4830c0d121e6f28de72af90bf6abc812480c70bf477b802b00c61cac7ff81438a6a3fe480084812a91018e0a180630e5a3bdc7e38fed06de0d3c54a42fd8e3e3bdc6f28de705fa055c9fa8f3885fb3bdc0318e7705fa040409387b90f8a37946f393f50c163ce2216c4a708be17ec216843f1ff10bf624380631dee00d402b802b1bca379c17e8fff02c614d47fc90010902110421e8609094e12f47fe80e508de1e548e480a901123d64328c1192749121e02386511e710bf603181431f8e3bdc6f28de705fa4ffc79c42fd80ae04040ab87311fda0d3c16c812480c73bdc6f28de705fa21342438e77034e3d640888119022e3ce48068063005637946f385351ae73fe422086090df5121e011801d01ea02dc2438fff0a6a3fe42639000890f121caca484d805637946f38f85034606a47ac8e772002044408c81171e72018c1b6900c887303e4261937311c10db629a956f098e3fe217ecef700460bf41b68f3908723e140d181a91eb239dc8008119022e21347ff8d73273e11bc2358ffd1ff212f49b8539f82ae4b6e02391ef806a015cac14d7381ae03a49c884c31ff921366f28de727f910e677b82fd06da3ce40a18fc71bca379c21c8f590232045c42695531ae640369fe8ffe9ae703f47fe80d702ae011c01a8057020211bc3cd87bf02520d3c3968fec909b3bdc0a182fd06da3ce40ab8fc700ae04040bc8fed069e04a416cc7c110560e72167c2cf0ce60b6221cc36d1e72055c02b8023003a069c73b9001299203d483980b7098656240bd81790542129c7fe8ff91ffe3fb4806834f27da1efc3fa884d0432003c219436d803a04447ac81a3034e3e1473b816d29910bf603d845f08f6121424384811ff63ff47ff8ff902c6018c79c811105fa55fc7ac4063890e3ffc0b1847b1ff6117c080939f00c50bf601a8057004604447ac81a71cee))) (q (ReplayFast.packedGroup 6 0x121e112820a88734a64269442d918242f42f2442b8a4e17142d0436d812641ca16cc6f92115050e05881278526027a08ac6a920e6133a089c5a703761682086c2171f8d02e62e3910680c706e40e385a480af10f4ab5841d09f1003e6f28de7021a3ce400793a51ffd003e007810d1e72042477b81111eb2018c040802b0172015c303956f0ae23ff4253900106da39dc07295870f56031e436850e8173119405c8ffa80af003ca8d810d1e72042477b80570202031c7fd804b0a82400c089938f2a69044e0868f3902123bdc0888f5903464b6a063c00f0056031c03180810a7e11741238063010200ac007853f27fd031e015810d1e72018c040800f0a7e117430d951b02123bdc02b810104da09cc13c8fe11f8e3fb40fe834f271a04a2007d51b021a3ce40848ef7006a018c04080570202003c7fd80b9018e4014136827304f20b647f08fc71fda3ffc024834f022604a43df87c30f3622243bd857b2006175c7fe900127a639dc27180d91d71044e03180c7200a09b47f08049001e3fec16c8fff0172546c0868f3902123bdc01a81111eb2020402b802b0f9e050cab787951cee129c8e49586818f003c7fd80b92a36043479c81091dee00d40888f5900c6020402b81010056044c7ff80c71ff2045421582671fc2012409387cf2ade1e5425390012392562a215c0c71ff204540898fff001e3fec05c951b021a3ce40848ef7006a04447ac80630102015c0158fc708561f3cab784a72002131c73b95870f4a1ef43cc93dd00923fb41358fe08857031c7fc811502263ffc0078ffb0172546c0868f3902123bdc0808126822b043479c81091dee04447ac806300f2008c0d39574818f043479c815102263ffc0868f3902123bdc29a802b00c602040078ffb08ba1ae40898fff0c7202e4a8d810d1e72042477b81011bca379c09393f50c66031c387826b1f8e30041a78fec822718e40078ffb021a3ce40848ef700c602040158de51bce121c2ad8fed08ba1ae49fa863321121c3438782671ff23f1c2ff834f182102e60868f3900c601f404080b9200a11cc2158ffe817300ac0868f39022a044c6b98ffd00ba546c0848ef702223d64031807900ae0404011826d04e609e47f08fc71fda0d3c16c8fff0c0e04a43df87a70fea4d0c10e82a1085a561c2358e771ff212fc05c42d9821a4f62007c10d1e72044c08a8de51bce003c23284670c11003ea8d810d1e72042477b81111eb2018c011800f1fc2099c136900505b2068c0d38f85200239dc21c93711ff90b660868f3902123bdc031800f1fc209ac7f682671f8e0d3ca8d81111eb2015c16c93dc818f043479c81091dee04447ac81a7213239da007c00f1d72012ca8d810d1e72042477b803502223d64031807d0102015c0eb814f037a400c7c281a32002031c3cd87e903ee1764a4040c79f0a018c03c802301d203849fe8ffc801f043479c81111eb2023c3e880db1f0a06fc7fb82e30efa031c00787b68fa3043479c81111eb2012ca8d81091dee00d402b954e8efb012ca8d810d1e72042477b803502223d64031807900ae008c3be844f0892188420a90051ff209cc13c8fc71fda21343cd87970f7e1fdc9ee87d1034e39da426c06300f2008c06f80d910991df60868f3902223d64047804b2a36042477b803500c601e402b81010046214c428877d0f0e105406f80d91ff221367fe884d1ced546e0868f3902123bdc6f28de702c605847ff957d1fd904366f28de7021a055c0ad815d1dee3fb4abb8ffea7570e749f28824821b043429f8063010201f49d594818b0e3ffa9ffd54708b94eae086804700ae04042a385451ff6400c3bd84df1ffa11bc9d58f5902163bdc01a93eea73f021c9cf53ab821a151480185471ff613cc75c877b020255e2086c10d27563e12303c063010200ac29a956f0c0e3fe29fed51b1ced4eae03193a980fa52029cfc0d901514e6e3508612a6cf0ae43435307801e086a84cc06300f2008c6f28de720e6563c80047d1869e4d0c15090728abb0d3c1ce410d808e015c080802b02b204347ac8119022e042c77b80350aba3ff40748d73247915760868f5902163bdc08b81190202536c0ac802327fe1f2c42a8035008e018c0408057005637946f3855d1d72036c84c879b1ff211ac23686099ffe4ff4802455d89c63fecabf8ff908c21822086c10129b61f2c42a93071d7204347fe855d00ba1824abf8ff88c7b131405b460989ce556c801455d821a3ff402381590202536c3e593071d72015cabf8ff900721e6c23084e31ff5043602381590202536c3e5810d0f8e4724031808100ae00ac07490010aba3fe4aa48e77275610f22aec03908d21e6a086c06300f2015c011802b0346069477b8e77200204340878609016e3fe426180391ffa03a46b9879a80c754947c2806302163d6431e8fff02ee1f442ae8eb902123ce49cd930781b64d9a31ed5251f0a157475c80db273e3ff403181091e7205640858f59008e015c01590010c7a3fe401c846b2a9d1f46a928f850aba3ae406d939f1ffa018c0848f3902b2011c02b810108ee120c23e8ffb1ffe3fe49d487d10f9515769cf8ffd01e64c1c73b855d2ab94c1e031939f1ffa56347ff95831ff2042479c95251f0a05640858f59008e015c08080e1034a56240fb87d10f964ea49838ffaab1b007400a81770906) (q (ReplayFast.packedGroup 6 0x1acc878889710264adc89a56278e362352b12c8332c4743c444b82e50d964ade11d92b6ac4308ec1cb838c8f0b1fdc3c2558f8676563a881c51f0d660a2439d868f2bfa440c36c86e10e76223c44a88d5234219941db443d88fe10f2881c48d2205563e147958eac3f0c5c206561d807e00ec167561b8d7e0fee1fd87728c2712a43664481a7ae12043095619907a42941d953eda53a4aec9f69617883e1202b0ad29d25761206240843cac2712542695385a70a1e52b08c6b322694b3638a92ccac1f1b84334560d814a1a74156560b87de0f1ab04c3ef250d440e88195fcac0f3c3c74581a91f49581613a8320ac07088c16b560185220ce41e783caa50f0f3c9435453a8a6239c1e550b98e2a42e2264cefd1eb6069c73d44b98972132434355ff814256e2af7c705086257bcafec51f2bed57ee148912aabf33d847cc81a51d0149268f08863249157de2468592abeb025405b55f38f5a4e3aaf8c86b0d9557bea178604abdb18e4af5c3970e6557a607b80bcabcf19ac33c84cc8bcb17941e555e5a6560c8aaf1c6b30d9557863258632abbf0a5c1f983c8a1731a8430890b90c255776113802eabb70fbc7fb509b87da426aaebd5d71f0957661f995a6abaf39dc0d28f58818f031c03255c39f1e3bf40d18f5aab7b570cade8b88abab3c1c7b081a71d0111660298459005d574e135824eaba319e42d455cf81f20db2ae6c723217d572e345863b22be21ac97755c98a0a133a9f8c24d27e1571e2018f8eab8b09dc19555c3862e0c345f2519580f64652816d0331e0e14d481655c1809e01340f255bf81fe0caa211c4230a614bc69788c30ab7b0c4459055bba8be020424095baa29b453412755bb8462184aadcc691055956de26784d3008244faadac7390a3e234aad9c6590b2556c618495af81e20caa85cc2272171517e30c945f046145e63609178a4c7198c29085bd24c623daad6c093017556ae89a9529917a2312867c3392a52042c867936906e554a619c9419046601f41389528a5070a3c94155a98c721b2aad3c29721bd568e06684faab430a54124820aab3f1a4c37f8602ab3b12642d251438d2e450aacdc1a50819451637c833d228a16a28a1c30d228646123dbc6b30f6d56662d185a50a5e5656252802eab27092c10555918a5a128c2d0558f8446082aac6c6f50d0d562e6258ad503123302ac4c68b2afe1e4ca125583861a09fc91d557f842e0a0ca1b519b8d764ecc126863923354ff6472866127f955f614890aca3130c448c45579867e0f2aabbc6b7062243048ba55758d2a1a2c6415431861e09fca1882acaadf00941478dd6aadb0294738553784fe0c3c857923b101a23c2a12c32f2849503e386940ea6d717d49b5482f8ba220ba964c74325914bf63a192fca4c3118493053ab82b64eaaa93c06b2a4d000e0258002a67f1a9499f52938b764a4a920c743248149160299244a10f123484350bd88e642f23dec68d0f791ede34687b6a397041c8e55473a29656428f7c10723dd51c60479536a01b05648065393a8e651c29bcc0d92725051603881448b3f165c2cf465d8cba4de28a8c70522a123a633688e891c71acc471537182ba4dc23e8c04f0fa14f760b093dca72b038c9ca54df81be0302a44c46d29bd4fb62f9956ca71700eca44538981b24e223cfc15d27d917c6240938a8bdf17bc3cf41ff8be207fa3cec5f10f3910662f78418a74b03dc9d2460787a2181a0a1c49b028513d624f84f4a687094c9a1549b82e2526aa97c1a52a5d4ed61d193b4aab703649c1534184de4d029aec0df26b93ab60758eac91b71c5c46d48d782ae235a311c7170c45234613488d0914f107c453489b84ea226a53dc2b114f5534604894d0a8d311d4a34554987fa51da94ec7152539435601f90d4aa4b1b0406a8308aa370c44a0e547987e242b23f4c33d0fd151060d48f02a5d3332c3468ccd0d222d5c9749323188d4ba6665868d199a1a3c63e94410b5632f456786590cae196c0c49479199e0f9c97483b30db6520641a91490b2551e6665868d0eea3332a20cccb0d1a3334a208775199d5106665868d199a1a445ab93ad180a1a2c663860907a6311c19783e702961c5c38c8cc91966192c979541d87ca5074a4953fda0de0eba9fac1890b214f660b58390a6470f4c8a052e987ce0624a2083b28c9b46941da455f9a421db20a5c6570cb64dda064c6b908b618dc123932325e60cfc3a185f50e5a4ba4326838f0a56157c91f814b22b6140c064801aa36709d48d953a584de0afc195436982ea0da29cdc43d273611029c7c46f01d61e1a9c6c0f901790da61b48366a6e3151c083813ca6b3011c0ae8798a58b08c49628232a5b709642ff81fd04354a363868612a37f17442b551238ce213fa883c6c109f942f6132909982d21e62845c131026e008caa9822920e5422607b836ca00b19ec34285029ff703e426193909e7b101c79e4fe182ee56340984de78cd619ec1684d73883a10f2655c0fd245d304613b8caa9113027404d8686909b03f428c47e9867600ba0cec871033a00ba3e8c16d237d1f3e3a1928c8f870cec19e915a8f7b0c5c92691230d991ede18886ca860f4d6c083935885ff0c1c33d82fe8f571acc174477d8bda1abc45e477b8c964eca304c69f28f1181e86f87130bcb19cc3af457b91fe45d208ac1150999) (ReplayFast.packedGroup 6 0x4c7abc7c289075d46768ce874aaf1b33042dc8ccaaf1747743a45789893e5daabc3c41b087d548e0e395228dbf1b7c8d457858b665ca2bc1c5090d1e1b32bc0c6b10d91425613e82d48f0b1d042fa86bb2129087601b87850439112e42d844aaeff06241d8577d8e761adc14486688acb17442b2556f844655babb5c73d2ed55dd63609774aef71b0496e5779a34223fc41a91490a4216f43b6929f8cbe1652094d29f02515dde2dc91a8aeeb03541815773831257dabb8c3ad07ad5dbe22d856c9ebf39fc7ca81a51ebd1fb62f584310fd9577638a95dcaedb052c528576b8d824b62bb4c27f061e0aaa40bcaaf102e318a964c33925915be6b7c8764aecf1a343a457658cf6459abb1c33906ee042ca0c52b18bd64ac490e576182463c7abafc45508495d76027804d03b90d561aa88eaaeb712642d5970d0dd61682bacc51f0a3a336a871c5270b525d6487143b7906e0edabacc4990b6550561469414aeaf1adc690c8cb1a42198abaac6b10cc55d4e44481a0a5871ce43b288f9258623dab07c2830d22583aba8c5ab216d5d3e86a8390ae9b1a2c18792ef2e9747f491d5749871215b2ba3c21725de22bc1ab48179676205c61c5745a6ee2f62b86c6a52e19538e1978283042e0ed4a718356a6ef0fac35b828926ed5d0e690858eae8345e43428304a41b41bc454442ba41a19e4215573f81aa07922a5c54b11f15cf633d82d4ae7709241c65595ab2256542d05439a10641bca1c5739a1364fcc1f046278d6a189a879c2830d3643cab9bd09b068a093a116c715045a0dd2addd5bb2da2020ab9ac52702a6171c2b3538786824e1ab99c68509461294a98802eae6321dc405572f83365c9ab96d41710055ca624f9728ae572b042188af4ae53172c2d257278b8e438aaeed6d12bb95c961ae86faa10b42148ac57238a4e17142d45721a106200a389c71327455c7e8379424ae3b16b49d6571b87d25c22b8cc0bb2b5a0a74895513da27a42ea9ebc6a327ad08b61168227049d334e1fc8cd2ae2f035417f5715a29242eab89d6e916f20c345ec571181ea4f32b87c19b26195c362d5875ea58723548a392c28dcb1cdc37246e18e764294370570b8b7a49ca945c5bd2516232ab84c6b7222d5c1e0ca811aae0b0374183514384fe450ab81c3f921b95baeb758ee8ae03085cb7fc75b1de55bf677b875b1df95bee19683ae8ccb20c433246e58cba1b9446a91a10ccb23e4a1c465d8cca1972b7ccd2125a55bde3ad8f50adeb5bd463483e917455bd61f383e517b55126134832091a717341fb94488dc31b8446951678ba6459ab79c49509a15bc62188c62addf062444556ed8eb6405ab75c4051df95ba618b8311163555f61e9957cadcf07743b881de85fb040c0ab82fcadcb0ffca3b56e386e20da41bb5637911258dab70c3fd221d5b7eb0685e70f1e202a445c88b25a55b7645085e6adb7203444a52d98d4e064496c55e38622578a222c47f08895b6618690090eb63fda1fdc6bf07f55b5e44b88a2adab1c4434f8618ada70c44b6943fb8ba60feab69c6b30d995b46020803f0c315776aee8480ad9f18e497951518a3e4542b66c3f91f3d5b2e24c84d2ac7f218c257415182a214ac08d53d7845e4f5cb1f92cc9047208c47856c9880e3d7ab63c33f07de44ac0cb91d1032644b2b45d68b2bf95b1613f830d2c195b0e04a80baad8319f437d56bf88e6182ab5ec3f92335583eb0783b4a28b0cec8a256bb8ade5a9ab5cc51f0312164ab5bc6b90c615ad63f486faad6710340b287a2ad631474b1346e18cca1b841d756af8c725a9ab56c49f0b495aae3bc87a0ad5305aca0456a78e1e0e8c39956a5879a0f2419c83e0abd715bcaf556a3ab8e3fc2b50c6a109a15a7e2ff8434ad3b1c34a2f569b8dd61ccab4cc4710f315a5e0d38e6ca07f40fc800969587f20c8ab49c123134d5a4614b968cad1f1b0427f568d833644aab45c18122554f0e5c1863b170d219e06f850f2786219a175c049008a0baab44c6ed0e6559b69ad81652cd9566e14183171186566cadc56878c724ecab42c05100a618dab41c68505a55a065cb830d165d59fe5b8830d17a559f624684b0acf710c429e55c7ab8e4022b3cc201049d59de0c081ae8f47022407081a50f4559d620084071f5559ce9f98a7aace300d401c853cacdf2acc9798aaa908b1a8430a45c18b82211443352c98e2a4b22a3cc29128f159b623892aeac4f17b4b13566b880606b2b34d0e1026956861a095a0904321dc4105667893e45e28e1d1c30c0957c6382868f2be24412b32c2492769598e21887050bd6123434791e110c619a488286c3095d4b8638792e0acc30624b2e565f87f24beab2ec3e505120ecab2dc5351f7546060a981de8197078c0f080cb230150aea15930aacb30f9414496588fdb14dc43b87ecacb30624b1e91a50765595e29386faacab00b421d945eaca70fe49f85651a28e42942c9964f8cce0eca526c6c107f22932b26c6c1093e1a1ab25c3e322c5592604981a0ac8f11042675645a0de21bab21c3f9072559069d98b08ac7f109c08e853cac7b0624afe563b8d8213e2a08d4110d9958e607491caac6f19440d056359dfa57a472a56338a0a1332b18cef72bd2394ab17d0012bd23a2a435c86b0d9158b632695fcac57068c7b056159ec2539c7834dd7845e58540138dd6ac53))))) (q (q (q (ReplayFast.packedGroup 6 0x14b429786712bb95fce22a9386a4f3147c93c57f18942034428157ef87ce16f438c852103121654bbc964ea52f062494b57ed81f24f6abf5d4932f4a578a8eed15323ba4b3a9bac28307ce20b641697eb0dae4dd2bf5d1170da620b2425d79510965492944c69525115fa68a488fd112a4684be357e784e608caa09c0950169341e35b91851a0e20ec3699412a60712342c893031a355f961269524a53f420c8bb85210b7a4a7c331442589461092847c5210b7a1c64847576d8e12048c1ab46998d324afa966c3cf2c020ce4966951124a1595e049802ea7fb1adc1f4876ca1f71d04b2b48378dc61b6c1f5883721f5052e37186db0daa0f9c0a5976d27fa1d22bf1c4990b56018abf0c1e101320792b76c70f007e00f41ba54d38a2e534ab71c70f2dc5577625284992bb94ec6b768ffea56f4ec420648138d661a343a488ed21e20c3c40992b722495f7e02491baaba357443b94d07a49a341c8c257dd8cd613e2be8d7d122095f6e34284ccafb314142f357d784fa44aabeacd1303e22c22a24c0f105e65122bb7c6b908b65dbc0e48502afa70f9c52857d1a3ba454abe7c2af01c60aa293ad17724e95f3622a84f8af9708ec45f57c98d621adc5e152ed87d24bb2be3c3e726c15f0e1f79454af7f1a4c3a853278ae24c9abddc3eb22e90a9633382a4a6c345d43b4866126c113b634284ed0611191e28e8646acf7147cb3d46478ae214da259c48d0a3e1a5421887370bd6489485d91511122223c8f088630cd221cc88284b3095e1ad429e825f08e203940b18646a85710c4a1592ce8feb1fd441450f98d1610c424690bb0a1243e2b85c7192e155ed63589174af2718ecbc952a58d72092c27f84f901a24a92ac6c49f0b5151d60a9976ea80312642d4527789a216ca87ad5fd21ea454a479c6b705120fac47992e4a4e7012c0248626a49f11542b6522991860c34a3a484b888e08ec313455f8b7a157c46542a5854a12ca323c84b0c8d489685d942f259d434635e84f898e713e4637c47908b9319607d832a88a311446324c558d62498a59fc49f2f292ace34e80a5210d11462288c551566420c6378c7118e61dd459f4c718b76317638c88c098930fa4abb4c3d83e217825d3c70921a12ace624889d08a231542b88b3f156607c42f085bb0eea31ca59fc45118aa31c46328b3f18e616ec62497b524ed2cfe6388c6f0e7e31942288c550d1a175493783e307fe1dbc5d383112f7e23b447290f1112e45dcb698509187a125491480bf039e1eac13e866704fe22ec59f8c5d0d5256349b74f358c724bba4dec42508fa50024ddc2952c9920562dc927288a35eecaa48c7308a20f8c6328815187a31244dd8c5d0b72493c8ba49bb937a26ec3a08527216e42d487e9499033211542d993870ea61bea40ad54918e61144632881507c626f44dd9741174e054c2e897bb18924894638975118ba2acc28f85b903e245d479a88fb11ee23f487891470f1e16342c785e30bc231bc333850d0af20c44948c3070f5548962288c6507c626f44dd9741174e1c0455981f10e9623c46378841062210323a7d1750e9e23da8b1c2070721205622883e3137a26ecba08ba72a9231cc0a985d12f7607a40dc90b518ba20542b38c650a3616e48ba88fb11ee23fc44b91471082163432c8c6f0622578c2078639072e5a6a40ac451037242d462e81e907c6552463997bb0ade31942dc929122e91146aa48c7302a617444dd89bd08a220548b184550df20d0c1a0802f0ace03440f381e5030241e40f48c5d18ca15bc9124451aa9231cc0a985d1137626f4228826b0486443c37c83430ace15b42b78455005e03440f381e5030241e40f48c5d18ca48962dc888b189111464de89bb2e82054c2e8914b049e0094014834108a243f42b592250b065f0a912c153005200942e881a103c111460a9838f137a26ec2e884512f8607940669224af87054c1c785d102f2020c07781e703421d0429397350e521beaba0c1530ba21b0406a83f919a60794ba097c304920914be3934b2186159c04d84510df20c14466838eaf8f05ec04184792f8b120c27d57c387f2174440a91632a4a115414c9386ae83035436080fd01f65d02be0c31104fe56e2914c50524515efe346875118915ef624c9722af7731bc35886b318e60fec5d357b9804a00a40d057b781aa174424f907908aa2f82bdac1f115655ece06a84fca377094c8dd53cf8f921ffc9e7508985824222bd8c6fb0ca2166c0d051cd88fe010402680f12365403606d900d239a1602094c163020a04a2099c0bb017a56b4af49325004601dc09995c2af5f03dc19557ada20a10c4a1557ab817656b414e83caaf531e0c3ea818ea52b0a5c94a559fab3e477490e47df906620d443191490fbe0624246967d0b22176c0d757a78c72444a8e9d1d32a5d5e9644b8832aa6b040ca9a57a3a226518c31947138e7a1c4ab4fc46d2d3d59563509654ac9b1d04b26547181ba51c20a2c06902894b3e38292ce8c4f1c5c31352d98e7a4b62b63c67f2d8d44163829104accf172cb3355938682564a977c69725dd5e8602493ee8f171c5c3c552018d2e4bbc10b92009f373e6c7df541f8512507abcfc2f12891499693284b2af3b451c45d579b8a3e147467157998d3e5b42bcbc793075d5e5606a8be0af271abc3645791884e18e4908531f8206) (ReplayFast.packedGroup 6 0x1bd43bb875b161648bc08980791a1252e40c481b51b4933ce1c681bf072133366188355172e3334a4387770eb630c437b86e906ea05ac0988d910202380c6e9825d275533362f986391a3e1bdc2fc86e906d65f9c0c887351a492e5e1aa85f31a3e1bdc3748371041a333431c8b970322567c6924ccd8dd20d5437b837106aa17d437487331bf61bdc2fc8b0b199a43fca288db319e654cc46897fca1ff19fc2f9866d0bf254ac16a8db3046601e49174ccda74a54ac9de8db286ab0d541d18c3086ab333418583970be6347c8518b890be6347c0c88d250d260d241978707072e2b5c1aa50a3865e1c1c14182172476486c1a950859ba617fc713501b89a6110a66acdb51a7a367c070815f23a5333666683ad07460f5c1d6819107b533361d185f31a3e19fc336949518620b448f88b88980f0444aa64bc58cea19fc88f914a972f18e42f98d1f0bf22e24bf3869725c230c43839217065e0474ba34b95ab7a2e360c8877696b75a4c4a24ad7a5e23362452c27f2e99203e07d96048e53120c8db4627a31a44c431343279efa3e3c1538e6c85370fbc14d957d2e6d032619f83ef064e054ca0495932d8e406c14d957d052244ac0c090ff0e520e5c0648ccd198607c42dc880f0b1e146cae6480f912a452442088fd081646341f48cd52cbe2f12064c3ef067e0c9c0a9940920360a6c148912b030203246028c030b722294897918d2292301c851965f07d22e32064c703067e0fbc19381532812564c80d829b2afa0a44895818121fe474439483972566239447891771082032465e81f108160fa4ba08bbc8193564c1f7829b067e474480d82912256060489785b925d25d045df83e90e8e03246644729959e2b3456b8a950b721c0c8d6912e853748e419f83ef23a2564cb6387290e1642fc29492412256065c295802f049609240c0815328121d0c910954b21fe09aca31829b20360e5c11d83270a7e0eb43ad832316b62e545cb812314f60fa44079009062229d25cbc72d0e5e1d6cb758ed51de63c7479080d7008e00dc12f847302ba1e6c3e5813e972b5be45cb8b950d621c5c84256f987d2203c8048311165d425e4028810a10b2e445c985b92df12f060918c1c8e530a6c1f7815328120f8214dd593067e0fbc8e890ff02a645a488092fd05361bac394856896b7406cac996c707de0cfc91c90ff072e08ec8e883270e16490485f912b0a3614a42958181032e00bc124824b212e2f041f4880f14d22d6c0f8908497832f045de86b50e2e16e4ba18764a12f2d5c4078bbea0375114ac996c707de43fc0a99409067e48848e892390e865cdcabe870b28c6552c92092fd217e44ac294852b032e00bc124824b0eb61cb488983233036425cade981d186230bc615863b20356076ade981d303d425eb9b83ef2afa511484b581f9606048c77e581d842e3f32c0dcc0b19ae2d7c66c95cb19a15cdea22877687871d143bb429b8326065cac9923907de43fc13583c305361164b9b55bb819a568c07e81e4a24719ac8915593ab26605c1fd8776ab27054c1f7833f302e4bec84d923921fe09ac8e8957d07a21c2cadd959300e201bc03a8907126a245c49995cb1275564e1f7923921fe09acabe981721360f440379593129a1d6c9e68999065626840f883171f1d564e19f83ef23a248e487f826b2afa605c84d83d10e1656ec0a992fb3036564aaddc07100de005c34f95bab037606c4f689eb2b9627c2c0dc06f007a09ac09196eb8eb63c549e6832b2dd5203e35b83e9061a203c8f2581986520b4ac0bd23907de43fc1358017049e4bcc1f7872d21fd5d9618683171301564e8f9894d12aa00f41f789070246564c880909b1e125d944a583e912dd564e4aa91f3129a241c09191f307c2241c1f7806f007a43fc4ae93cd03e21d6c7745097a4720fbc0a9940928c62cc44b796c7067e474487f87230e5a42fc92092fd2256425c5af8197247e29dc1f095930246444c3ad8b871e422e2431d8b82b02b3eac3ad8f9e86ab0d543a45813a70e1beabcac06900da161cbca964b0df20144027872f0721513e293944eb023149cb2557f3a31a1142be1c06d00d2161abcac06900da17442c3576fa2f25fe4bca5599ab2241e4acc52b786224adcb69557783e255daa1fd1ed18be31c46304823a566208c1ab526fa4de16ec2de8cfea4df33a42dc8ce0a33f09fc8cf4c75a4de31d4a1f976f0b6a5fcc2dd8a3714765f0abf9ca0914165f0abb7c5b514be2974be1564b809e014c2b6516193e21c044ed9161149d31d693785b518ee27044e297f318ea319c2dd8c570a4e127c85a81992ede1144c0888ed11ca22e4841915921fa111c22a8627270e08ecb255811a5ca312ac07c3410df55fce9378c7718ce16ec62b8527216a06644e089c529321d0438586fb2fe643f2937c3fd24dd1d76a2988e70eba5b02937c5b524dd55ce0299572b01b1a9c3af580b8e1e0f541b95045a08a3c3c29a904eb01323dcc03d0a5300b0f9ca124793a9261e4cac1444b88960192c01c6b710595de638c9778b0031c2498c532f8d4e0f4c148932f0ebd5ffe0c08d20affb0e340e58390ad1f1254b4756dd90e65b724dec52d08ae26f2a08c68f0d660c3ca08960caff7456489888daaff311dc22e56b58e1e1d0433e84a52d695b063a096c10b515fde28e87190dc95fd638b876cabbb)) (q (ReplayFast.packedGroup 6 0x30e06197371b69030e8f88d5b018634f4043826b1bb260e402493f9006a057cc118dcb04a64dce3cc9372818747c46ad827504d63764c1c804927f200d42f985f9268203dc6e582531c160b0484483211b3e0b6c04793cd1b6a057c3cc87b1018547c6c17826b1bb260e4c1b93f9307636d40af867d0cda13448f8983d832216cc71351f19b96094c078827506420b6c8f85837b06e5252c1dc26b2a0960e671180eb01be03946f48d5b1a7a60be05a8e0a84d74fe4711826b229660bc07580df1bd20bcc6ad582fb05e0e0c6c4815726fa00d43cd87cb2a2960be135914b05b660bc3e587b3307237a417980c51ab560e62f9825b1b960de4c1bc3611c1508f63e3982f047960d66c485f50bee117c9fc98210e6238ac2338e2108ba60ce29f88d6b043117c37b86ef0bea1ba4712846529aa60829fcd3f91c4560b607880f71ab6556c69e53f988de46f43988e248ffb1b1cc19423d9bb21ff4c16838127f21cb47158259306a08f40fe95431b9560d670d86750ee60fa408953f9b06a0e0470d87fd2a86372c0fe93f903ae356ac1ac25930671cb4715582d8f8e60b2c18c53f0bea17dc2a285491c4a31bc710582f870660b6a8a8d88a79f012412c8794a6fb01240238dd90706362292dc34f153d33ce11d839719e51fd61ce87f504310186030816502d236d4a288e2480c30e5c11d806126f947c6024925a80c3018412b804923e2608c92dcdcb2a2e07f492d51f1847647c2030c2570be617d422f9199305a3624030805d1c5646f42338e2109c6356c06293cf0f6160b62f985f508be60ac8cc8e2ab057117cb75846726db4bc471043738dee1ba4897837326d960a60e18e1aa3e347c46da840301b6386c0ea8d5aa3e30e5c8f85827858e534205ac09101696096a7e94951aea0d240d4815f0249608e8978e0ab0434914710581f880e36d2860d0c122b1607606d80e71aad2e1635886b5170957363579124a373573402886750cfe0fcc8dc95cd8dee5732bcbc03d0bf217dc04c810b005d5e2e0ea811aab8b381cae2574d9a1e18ec68b56f9adf236da9abd35708e611c471a5357a6ae3902a5ec5f30bee52f2b9bc17921d15be66d686211b855bae23684731c495a4e2ff8dd10a6a35aab02cd3d1a8614d469455cda9764c32aa6c75b07c153c66d494f11afd551613a95bea98f531c6b454ef86c652d2a70c5351afd52ee0c98197225949069208df0a96f074c1e5525d8be617d4242925ca41b4bbc9069424a43348646b3c1a9034a359a88fc5f30bf2447aa58d3cd297552a66978daf054e36aaa4dc23306c20b52a1ec1b50729366e6cc8d9b080e36529e1c26d049d4d4e6cb8d99054e34b290cd2191ad147c637b91f0897f0b4c1ee443f897e10fa978c5f50bee156c22e52b38dee17d42fc838f11a24df2893d4e11b55387ea8e8db29bf7034427f4cadaf1618025c6c3ed07ad0d4e197835294670cbc3f5411394660e8c3bb8191022617cc2fa8b8d1a1e344c61495cb16f52e3670f806700de01ec519872d07461ddc0c881130cfa17cc33685f50bee11046fd88cd01fa4aac5c6850916a232b465495cb17fd37ee2fb85f31c3e01ec3bb866d0dd2064451983a300de5b1c1eb875f0882019c39686750cfa19fc2fc8dfb064603c4a2d83f906120e0c0ee90790b5937ee0c88dfb0225387e519872d074e0e943bb819102260cac0fc8dfb9c3e37ec89352419ade14d46f44e1f9bf2370cade840507f2387a6fdc3171bca1d6c6fa4b8d9c7637bc18b912694671ddc0c88a330eb62e346f28dfb2b7a10041fc8e08946728cc5c68777032217d42f986f724821954136838d07f256f46fa5241a3821bdc2fa85f900ea0204a5c814d225a49040ea80cf28794906519847b090a48e633a867d09f9474e703948703f1381e2f985f51bc301ec03c8654972f14245bd4b958be617dcab84b8d8bea17cc5198277233201ec5c6832a9467044c5cb8b8d0be61ba43998a33294a449c18b8b951bc2371c6f485ff26a6343a6f0c3230dee0fe4887838d14a609a41954b9582262e343748733172e28cca52867d0dee17cc3368b95064637846d58db50bfe343c1fc838d04d20cac07f945b23a636e25cac113171a28cc89383171c0e2e52893c5f30bea4f0a703c6750cfe36bc9208e06972b1ba439994a502262e5c5c68a330cea19f42f9949b172a36bc6e392411bd217fc5c18bdf0d2248e42c392b307c6071c89392b6a5671bdc88752398dee17d42fc80812972093c8f8c1bf071928ce5c691f11466370c6f08df92b7a19d433f8e0787f20c126f0c6f7064603ec19583f9048a0e32519ce07172e375412e8b8d0dee17d42fc81651466100c1918e1f05b623441c88de103fa08f43fd8825073a0d2443094b6a3e32e348f8923924831bdc0e194a8a47328cc6e151f1a35a0c8a8e9c509195146de2db8d04a35b1bdc17b82f3071944c6a958db2a25f17cc2fc82bd223f09bc11950ffa29619d433f83f9297206f41824cf38dee33ca5cbc6f70be617e437487330eee064411990d5172e0e42692d4ef1c8933366e195451b5d2e5e03e808102a6161a089ca5d02265b1c63b411382261ddc1a483ad0be6347c2fc8191171208dc10b83d71b910d56141832f080e100cbcb923a822730c45cb81130eee1d6c58594b11a2d044e1aa8ccd0dd230c45cb87330cfa) (q (ReplayFast.packedGroup 6 0x44b46ad808529bd11e67128167027e362222fc0051aea19d433e817303f20c0e07784fe84d7388c71480051aea1bd437b86e90bb6175c6da8e252aaa5b0433e866d27d216bc2d68023032213449559072843305ac6c440c3a39254b200fce231c5200146ba846f0afe60c400381091b11001e71480051aea00f433a867d306236240278dfb225900160618dfd003e37a4c0f80051a7a03d4a5840058186001c00281a71b3e06a46da86f729d9007e0038005003e34f40d48db501f652c200fc0c31bfa00ec07b801f19e637640288269256605b49e58082803f001c002873129e5001e0618dfd023a098412e8de906e6372a002c01f1c46030c6fe8161000a362408182191a7a09ac092800701d64acc6f4426b818637f42f985f906920d3c6e58e0b058e08da10cc0051b12040c00f8e23018637f40b085f301ca001c0928349069e53746e540078206011c71180c31bfa058401a85f50bee1ee43df87c50f36117c2318e212b4a1172002c0c31bfa05840028829000e15746e5416f8bf217dc01d9656800f007c7118479006a05bc0618dfd02c2001c6ad80450f2a472400287bf009e047433a867f0be617e42fb803f06e637a410c8349024a04040048105005e367c0498d3d014e0a84bf390d51c56376418186c705be2a2a10cc0c3023a0dcc6f480451bfa058401a85f30bf20de4a6582371bb238ac15094c0800f007c7118479000a1efc0b7804f018637f40b080350be617e42798de9000e372c01f8c071b3e0414092834906f2532c11b8e0b1bb238ac15082c7279e34f48e4826a800f00143df84f31bd2007c711847902de013c0618dfd02c200d41a793dd024a367c003800d180e1e5401d87f11a7a0a9c10c44f3818637f408e83731b964f740e48d9e88f3037c0748d5b037a36d2002c01f3072001211ec26905e6452a002c01f1c4605bc0618dfd02c200d4374879b00963884002847908f61cca002c035003e388c0b780c31bfa05843cd80451ab6012c71080050f4e215c97884f31c4a38a42eb85130a1e129c11e80a72aba34f211ec0451ab601246ec82a1062e51246f4416f88be11bc231936d1c49007e0618dfd02c2047401a86f70dd205bc11e8d9f020a007c1a48375024a0dcc3df8de90f52356c02280dd0f36101c6da80fd03f205ec0b698208f53030c08e86f70dd2007c1ba83731bd237f42038401305236d200fc23d1b3e04140618dfd02c2007c09287c1105605bc1ce426b8112038c053401f847a367c0618dfd02de058408e80350dea1bdc37785f30bf21ba41a78dcb1c1600fc1b994cb003e08dc1bc82c71bd238ac1508dd91a7a038c024952d0f4a1e649dc982b1c42138c921423d847a36d407e94b0847b030c6fe8161023a08f407380e101b637a469e8d5b06e600ec844804d03a2301c90b8e291b1260c498f423d818637f40b080350bea17e420184071c16386c6f4912f211223446e58d3d1bb20d3c0fe806105b60c8c15087a92fbd05be2f985f504a2099471584850ca9030e11e91c9018609ac6f4880f1b6a1ff40738cd502be05bc3f887bb080a386c70583bd21260db492382a10322372c1ed8349115a0034092509382de09ac6f4880f1b6a382c2028e1b077a039c3fe815f047a1eec8e4867f0cda34f48f880a7273a00241a4982505a60f5a66ac0f901e634f46ad91f1010e029a407c0c301fa4f32135c0c301fe09ac3fe93cd1b691ff60b780c3035234f47fd8e2684d705bc1358d3d0e634224705426b82de09ac07080d91b6a06dc6ad426b847a472413580ad094e030c07f8275307a0caa190c1910b6509ae19080c282df1cc41358db5047a47246cf816f1a7a069c3fe8de9020a030c3dd86750cfa049402c816302ae54b47128d892a7e0a8424192f10a0603544074731847a47246cf816f1a7a069c3fe87311bd11ff607191f12a591cc61358db50692525406180fd1b3e05bc69e81a7047a472433f866d04ea1cc406c8d5b0ffa0644194932b23ed1ff6a2495048e6354b4190c2a12a8909ae6cf816f1a7a030c11e91c92a5e0a848f895451bd105be6cf810526fa030c11e87bb064236d4a79815f024a0d24a4a8dcb02de09ac12f925d1c5505be061805d02de1cc4715982b08ce60d471087cb0f66138c9ad8d5a82df03e401d8e252dd660842328e2b02de388413c90928643030c07c93cc84d7030c07c8d9f020a08f43dd8db529e6057c09283491c1609ac6f4827505820c8499583d684d736d40af8d9f006a039c3cc87b104d6356c2c082df05c237641bf8e1a84d700d46da815f01ce1e643f394f30076047437a86f70bf217dc0268091005e046c0eb8e2903ee17643978e248187047401a86f50dee17e42fb826b1bb20124c1c80c31bd209549578db502be101470d87fd05be356c026936919aa00ec048978b005d33569b492af04d637640618de904aa01249fc80351a7a47c466a5369818637a41358dd9006a0124c1c8255255e36d40af84051c361ff416f81cf1ab51ff671187fd27f21e643d8867d0cda0c7415091f11c1634f4a688d5b0b02367cad683bd099a1d6c1ee52afa79a030c6f4826b255e08f4c1c91c90dee03d40778d3d1ab647c404380a7034e50f46cf52af84d637640618de904aa60e402493f9006a06e46cf81bf038636246ad8157255e51c28f8c5f30bf20a8415393691b95) (ReplayFast.packedGroup 6 0xd24aa6951c800300141d494bd021237ec08480010f2e00141d494bd26ae22b46ff8dcf02ce17cc2fb850f006a1e548e48443000a0ea4a5e81090bba38e40b384a7098e35040d48cf3273e07446af450f821200042ee8797000a0ea4a5e9357115a37fc0b383970be617dca7b950702ea110c6bb88991a82129c0fbc79523923802000c0050be617dc6fe83a9000a52f49ab8797115a0002032c109035207da000cdff0212059c1cb8005297a01042f985f72986110c036807f098e543444c879500ca4724436850f1c5a35047008d771b4206a4054939f0002357c2a38c071b1938060d29564913300d401b8033113234a26ffcdcb0706362a6fdc0d7199a543404895849b9f00142f99469021200141d494bd1c7603a4a6b816726ae38cc0258db51a9600cc3d794f49b6b0014a8c83a88f5f042400281a9034a35fc3d78da89aef35dc9cc8da0915b22b40024cf3821206a400283a9297a0384a7f8cf3011200cc2f985f727721e946fe80a887530014a7283a89a6f17cc2fa8654978b53f46e28dcd0a8e0e0c6c148999a6253f469b43a9800a17cc2fb866d075219f480d443f84ca097c6ff94fd1b9d0ea60848005087e0ea40748e3687530ea47228db50be6001437a889928d20424a9c843f07524d5ca668e3d1af638c401a804b1c0236940888569178a37ea700c5f3000a2264a348e31009635ec01a8e3d087e38dc6da81092a72533470093e7277242f412c8e030706377a6fdc5f30bea2b846fd8ade9c0336445e291ca9b6b001444c94c300f617cca3483a9087e04247228db51bb736940d18d7a9b6b04441b68d8b1b6a376a6fdc63f0c15376ea668e3d2a724d5c6bd80351c260b1c6e9825f0c15226644c813707525a9a00fc04f003d226644c80049bb3039c0708d349b97012c0248dda9b6b2f147184d7582ca380269ec25122963712666c0e92a152e566d48e3b1b2658e472090b31c651e5e374873288bf08f4a824109800a35d408443a9972a0012084cd3d000a17cc2fb8d512ae253946e18db51b56097c01b804d008236e423883a9294a36ec3cb8daf1b9603ac66687f326b23604084912d012252a41c18dad08be4d0a666c7311b2a1e946de85f30bee541c2218d2f094e02249ca47978bee36e43cb80e51a5e17cca838dbc92d70f9c22847979b6a08f41d48dad0092370c6dc84711b56097c01b896b0f2e20046d68dc304be17cca3496f926a925aea528dbb02ba54f21d4cdc31b7211c46b48dd91a5e03941d4896b02c2058c6d891cd1b7525ae6da8dab047a36b40248dc304be00dc02085f30bee1e548e4896b1b2a37f4ac3496b847a36b402685f90bee0264603802f1b020404bd043a99b72376469780e51ad2370c2388db51b56097c01b804d008219fc33685f50bf21ba46d78ccd29520b4c4b58dfb180e36040ab831d05b636f46d994a50eb61ccc1f08349075246ec1278dac9bfb129c2214dfb9a5e486453a4de9839e0e526ecd55d098e36f26e5c6e90ade1cca6dacdb50dd252943994db5a92a0d846d94d9f86d6532a6c4c6f50dee06f40db811a9aeb4f2ca614d5b82ae4c7a69ec00529ca001405f86750cfa22b427e4cf38be651a47164cd582ae54d23dac8010f6932b62f985f523312f1671e85471b2114f628e853c93fb01a40fc48ad8be651a244cc07f298510fe2f985f708fa10fa414ce431c6215246c8480f87d6044a3fec6ff0d2632b23e0c5f30bee024c26392a72b090446027811102dd1ee62cc826a8f5f042ca61807f02611ea62fb80050be6110a3d3c7af014d16fe237857e8abb0134960400784ae0e72002c0070b96001223cc75b0b65018626185b2800b00143ba85af1c4d007e084912c800b007c3bb81910be617d42fc84791c5628bc0028db50aba37a419182db0b7e37f420180611c3623446ec45bf83221cbcaa28e250bba388a002c007000a35d401e87a6803f001c0028d75007a1ddc0c884791c56007c2df8db50f4f05cc0dd81f9038a071c03d807900ce03d407d8bc51c3916fe6c4819103da15746f492b3223e372c12f951706460b6c39782751c4a5bac19593590f6260b22aec0051aea101c70594ef1bf911e670394872b8a1cb40fc8de9303e37f222fc34910c10866261938c8147542483940079c4e38a40028d75000e028c22f95550431117e00386f50dee1ba4b60845f0dee1ba437a96c11b3e028c0038e29000a35d4044855d090605dc2c3853f0b7e36d423c872f1bfa05940028d7502d616bc6c48775270216e408945bf82ee4f8a2aec0a3000e38a40028d75043338942ec94d91b69028e7148007043238942df80051aea1bd437b86e901461624b608ffb1a7a1cc42ae8d5a8e630134bcb45bf8a7e15042798e208abb38a4ab088990b7d13ce2fa85f72ff1084e5b180a51915028e10c8e25000e38a40028d750dea17cc2fc816b0b5e13cc6c498210ace064469e8047306205742bf89fd15ba33945b1888501461e6c12882130466372a10cc007000a35d437a86f70dd205dcaaa96c104324f8c6da4219800a35d42798d3d02ee120c2c3853f2aaa367c23c80e123960862279c4c30b5911e60d2845f8b5a130c69e40078dea1bdc37480072d82382c135c75b0b5d007e002816b1ae9001e22f8db504d6388c0028d75007a042caaa8e2502ce001c00f88810f5a1f1423c804f180e)))) (q (q (ReplayFast.packedGroup 6 0x16ba004c0050022360400480d70002109c33e866d00aa363406f8d4f2aba534426681f902e6007a02ac00500223604004805509860c8499240559b22004606b94b10021007e03486f700761bd40c880b10b5e5c1c89640118012001437a86f70be617e402d8d95020e007c002805b1b2a041c02c80051b2a002401d80d70be617e40068d5101ba023c6d7934100ca36ac02a801100a613cc23b810929a901562fc800d0bea23440ee4011800200146db84151b86015401c8dad03fa004202dc0050012017402d8db880bb001406f80eb1aa202b46d7405b9ff636f202cc0050012008c9e28dbc803f36e406f80eb1aa236bc00694d12682046c150801f000a36ac11e8dad00b20d249a193e50fdd007ea5a92b2801b00ec2fc85f70ab9002600f80e30102017ca6a84f3001a37ac6c280e31be2151c000841501b2355c02d87311b32041c004405b81c603646ab80051b5e00042138d6f24822b2c0d381b71b310036959801f01b2001406b800d047a4f346a8400da566017c032808129aa13cc002805900ba016c06b8001016a040c6dd8dad2df236dc20a8547089a565c42c800d21cd040e13a86750cfe551419481912a46586c3bb40b5803e036400286f71b02353c0e183948103007c04080e5000a36e407194511bdd020606b922f003e038c06c80051aa236bc27384e3000a019411e96f91b8636dc0268d810906035c00084270dea17cc2fa8dc10ada15246768a07224e46cc137837302ee1ca202fc01f01c6036407280051b72357c22f8dee803f017c69f80051a5e007c2ab81c51a4e037c6a094d509e5007e02f8d3f000a34bc37a80810ace007c05a8d2701ba514469a40b580a6001469785f90bee362406880d5005e01cc05a40818cea19f437b86ef0bea1ba4279924509fe45e404080b5a296541202fcd2b003e34a4081805f0a92000420a800880bf00146978d4900be0714693405f800a34bc06b80df01ba350469a81f900ca1ba40bc817b0e65007e0028d2f02e6035c0fc400580ba000407080db000a017ca868d2700ca08f46a58d3309c634fc20a8621003e34ac0ba8d2d020e02d4082844d1032536a082c4e31a7e14fc2a38d430906501205ac05f01c2007c695805d2a1a036c6938005047a34cc0328d4b09c634fc31080b50002105402680d71a5204142a38d43090604220bac00109c634fc20a873103a234a46a48549020b140446b401f81c2017c002950d00ca352c06d8d27047a34cc2718d3f0c4202d40268c07003d02d600085f30bea00fc05a8a42803f017c070801f1a7102d62ff8d30803f02d401e801f00be038400280db1a4e08f4699950d00ca352c2718d3f0c4200048978d310bfe075433a867f0dee17cc2fa8d3b079a11440eb80cf0ee6203c5ee40b581c2017c696800501b6349c11e8d332a1a01946a584e31a7e188402680010be617d469c912f1a6217fc05a8a432a3d02d602f80e1000a036c693823d1a6634c40fe80012a1a01946a58d29020a138c69f841500aa00e404280118022216ca44405f800a03a402f8ccd016a383a02fc0db00be0ea400285f90be64d046a9803b0cea19f428181752a7e017c00280db03de226c6ac41ef800a01943cb417581b63574000800500ca35942ff86f50be6353c0ba84831ac215a42a38ce503de2b7a0bac0db1a9e000420a800500ca35942ff805d01ae17cc2fa843f1ac253542a3844919da28144298621108e355421b82690a6a4acc04181751a9910fe06d8001000a016c06b843f1aaa5224310885910024d5221fc0510211002602c805d00110ea606d805f08ee4f4c6b14109a3664aca02fc05f02220014056c6f7047a37a202fc09100be04240ea80ac82134f146c840ad8122013401d912d09ce07a40a681e080cb1214656405f8122013401d912d02024f1402f4009801204f202fc13900b2017400084e709c620a4718813d082a00263e588550891001607380e9303a37646f78091278a37d2000c005294a00142f985f72ae21e5c000805f2a86002202fc005075217cc2fb9507000202b412c80650f2e00141d494bd021210fc6ee85dd00bd10fe0328001015a097c3cb825104c6110c02d8383087d110e33f85f30cda17e46e3949b292910fe2fa85f9049e0b6c11e95431ad634c46c18d5327060496864951480bf017c02d82510be617e46b68d331b8a06a4a4a823306920a8409240ad80ca00043cb8005075252f408494d71afe02b4a4a83611c3104969ce87e4815b016c08480051b8a34f46ea82db04b60e0c6fc8d93047a54546b287cb201a1ecc6d493830f82352a032c0010f2e00141d494bd021217cc2fb950729fa05d4a348dc527320e0c004806529ae352c3d78b9480cb53f46e2838300b6097c21f8d31178a360c6cb85dd034a472a004ce4104be3742000c797000a0ea4a5e9357021217cc2fb80011c6a0024a8381751a864e646d191ef02d6363a004c001115a38bc0048109000a0ea4a5e8e3501d239042f985f72a7235e401a93b90fce110c26380651a85002600285f328d21e5c1cb8db5113200046a18109000a0ea4a5e8e3501d24d5c6ff87a9094e530c0048da323de38046c787a50f3205aca9c4009800a0ea4a5e9357000236d46a18797072e22646ff87a9094e042471a80e900fe4e64a9c94f70f2a06a48e487bb015202b400482a1024a) (q (ReplayFast.packedGroup 6 0x1bc01e803b007e01cc03a87090d561ecc4b08a45051a1ac43e08a49089a1a9c49989b905a6048c1f3832f06165fdc50180ad22ea23dc47f90a510824954bbf840d143206942e38e568f83004c358807100de01cc03a93b70d1a23b44728897210602b48c6917510a6290a3d9c0150e12004c038806f007e01040398075020a1c3430b86190c9615a4344896712da2e1438b87b28d57004c01f80410d561f04462908310b2041438686170c96295438b845e90b328a43558a4900261f0446390a5300a26e48a3885913b20054038806f007a00ec0fc8933024602940f88e4c90b31a944e647c18d560a84009807100de01cc03a87c11492236c39e88ad13b220a450d8a290b7225544dc8859139a452447e918d2142290a4e6c07100ea01cc03788291436005451480130b72147c01d804125a616340c0848923221d6c26a49558026005428f870907ce0cbcbfb86e514061c5c8b88a42915b1aac3e0869d115923ae2dc97e92eed236e34486a513b222b60098a450d620c5c366850914511f06009803f00820414386861714b618e444c46ab807e010485788ed1172225c3e0870d0c321a8435547c1a15e239484188ed112e004c038806f00e601d452288990c721f02355c6730cd61d14150801300de00fc020807306561aac38686170c9618e444c9161149e0f8c90388da91331ac489a47b3815a49ea2b4c03f008215a2259c70509651c0e31c863b0f65159601d803f0d921b2c284830b0aca277222fc07300e201bc03a80ad00261d943588a5a819301cc038806f00ea02b400988ed11ca225c841918d0192117c3588c5d2f6a255c1f1828d2335117e039807100de01d4056801314121c643b483e307ce1f9c4e040c98026281c62e8a4e802b00548f9807300e201bc03a80ad002626344fa80c912aa42bc47688e523c2420c8c689ed0ef64ecc79a89ea819300544fa91f3131a1c0c039807100de01d40568013051a27c4358868d0e9249ec47688e50e2e225c84189ed10a645d200ac07300e201bc03a80ad002600ec01f8899002a273434a80c912aa0a34353844d05a627c44d5830b0d620f9c8ba88fb112e1b2c31c863b08bd032644c91f3131a004c06489ed276627c431c86b125de213c4649134819322648f9898d00e601c40378075015a004c8c688fb23c24bbc31d89f0802b004c00c8955002a1ac44f840198e7a06449f94015905200544f280c9135627a44f391f3131a004cc04876a802b22644f4882913ce47cc4c687070bd61c2c39e80130e6e005400c853f0e32148429889f118e223ec47c889711aa0cb437d85f5032227b48af8954913304144f5486d8616444242dc04719a9216600b80410ce60a5cb4e89b890ab02b49d9918d149d214e1f1919a9073048cb7f48298d4a00ec02084990b56135240cc28d0d4e0b4a407c9c1089a25a2400d59314051fe605281231ca90bc617883908fe7123493147ef808e48f23f3c2972fc91f9636d88c08f8302b48c693b314851ece9d98a548f5f125426a47a98bd6473a3d3cfad23d9004eb7280128e6351f42c747298a6a3eca2aec03d00821572323cee92d2e3d4a2aecfb12cb63ba2009c07100de00f44fb91f30eee25145ad864712de040c1e98013144a157451f872583f21b9e0f88ee88abb25140828a4b00e201bc2d58a3f03f207c42ae40139392251401e8015002616240c481a10eb63b72323c9f716b625140828a4b134e01c4037803d007e085c51f81f903e23b7a2e4c18929c515a6386929a8acb1aa4169455d94ba28fc037804100ea278428c84310a123eba2a3c3d1230d14f67298ee5034a3b6a287c1651e09140606a90052a49139e4dc8105138d117e9d989ec889b0f4c081444989125daa043c08701b21e9c9c1444381aa1b041fc830505fe1a14126976e887f17ac45e880324750ea638291de83df048cb1840ad83de02b404185b501aa0fe40a983a8886f269c4cc85b913290ea6a5981e4869b25bc2dd895c86435d2c97742b58d421c34b6841ef815a020c2da961b03de0ad4190834d0b7616f450a434d93f216e44ff43218b6a02b404181ef0032117459f42b5803211742da8a0f056a2cfc51242b58b6e28fa0f7c3f9049a0354a9282ff051a0caa0bac70f066e43ea084c43121010416388979882070a343539530816b014402786f9072902b60298051009a16d4360900529f1002e07182a725b61fe43f988390f4a5a7c00580aa811f17fc983969e810309b423d862d0ca9017e23a978680b7064c1a3930c80b31cf43a183da80ab017c555805508a249fc97985b50e4a016a02ac6fd0e1e2a4402c8ab915521c34558870b156e2ad402a86b12f7e23b445c91e10d261ba437387170e8e18ec89992ef224a299416e967280b7017c55586eb00b61594228405f80b22ae45578ab518e223dc3c4870b0e1a2adc55497bf1561017615a928480b7016455c870b0e1a2adc5548ab1231a4434bdf4059956a2aa4557870d15621c2c55b97bf11d621cc3878a9107b61bac35e87230e3e1c8402c85af0b92127c2d494e700b6567c813834f1e25016e5578aa90e1a2ac438786fd0c76114493f863315560de42b886470bfe3f5202cd04f20aa15c431d966e80ab1cdc553843123ba5f448d886390c7623ac228887325e62aac38c851d0a7a0d34958401f8d2a50b2008c5b32802) (ReplayFast.packedGroup 6 0x14cc4a6834d288623da1a6c437002e0ad429987610ad2255c1a68c5c8ad3564c15ac017002a10dc34685690c2a0ad490f894e856b005c24a8437002e0054358976711da225c15a868d0c2a185c27589b913561aa401d803f0082134428286c90d9a18e431d830b08a20b4c33d891b0c62048c271866505c2294436d86dd24d217fc4114665807a00fc0208e9f0bfe3a8230bc61523e62624479898c856b0ad400b4615802618548f989708c2b004c4b98437276e2394837832f002e15a44a586a900de00ec01f80730c2a0ebc13e98188c2b004c9074569886e1a3435880130ad225cc141920f10591806009803f00821b2c91d8639108a25f22b4c017002a10dc34686b1007e0104879830f23e626243a4953711da26e444b86a12b52185200ac6fd0e021bfc00a89ea8acb2634a9b89ea8a67004c037803b007e01cc35482913031005e00b83e90aca10dc00991f30a66262c2b488f722321c64c0b89d08ad3510c21b4533a3e614cc47b878922a61a644c64533802e159421b868d0d621cdc88c91590da61b6438c853313ca281c300856913f11806b46867b0522204c4ab4569a2a623b424690f50cd20604beb4533ab26159200bd1f3002625d42b29817002625c421b89770d1a01c40378017008201cc03a853312f21474b46890d0ce60a44934969d086225f22b2c0130aca25d44b991f312e2483c1978437002625dc8a988e520de1c0434694250e8e5fdc4a5897f12f215a44be96cf2fa1159621b868d09d615941f484371356454c472908311da225c380868d0e8e44642288719135a5b3c3db4565886e1a344d484eb87d613aa299c4370d62004c4bc87f312f513ae1449802886f27c4009898125ca2394841906f2e361c6450491f3134210dcc0b89c0886f0fac46c43019182040e8869766819323ec44b9780815b25b40828960802747cc0094015807e01043508618802710dc081894d002601c4037807300ea02b419589690192253c1f3832f2f6a23dc85283af04fa0054b298966802b01cc038806f00ea02b421b810312d2004c064894f07ce5ed447d91e1129a0cbc30b868b002a1c142fd803d0c361c5c31d86552ee21b9430085331e250326081807300de0cac21b80c912da253430b85fb00ea214c32a86ab12cd040e06483010c2e13ac0818a5a8abb46d48ba44eb80261ac4039807100de01d405684eb118a420c3b297b50e320f9c081866489d71a2c00986b1051a040c38185651479040e3ad8102819310dc30b921d09d60a34472908311da225c349801300e201bc0398075015a03248c6855d22e2293a2aec01300e601c40378075015a463435897b507c60f9c8cd959308a113ae30b8437243a2394841801300e201bc0398075065625a4056918d2f6a259c1f38853129d0c0618087450696004a22fc9a1024624ea226c6b10d950c0630b801500e201bc01f804100e601d41808917133207e40f892351f821cac2ae43018602185c00a801300e201bc0398075089a296c35880ad276618e427588fb08be45d438c83e70ccb283414d89c689d71a2c01d804123c2225c88286c92b922772226c3010d76185c00a807100de00f401d803f0082113431c8665051a1a9c96c82d30e561cb418581f9205a1aec009807100de00f401d807300ea02b4836824d0e4a1ecc40786b1127613ac7cd480fa2ea23ec47f8897108210340f8893b0d161b2a3d9c07300e201bc03a80ad007a00fc1f1840306120e4c0eb8f7e8e4b0054009803d0076010451b892d0d6257c47cd89d709be133a332c301086e005430b870500de01cc19580150026214c4a783e7065e5fdc8b88956889b4ecc180c6170bf60054038806f007a01cc03a86550602267c49a81230e4a28c2180c437002601c4037803b007e01cc03a8301129a269414686a7089a245c169898906160f9c4cc81f121810c0618080130e2e005430b8705007a1ecc52d89c70d1618ec1f3832f0dca199442786010a663c823d9c0130d6a1c5c21b8617002a01c4037803b007e01040398075015a463447d88f723c2225c3d9868b0c76441436486cb0a0a0c2c267881912a11ece85280150e0a17ac009803d0076010440783e7065e4954ada81811276287c911882913b50c0614b80130d6a1c5c30b801500e201bc01d804100e601d405683ed231a23ec8f088b9112e1aac52d868b0c7644cc36586c9220a08ec185850513ba135c18046ab802601cc038806f00ea02b48c688fb11720fb499583ad0e2e10dc30b8015007a1134407832b120e18ec899812304763c8c0e882fe886f10dc30b82170d560a84038806f00e601d419580ad002a1ecc9898a5b042e004c01e803f10aa293c8c698091382426c41c893a90ab004c9d9863925de22a483798051382214e14b83ed27e11ece009807100de01cc03a88ed11ca478484192ef0c722152355c2a100261d84037803f00e60c5c1958fc721523f3221bc2a10c2e004c3b0806f00e61aac4d2832b13420c5c3d9898b10521a9421b87c10076010426784d509b640623e0c99900e201bc03980750eb6245c0fc81f11f091ece4d0801500de010403a84a70862266428c850920151aae30b89a1002a1c1492688ed112e004c358915f28665a1c4cf4617802a004c01f80410d562674082870d0c2e15a44d289a10c72253438086b128651aae00a801300e2))) (q (ReplayFast.packedGroup 6 0x876024821c920f1a2c483496f8d2e55fa4b6d54100010a16025828492d31bc42b449678e864a524b0c4851a6d25762fc980e906f1adc41b4957892a534a4aac7052cf513b636084ec92a31a54bd6494f8d2a50aa4a6c6952bdd117e19c845e813f128404f47e787da1f9a4a5c5cb167d2516294975e82a30d0c0a8493b8e1e4a823e7c70f0f9d0dc6387837086ef1c3c1bb49358b8a60423f6c7050fd924ce39d960e925b0cdc9e0491b8e1e433a489c691286108760fe821c921b1a8c6eb49078d5e4622481d4c3213d1cd6387873491b71c3cbb148ad8e0e538a42cc6712e65215634894368e2b1ce4b3144818e2a1202429d6752b8d211601c926090730144a9348298e1e5062411c41f2ae101d62eb807490330f4484d48138d4a4282407c70926512006385875e8f8319ac33884fc8f6739b47db84ad1f611d1e0528e6a8e4b0f4430447238e56484227bd0bb285e4412277c4f709de1a1a056c01300a6456c05643758e1e0dd2381c01321da45ea142c467050907de01981f68db300cc06c87868d570e4c971838e8d33004c8358c108d27035436091ea8ccb1c8c328461789064f5230ac0e11c01180601a80331c9915a60bb93ba85bf0b8416f8fea8acb3af475b82dd1d89151e348827f061e0aa2273ccd1042e1c1c34b832f0506139c9779747115222cc837880d076a0abc0d38ad889cf334415086390f262f1c1a493b330350c86383828306424804200920c8957004c37991a722f912a6013802b0341117e38783cf06e110ce2358432887f03740718e4a864b1aa414980b105a50ad600986f92c965d7c0174285806e4c52069c15d0279027e14c80d3013d041632c874c818b0a6cb468530815b4ffc22e862909fd01d60b185450afe475c46b4073871e23441c8407181be0312037c66b0cf60b5a020c80911da1d3201fc68509a1004eaa480130eed00f61f891e2801712b4005403b8352068c72f40138eea004a018c6b32c49005638392d48027005451f807100de00fc4a281f903e2004c01882851ef1004e00a8a3f128a07c4038806f03f2004c4c2896f23d20c347c2875b1f1d00c600a8031056a269a018c015147e25140f8807100de07e40098985007a00fc0398a5d06520c4489c8ee113920d3ca8d40179f2a1d6c7cc401580de01cc1a5810500621adc038807507d2005c188843f05124dfc2068015126607c45164015806210fc14483e90d6e004c03780730652005401d803f06961a9c169867b056a005c18885330d16010447d88f72c464294a49899e808300c400b8311087e0a241f486b70ece231434595e30c725b4c299937f081a5c6cbda87190bb628c497989fe802b00c421f8289002e0c441f486b7002a47cc02080ad129a1a2ca49883323424dfc206889711fe2574b6985db2f690106018843f05120eb400b83110696041435b8691282e509c40188c5091256e4b6984a90a0a010419289d8808300ec02086a509a110fe8f98031002e0c441f4801300de01cc194834b0d6e005401d803f087e1a9c89c82d309ce09f433d891b0a661a2c2289623107e10340f889b2887f10fc018801706220fa4009806f00e60ca41a5894f2bb6117c483443f802e1a44018827f0622004c037807306520d2c35b8737007600fc020843f1f8e39dc7fc8de30a8e085c2ff95ab091212ac4c586a50f8213522a3c01300de01cc1948031002e0c4421f83e91fee00541f784e6887f00c400b831107d2004c037807306520d2c08280150a8e10fc273845f1265151e018801706220fa4009806f00e60ca41a589891226117e038806f007a00ec3ad81f924660ef4ae1443f802e00c4188801300de01cc194834b007e085c1404017802601bc03983290696041401886b70e6e00ec01f8041148a005c4e08547227226844b4827f0d2e085cbb28e6f1f923f1c21f875b0eb212ac24484d513b5005e1a58105148a1c2c01886b723e626843839493065e20cc41891a1069a4784439881d11fe1b6c49d89f108be4c641ab8397002e44144ed8829143e1dac51b45338d160fa435b91892242456221bc34f1cfd0d361979376864b00c413f86b7131626a491d83eb0ece200a018d1f300610ad6009806f00e60f54194961c850b1d6c7be4031802626040098977002625c400a8983020a25f4037803f00e60ca4018894b042e0c5c7e382818eb63f32018c01312e201bc0398329002a260c082897d0d161ac43838071007600fc02080750d4e44e41698973241e09f4342832f075e1d9c48691a10e1622a440d886f118a4c6409188ff072e0d5c88c86db002e4414bc092d712e9005e31c85ff0e6615bc29d4015802610dc3588017002a0ad4299834d12ee47cc4b88013129642bc476889710124784481806f00e60c943468745007a00ec018803f062e50cc3de86010c720a14140861712fa085c8408eef1cde3bb42149567023e5aaa1a6c2b5067e10dc00b8015069a5bb41cb976711e20fa4188920a869b0ad400b8015086e1ac41a6830f224a18e42b495370c2a185c2b28a192e16200230bc03f0082211230ac34d086e1a34358830f002e005415a976711da225c36685050076010430a4569886e1a34358834d061e005c00a82b52ece23b444b86cd0a0a00ec0208569132a185624c84d10ce65a322b4c98d056a004cb85981713210d3621b8017056a) (q (ReplayFast.packedGroup 6 0x184e3588283062e0f9ca0b845326f623143094a438e120cbcbfb4a3f80fe4a8a13cc27304f20dd251ec69d222928debb783f90d0a28c64c682492a4928b62c98450945316ec8418c5c8f530cbc3d44593849a164a512c3e7222e429c92a4a1f86c208c2243c28f090d18f607c82b9012a18f2232c04726e2119491b40d382ba15fc8eb80d29437178c0d2967c8b87149c2e194749433123462a4a158ce219e425d80952b01283e18b830d176d25fe2f9870d0df523c626c85b924e122361cb823b2ff9217e26c85b92e291f9ec0081232cd51d363a6874b0cae1b4c44647bd8b7213643b4917522924be238fc6a325191bf619b83708c6f05dcab445938d7218dc22b80d507f20c2414c8295139a00bc0a6965e89db0fac98d44dd84de0dc226cc5b911fa1da42dc88fd22ea1b6c2dc865f0b1a13b447e84d92f6a1d84a0186b70e321f9c2c984dc89db16e447e84d92f6a1d84a0186b70e3213b2319c1891185164e2dc97e889db2f342e887de89bb2ea48b88c5689b31ad4bfa445385061ac418b972d2b7102b6aa480ac874f06241c5c1f12dee3d4a0a3c3e511e104b6113914c815b13b405685b70b7233d4691829b08a20f94144831116125f540c4961908190466133967881f70cdcc0540ad89da16e42db85b5025a0b6c3ef8cf7192a1a3c284848d0d661ce418896d3118e23143c480ad054209fc4558323117a378c67c875b1be502b616d87df192a33dc284868f2da6231c42f967d01421234257842706221acc08c845708a61ae4b42873916d202b438f8146815b2da464a8cf70a121a3cb6988c710be59f4050848d095e109c8529147022603341d393d501f613fc3408685094227343bb870b0df6146c2c981812256078c0ef8c5907160534a4980ad2b1e305a1d3ccf70622044c3bb873d0d4e0e9c34382d509b21d6c4c243a7819a1a141478293052213fc0178c5901fa053426e81de828f146419489851bda1ddc3ad878d0eae4252096c4ed0b6a16e408982db0fbe16dc67b86b30232115c22986b92d0a12544ab83110e3e020c1948147074e04b45b486a9215631641f287770e7a42841478293139a00bc1c886fd0476305c45f91f9292504b62db85b904fe0a840a38cf706221acc08985890f7a33743198c17066e4374096839107c6083411d82e5212e2152319ccf70d220a841a4897f0c660e4c31c83ef2fd631624bfc6a10c5a518c94647bd8b6e16e415081470622044c2c485fb0f7a18cc86a812d182e54dc0868217050233e2096c147066e0dc41ba90dd025a0fbc1ee85310e251ef631c862d23fe0e4419b8c168e3f091c32786328dff4324ab046fd87420f5409690d289bb0f94089865115ce1c3c0f88c1705cf10348f388d882335adc35c8637047618e43ef8cf7023212544ab850309f202fc28282e709ba0a243a18c5889bb141431c86ff04fa0b9a08cc7df19760b6c3ef81192d6e1ae431b826d26425a1426e80cd27b613e4340898d0e3e51ca26ecc9519ee09b416d850309f61a044c68485029a51cc28c86fd01fa56ec0ef83e307de06048818c5882331ae499096b70fbe5a142c481190a0613ec4ca8423092a12140a6884d03bd04663ef86b90de25adc31b823b0c7202fc26e897f09f2046434284952256325462c828919ee142417344dd819a02fcb5b86b90c6e08ec31c87df0a0a137437f827d19ee0b9e18886b305ce447436746ff8a0a044c34393db0d4a1a843548cf919e233dc5b486ff0d661ef23efc6b92d0a283a276c5b90b6e16d43ef86b92d0a13b45e78a0fa2ae116c0a9824b2fe226742b644ed8d725a149d9906d049a45c422b83f908860354a9284ed09fe0a3434c47df97c633d452c89808c9b47b40c4864c86ab1a7405281890fbe0ed21a9c707042e0d548518353080a5c7c40d48f185121a3435983110e9a23b447288f121e2225c83788410f560b94b6995e32cba103420480df04b259b205dc0bb017a008c97a4a0d806600dc01c80351de6393c2638ef0941319642c649f18d2227c2503c6b50cc528161f3911711eb23dc85287890e961b5c47a49f7806600e4246868f24ca27da501c3a3066e08bc1c8816b06e927fe37183b493f3065c01749f78a3e59c24fac35724360aba4f8c033006e5da24f6c15d02c63b52009c013237127ae00994ba93d3004cb5a49e7802655ca4f2c01330251d76009875c93c3004cacc49dd80265eda4edc01325492766009945493af004c96449d18026514a4e6c013270d27260099078938f004caca49c180265b1a22cc01308b126e600990b88197004c06549b3802645123e8c0130fa11f0e00987c28fd3004c3f4419d802606724d6c01323650b6600982d89357004c60849a9802652624d3c013281d239e00988e68b3f004c2cf49a580264daa417c013105d2686009934a933f004c97e499d802648fa474c01311d126660099242932b004c89d48cd802623324c8c01320e12636009915a9317004c89f4989802644b2438c01310e100be009802e8107004c041455f8d6e157a4c2ce7b202612b48074983877a0f6a4c0c0132e8125fe2118531084213e24bec0130906468a4bdc3e92aed24b6387892c92271acc489407588de01d24bcc73924f125de11e82fa811f097c04745c98e0e17224bad693000125ce01b97de854b196c152455f8e32157a4b8c3e52451) (ReplayFast.packedGroup 6 0x38ae83185db20d138a624187ae9c13382412e82651fb9262633997da8237046c4c44e2787fa0792712cf8f0d8e3f02705c0471c15383e70790208d9f039c3674e2385de0c8a06ec0dd0d9d37660af8dd89c431cfc1dc86fa81bb03ac06e4df184c6096c13082571fa511a62348df09c37095c70d4e1d8bf21bea12bc25128da095a234c46908e2404270dc25d04ca3f3a707c4071ff91eb601b85ff08da52ba233c4671b511b6636c87ad2ab5017e02f841b27ed382e02480451d4d2e5e5cb8ca09c133f4412f90349bf7011c6fd4e0180a209a40414dfd9f2a0d3c7bc43f5852e0fd41844dfb808a3a92287cd510a1d37e60b0815f02ae3caa6f8d01508da402a6f7c107275537b6a3b877686df09bc13a836e9bd737ac07080e91cf137ae73280e51f1503666f580d901ca037c72340d99cd603647584deb81c203a406d8e489bd308841ba4ddd9b2a1ec26ecc16502b23b421ffc3ff03c91efe80c85db20251b4602680ed01051b3e9ae8ead1d750a16137827506e904ae09582850f7d195e36886570d9d2c6618b831116311ebe3d785189baf0c445894dd18d765a126dcc15f1b71037606e8eb09b9f3cfc2038f2e9b8f418c2ee90669b8301147554b2d854e2cb26dcc16302ae3cc26dbc15902ce3b4a6dac5f90cda1bdc96283749b5f03e428c4dad8e1a18426d5c6a72b020b4a5acc5bb0b6e2bca5a6cb59169936a602380350f0e1f14c1985869b471cfc39e87769b4319b433e84d09b3336647f8825b1fa1366612e82611f99095e12b8d9904c609547f34d9984ae3f7c12c8ff484af095c13282611fc9365e0b889e69b2b0994b4c4d93a57200ba6c7cff320621b1c81b4d8d98ea49ba6c4c51f11e13616016945e8a7b398429e4d8382b2055c7704d8194a648ba6bfc68f05121acc18886de9af31af42e797cc9aef16e456d4d6f8e760a2435995292da510960d08425005d35b60c0972892cf0c5c58a40138026259a6b5cb450ae22d1a6b2c68f112e218c25797910d91358e38493089ac317cc351868689571bdc2554d5f8e1e5c923c6c6bb25b11b7e39c8509091a1b3446391470dbe1e326acc26f057a0caa6abc2090df5355610182309aa7041c23780d29aa3058c0b381691dc505ee0bd85868e9b49d4472874c9a9f5fa4bf742e787ca0b9a6a6c4a5139935268d7840b02b2059c2a64d438be61864b4e8029040a4d926a0c217247647f49674d3d8ae231c42dd90389a771b04bd94d3783120ed48d288ca9a6b16f485d4d339f563c540d18f6a96cb1d8467c8b6516d534ae56e85bd15d1349e5e585bd17a1348e13f850928212dd62848b7499f333e42dc85bb16c133e65b985b716d119365858d090c9a33da676c0d503b92ace2848ab299ab31642db8c60999b3a6c7ba81a71e3d2f8e027805107252f76a2b81e703c203bc0414933913a1782362c0a50d220a0c246963d0312224444a886310124684258960d0d8a24ca5cbc63b19452e56028826d01052e0e11c956c970359a4b184b1f8d621adc58f4b7f91f65ed250dc863228e1e3c50d4b7d82463b6a5bac52115652db681c97b496cb16f45b14b5996b216e42dd8c0c96b330642de8c0e969b30a460f85b7182d2cfe382870918552cf63828602902f205c62348af9d1a3c440d48fa6802b00544579080965b17fc36a44e798162d7c2738c4c963b06246904295ac9a0a54ab5969c94e3192cbd14a07831223c200dc01b2aa606822e4c1230b9127fe24686b524c523ce852914703124fd42c7866713fd1796387833907a2179236ac8f3167a0fbc36a495f8a124cea47ac1f1252523ce47986d507c6257c5c18b590e162dfc5ba8a71167e07c45b6929316ca2e54ba88b97169a23ec47e88ff0d1e225c3c788412f02179c20586392bd523ce5ac8b810daa257c5c183f911e62c7236ac6d5167a29c44af8b8311ea2e0439e870b07ce2d6466a8b2d07ae048c70496691e1125962da89e091eb1b5459e88f516e91b564af8b830daa2db4b488b1d07d22f7236acb7512ca1b4c36a8a7112be2e0c2dc8be324ea2d9444e8c3d0ae22d624b2c33f12be2e0c5ee8ccd07d20a6c58e8b6512ca4cacb8788f7030233b45b649658e16257c5c18965053627045b290bf05b20fa45b68b1d0b26281c5be4ccd97020cfc6668bdc99e71c649454ceda28e232a5eecb5914e2257c5c18b7503e24a4c5ee4cd5a81205ac6034ccd92be2e0c1f4829b163a2d94b87908f16d931561a28232980f4ed486a8ab691eb257c5c183e7180e2d9447a8b9792be2e0c5cb915916da170c5be4a1b891a1a3c2848a1b0b21257e2ea895e98230a241f583b2980f301c47b878925ca2d62603c5bb0e3225948c693fd16fa164c58e4be38b722e5c47b9147214a0a6c59e83e70312593c9fa4b978f7a0f9c5cb4bdd85362d925e2d27510dd2e5e14d8b3c92c7128c4f4495f92be511459e495f96fe1dd45c0895f2c362c724afc95f12c6051a5cac5092ea22d325c2c5cb13b12d6eb71870f00fa09c41b390d2967f147c1f3818911e22dd255bc33707460dd2190c32f06410d1e1a38193078d2976788834f1fb1296e57e8b0b0a122b2252ccb89172e2d4252ac68f0a121b42528c51f091a10c49679225149e22c42eb8865095d293e21891db259d292e13f9410949321cc97f4a458d4a1a9c522938d0eae412a522c7571d15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49f43df82e28c83094497985850b064eb41e9822b1c4a0b247ea8e2b0f7e1b1c3208dcf1b523c6a14fc04d09c6527c2b683bb0df22674147829e8dff080c341c5d1230115660ee855903c50fc67598ee91e6639b437f88d684cf074ca04420384ce073ca3b82670e421ddc3958759216e160c0e481d104060fc2215c73d07a637aa1f8c1b7039e386a1e0d40907ad080e39e8099009a03cc28c868309c638a42b694c31d6e2674101949e84cf099c91780670e4206e40dd83c1032a066429380b92e5e513cac8842b1352271c34289e90eee43ec1028dab07ad0f0613381b9036a0f043ba83f08783099c917872b1956368c03c8721277a06ec0da87770eb23b4c37b86f9078258dc2b68ef10cf655ac6d68eab05a60cdc1eb4f2989f63dc49044ed38372443a133d55504ce171c05c867d2b22149c0cc87410e42116ec0889e484cf3ca439082671b46074c27d85531ee21bec9d381d309f6116c2a984551da53dc633e867509fd3b4e6d181d309f61cac22383e308363ecc21e8e251da61dd490893491c561efc3638407205d3b4e0e9877713063b4c35e8d251abe393427f4deb9ee2068212bc2571bd53ca61338e27a3b219ae2e884fa856f1d0c96542679e52072c2e884830e421cac713806b00f2146424a826708aa154c270866b0e7e1dd44c18ed304520adc37b83748cd70ef43bb873d0eb21a0c3d794c32c6d099e24180790a321254133866b0a05389e39587211e52072c2e88f7b1f061384ab58e27077a1ddc39e87592c6e06446da83d69f07174479481cb0e564bcc2b686f90a56072c1de83f90722093c01281a09ef71614241851713ce020c2b680511e25099e241807900d615b437c839104ce090c75b899d01261eba794c5d11fc9119e1648f831f263ca477084671f1139a673482a71ef53f9eb7495bd0b722c627f2c15303c9081e9fb820727fd3f8e5e385bb1775106eb0993c90cde106a7efc4952bce13e2341d5cf03221cf4328809306da0f4c0d044bf86d615a43e7866f0d0612fa79fcf3f20e53f0e7e18e4d2fb921ae43586029fbb2d9467c8b7a9fb70fe4a374fd9858e41fc03c82329fab2bd45578a2f15362a147e9c68b2fd5337666e9363236e343a7e8d119224211327e1ce4d05a619ec27c4c738bee17d433e867518e53ee66538c970b7a322a7c8cfc31f221b1c7dc4fcf8346369a7e6c311062e2c5a7e5c73d032215a21c3c1e3070e077a6bbc3ad06224c3453d4b599aee2bf45ac8ae69aef34ac5ac8d769f933c3c7d281a31ecd3c7e7ba8f1f03463efa7e3c15f1e0d0a7e8b1829e9d2f3a5c7db4fc58e320d32093c4a1024d3ece7108e510d8e389474bcf1b03523a5a6eccdd90ac908ae115871e9f63501c3664faf8d161a4436a48e1804a081c4704fad8fd20f7a7c5c3dd07b60b1c1ba4619844a18627bfd39103bd39467288fc086ef1fa41bb417d82fa161a171ce2105c5112e285844a9eef48b42c34f718322194225cd4a5097102c6058811b1e7f1aa415d86869e6b00ec90a46cf892a441a06ec6cf01b93cbe74e8fa49cab0b04af44e499fb6392478d46479caa191a2b2cf711e36068c7db42e3930a2b0216fc2df0aca0b8c8044f2b9e363a5c0d38f7086bb0d749354f238c5a0e42789c6f907213bce7c28ef31ded3c1669285688837133c9f0849508fe240c20d84f89e07101c8004efb892a1a942694ef3835239da778c4cf294a11fc328843903425b2cac892989a5f1dd469783dc807f19cc01f4eefa94a3b8a21cc4cf004e126c21c4eed805a14c274ece8b034a3d9a728cf2103523a72710ceed1f1d359e6b38fa88077388401d81a51ca13bb673d81a91df93b8e336867d09993b7e2008f849db319b433e84d49cd739ac7d44dd9ab861b1c6ec4d93868a0d1c6c9438987120c22769c3bd07b93b46027819913990b8e1718fe29d8b16642d8411b8dee1bd408d4ebdaa2636ca75dc7e921a537060238dc09d6f11fc20f939a9cbf0aec1668687012a0b1c24b85691cbe0f6a758c405205138a671484ce9be30b0c9094deb9bd637c47e2825f1fe93ab674b80871d913aae6af80e69c3738944298e1b205d38967128fb69cab48ac76e81a51ca93a3e85596369c4300ec76c4d679d1e06a47894d2f9a5e1bdc33a96c1077a1dca697c73f0df638841e095d09a5b48646968d2e856f1bec15b83250fd134b66b38d29034634b2753cef7080e3c0a74fce9f07b53a9672d81a91da93a8653e850915092bfe2038e7e8c83190c3208afe9d3f1f0c1ba42df85be15922abc5572471383e7078fa09c6b38d47d04e9b816202cc08a42d78cda19fc16b43f1a8120fc41ed4e798cda19fc16a4e6f822a02da735cf850d8e3e82732c671255937e6335973c9bb33f047bb81a31e410b266ec8df8856f0adc1644e618d52134a72fc7e906e9395e1a087029c9f080c11b44fd931a13f21a7cfc71fda0d3c77b43f187e24c5a587c31706222c3a165c2cb26cd3936338968285cf0c441734e4badae1b3271ace352041386eb5186c71c3537f66fe8ee49c930d3c8174e479df63fbc1a78fca9c771a348b293b69c7309bcad883229c3b0af419140e78fc64e8470e40e381ce038a71ac403207537060258dc09bf337e4767815b1dc5386e2028407205537ae6f88e1a81cf039c6f540e39bd603ac0718e6a9c5b00d401b80331c9d) (ReplayFast.packedGroup 6 0x1ef2110cc67044231da184c51f140d0b8e54a8aa915a617a453f427ba14e13b2110c5b918bd015e49f8981151500860108057044209ec0c883230e5e46b42ab427b80ae17cc01085f50b064664a2882210002109c897877704f639542d98e451c6e35146de9085095a32840f88ac284f70004213867d0cda3684266908911ad08861108775004203fc24180570dea08842e7964b135a558c0008427225e1bdc336858512fa09ec19287af0582028c15bc37507c109ee4c1955505090886010848300ae03fc0008427225e19d433e867f0dee19b43bb819113d255141918e010eb61ebc23394d106ea2e341844057856e1dd42e882e3056e1c2c39e827b04421b0402b855901aa1b0479484fb09fe1be402984a113c908862c18585004209ec15b873d28a20eec385856905c6395470e832305861cac3979113044203c470082b305f6054c26042219e5213ec2ad82c9088e036422292f31c5a14fc71383e3070a382c1108e511d2e3e6c23883f1172e1ecc704879b0f9604fc75243f18bb60fc2110d3490442296c7508509158a14cc56142e387760b8a21cc3e907ca2ae21f6c52730221684ac88d4d21f50d7635d963685c7160c15b827b00421a94395835d05820af438f82e286bb0adc39586a50b061cf413d80210ede444c13793a51ab20d7421c806707da089c4ce897e87db09ec01082b70e561cf42c186a50ede444c9d293c90e7e0f5c14b946307da38e23b7c2e328c2504c01394a32bcd1cfe70e83230e3e0b0417143bb8eb60ada171c2e309a50ade6f680210776540c13a80d50646387402687770e7e511415b85691d3d0eee01094510ba209ec1dd89830e1e1ddc3b7873f07b10efe0ba83da85c7125cb23427b8042120c9ea849513ba1cf4352827b09d237c4711427b8042120c9ea849513ba1a94385873d05c613947ce8df10d0e0efc13d83d685c7008424193d5092a054c4ee86a513d21cf407f8a1f135625f413791130eb60b8c26a82c12826138449a4a1f80d6014c5f08328942b15b437c97fd03bd0bb617682f90d0d27a6835976b261d27764ee95630eed2776010848327aa12543bb85cf056e0c8c96883dc926b0c8c7118be0856f1cfc3b78df0804300843ad82b70dea17e42fb89dd0e4e16bcb2589c891af5c8c2d746bd82a62f72337c66f0d02134209ec8d7027a041c76b45c5931a58ea260cf130ad90c9687185ae856f130439080210eb616cc2d787410a4e43ec4f497bd0b8a24d469782b707b6357c19286bd0fd127a68548020898300843ad85af0a4e2774393964b0e421d0432882b721f616cc25e84990982160c9e981990ab20ad43f48209040a0b4c9ef49dd80421d6c2d785b32f7a1dda350c6a12c2525164e6838e8feb1b1c71b47bf93ba42d2381c269226d143e0af850e8c271a3c30946ff87d2341a2abc5571ee11af624e8d788ca7057c6db46418d0228522e9c271143d08ae329822a8ab312744a2455597c61c0a2a9c6b32c4504a601a812881970fe406541f781c207da294c25d0fe9133e6be8fcf1b7d12fe3e288d6896f06946a243d989f63ca427f80530f85090e1218390870f025479f427b8aa21c4a010c72f0041080e14d81a081e70e8c4c140cda9a20aeca4f40b1809601147634021819a080c9de80210b0a1cac058816b0262043c3bb873f0ba65b9c78284e30ad902c606683872aba1c8406683870122013405880f300423bbc13d873f092a35e486894450d7a154c72f8fad21190e1e07980cd277a080c8c040b1819a120c6d784b701e600849de82030b0a09ec39f94450d7a51dc1c3804d09c6024436881d5016215b41ec86f91bd226721c3c6bd2dce156c281427b80421dda079c0210ba61dda010c5d1019a4ef407987550e560e1caae8eef04f603341dc955d1dde160c2c2873d0406156c2a981e10df6534401084951d350ee61ea94d084f73f7c2c285830da203b4048873d20fe3adc13d97490df50e1e07980cd277a080c1dd414f945e2262010c3b907ae0b1c059939b0042020c1c2827a81e703349de80cd240a120c6d784b7128a17443aa87590e7a080c079804f0aaa156c0a783870ab20244006802f1aae527a1c3c1d5070e140c33a86fa81e7033407c84670ba2080c07981de88cf05dc99983d5014503ce24184e9009a36bc25b873d01625342066c0cd0e56119c0798d25097d119e066872b01e6349420ec73d0ad103ce066820309061074426949d01e617440b581de883b0334233841d097f05dc9998131021e12fa233c73d0ad21076a528ed888370b4c1bc97748777174427d855b03bd079e07781f8819b080c066841d08360eec2e884fb0ab6079a20dc0cd083a368c2e8841b0e42080c0e181bf09f6014c2a9956b13320ee423387770ede13fc3e183da88cf070c27d80531b461c840df899907723dc4391871308ce0f5a110ce490441119e3ac8467245e01e49d0446785a6393433d84fe883b32ac06643bb81de48ba171d4a328d214a42b6411b899e046c730429fa4fa55ac2b640cd840617448a780cd07fa1dda110cf1b1ab63d1a08dc41d2945033637f81d50ba2080c06a80d1019a046a02bc47f00ad046e026811b0eb21cf439086470b061cac2c28083053e106c071864104420eec17d83b901c6191c1718d7708cd088602683d70e262adc110899c85c7191c1dc86fb1aee)) (q (ReplayFast.packedGroup 6 0x1c6489e49e98d3227a452d8a5f1646319c18b962e964706242298cfe94bf02847974a5b8d3227a450f8c5b18a230e450c8c66943f0f9c46191a111fe287c3098fb92f69287e674977919fd27a659d8b6b16c624d61f388928cdf19bc49a414f829e2be249ac4df0eee18244b888010ce21a9449a85a70a5e503434c8fc9017604c474e8a3f20d61ecc8008b4b062e32924c8d0d5238d24d649a87770c12137c4b888010d4a1a64ad6960702d61dba49ac77709be25c440086a50ce21a6449a85a71f9214bc09a4935a9ce56b4b0346998d322aba429c3e710a6230c8d088ff0ed25ed438c8ce890a72de45b18b2b0d621cfe38c8a248d332bf457c8ac10c2629ba26fc77709be2004339910089bf1ddc304885309be1a646308cd518b231b4626857122a227a4620469989be18249c986990e7e1c3c3af86a5126a314c6218c5721f230d249ac93518962864619473f89be25c430488010d4a2c8a34ccc4f126a311226fc6091322287c52d870f275a1d7c34486a509be33c465d8cf7192a43e42da873e89bf16dc49a8b5f19b2321c14185091afe0c5c39f86df20962f1c80086af09be1a649368cd694b726443048a5b19e2305c7d2835310021a9c5b44a5b932224d48d58ad8943f331449a8ce2932326444f4c6a5100127764f4916a93230f9c3048971132227742dc84d92292287c52d90bb16a6184c65c4a5b87ce2d1c6488317207d287e1f384d910fe21dc8a485b906921c64bf791ed0ed223ec44b8a1f126a28ec6414a1f8e3216e436a8d6b168a460c38289e985fa4c9a4eec3e7143e296c38c85bb0ed223e443989dd24962d543098cc093bb0f9c63d8b49193a15c418b903d2d2a3ffa4c8c3e70c1226442dc84d9229227744f490bb0f7a2d4cc048c0093d30f9c52f49dd87ce13648a485b90e3214848f6876911f223dc85289dd0f5224d45fa4991964a296c1f387190b761da447b90a513d22cbc4c8861318392cbe1f3832f300a1c1cbfb8b54964b31ec5fc8b49193232242b883531f451b8619786e096472c8c59b8c5718a62fac18b8239842e400411c8fd696472c8c592848d24c61ac435a86b708a2164c5d44b2598762ccc61f8be718e2572c47d84511012164cac18b9a9647317c6278c3716721ac46388509224228f256bd37f081a07c455e4a5f968e3244646958917ed296e6708a479912184c5b04a3bad5e226250fcd031932184c36a47a98e761ea24eec9dd17f927a660d89ddb00a1b524d6c57122a126ae3588d2093232cbc59288d7164525c6385980c926b15c482748d78a1234f2429c5cb0e7d1eb66f093da8edf0cdc1d1974f25c11d2e34686b126e91cfe8278fa50bb2414a2f4c73f0bd217642ed905e8e7f3eec7df85d71f6d1b9e0e981cd281119be0cd89908c930a3c01745e9a0c21774832422384465b8a2e7c5dd206515eeb0081d3250d156e9c98c688aa300043d688451b9913b67cd836d1e3d135e33784d72c6d13067528f32894b39d477a81a91f01128e78a8f6b034e3a421fdcca7014a2dea1f6cbfb1696509461c422d90a608b47cc43bf82a6590a15acc6707ce345a116c8531d625a8a110c00108da118471940578cfa26a4894400b856a088402b872f0e56064400085f30bf216141169451277a07e4655807921fe08cc7228df51a8a38dc6ef800b1ba508b615a80570e5e1cac2c194c300425284897822c856b1d6c110422d800200e42f98e451c12380c6de846d210a05940028a470c91088611080570cea459c3bb422184421dda02bc3bf00ae0084116870b0b0628ec87d83430a4e1d044ae85c72ea2054c85a89e1053e06642ce82b4877f0efc116c29b04590eee8d0857a8613013402984fa845b08b43ba8057004233fc6658af918ce062428f8d1707ce1cac1dd422d80ae00846658c671a2a0fec3bb40578536015c3ba8057044308b41ed40b987f2502202bc777004215bc3ad8057216e312c66c83e72f1a330426c878f187a2b5202bc0572f2a260202bc4a30eee1d6c39e85690e1602e40108323070a0f54a2880570b8e0fb202bc02100ae08840f8830917823ba2251c7770eb61cf42b480b90042128c191802114be2602251c3d528a22c2c56b86e687f71c043a588e520de0fec5ec9493045a309205cd549017108b61fe822c88cf39a47c3445b83e22b320a5c7370e2e497c8c6410582960f9c2dc87bd2fd223dc2c68789020910feb788c38883b0f94bc743f187f208b21ecc3e3045b054ca0440b985361ddc39e875b0e4208b429380b90b8e1294251845a845b1cac010822d15f2319c6658d1719fe0f9c28f81890777594447b915907e108b63bb841d0eb61cbc1ec83bb07aa054c389833721ba2adc1fc83910aa21f7c11690d4877700842b78057087e5e346258cc1187a0f9c1dd443f8042015c0f8822107ce0c2460e832f02463ba477e8f071e2a53a491793bd01de10fc1cd81bf1d460c1c76a422184422fc42e8976080af015c55a43d98eee1d6439e8721083a1d6c39780210ade33645858c771a1207c40c4888b0b6a119c1ea8b8912e22f9436080d507b258dc6558f5288cf2c2c56b8c312c2a3bf4197840129d10c9647983e70649015e1f38aef15421ef419788f7214a5e3c02b43bf8b8e438c0cd83be888b0f9cc0290a70f790fc6979940287771e3c26c438587ce0fa45d4432591ee) (q (ReplayFast.packedGroup 6 0x25c9e8832b06521c2c08a8d8105d90bbe6748d17056b33fc63382b511250bb61e986a703221cf4215963705f25f82103ca5d204907868bc8322822b025c6c0811515fa2b7457c871914a64f4419481e1219a365c4a541e1959e1ac40c0819b2aaa2abc1038afb0d1a1c04be94115812e36040f08a5327a20ca4866816b022a1ddc3ad86710a7a0fe4aae81e283c334bc04b8d810eee1c84be18a5327a20ca419586a703c22784c068d592b4107860cc819b0e82166c2ce97b105da0bbc0f281711eee3b4208ad18b0b49025e08a8d810ade168c04b8afd15ba2b3c57c8b5915d21ac438c970b227a1d9457d88fb11f223dc47f90f110fa21048c1813903c2077c1f180bf15821a9439e8acf15ba147457c8d810e5e1cac34c875b1a9212ec5fe8503293e035413e8a8506220ba2281cf911b1e2f8c20387a31eb912ee1dc94d115364cbc38486e1155d025e2d18d810e5e1ddc04b867d22621d6c72185031be90d3e08985ad14be02f46cd84b72951025e3bb873d0e421cac39785a3022a4f445298d810ad2025c1a795c31e3e1254281434f8eee1d6c29e84bb098e0d3c37c90d30d322cbc281934d16990d3e1a7869999323e9a1a7d2110e7a140c389834e812f16b4ae186471e3e02dc04b85028b470454be187770e1625143d986710e821cbc39585690b4519c62d5959c8b472bf456e8719159e147439b8a532f8615bc56085a30a5a10f49088af52d5a1d6c3f692eb13a22a6c1978aae8b47168c2d4875d0eb619c473286988f671ddc08a8d812f86294c9e8870b0e8225142b487b30b4b191c33885a48f671c2c3ab875b0b561eca4a2c6f51a291ece395872f0e8215a429e80bd016e19c4afa8027004a16a46f3843d0df2434c3f14115aaaa06043bb811515fa2b7457c86b10e32081c55785a18336348457442078d620f9c5129119153623dc85288c314de0f5439792ea822b1ddc08a82071b02294c9e8870b0e7a5554397872b0e7e4e441b685a10322603432884d2840f04543bb8d81040d140e3d98b8c840f2e34385955527a2294c397872b040e1a9424a85031002168471087b38622279cbb58b828b43024c215836c8a071254352873d0eb644c432884d31de62c8c4f344d38e7a024c1b684c70342484489c893b046a3bb40734207aaaa16b49c8949d1f6504562818d2f0332066c3bb870b0e7a555452997c31b021cbc395873f27220db433885ab2e1a1a941ea85a12b22278415d86f9022a120c0668587040e26ec850817109a6349a39fcf9b0eb622ba281cd2f0332066c3bb870b0e7a555452997c31b021cbc3958c752b2227843d9970d0d4a12642d086f9022a120c2c38207137605c4281900509a64284bfe8d2704022ada281c1cf1289134e352873d03020794802850307c6428435697fd04760804889837509a60c4439f8ccf1852341c0918f008e7f1e2c67384511f8a308a269cba317262f2c39f8bda822b126408a847f09a53436b8490a718211eceaaa9391293a10f47108e511d2e1c8c3638d0d1996329421887b31d2606a478b4c759a5e06640cd873d2aaa294c6c0875b0b565ec49c8949d065a359c7798e0f0d8e33a468b8c750e32599cba24681a7a21a0269ec4071c0934bea4b89a893cf3f7418b8b8c8c1f183c1888b828d03294c2c389e72f89183e57c8ce91a2e2e3434044d38932166c2968eb70882491c30784d29a4f33a468b940318ce2f64612871b069923562f688d52c4e1c5c6754d158dee26a4b6046d9808a1b62123c2472a8d0d3e5a680e7069d1a066338cff20fa2f6233bc6770d0213fa351c6a31965341eba68d129a0734040c48c6899af0fa45ec4ca18d721aaa338c7410ce219e424c95f499334094203900297c739f42038e82928b2f8c4a24c8d8ca636e47734c1b8002109c6d04033806a00cc72944379ca610dc7384c01ab7e551413bc2770e652ff600084271db12f866c28d4288fb11f46b946a188821a8493e438fa61e1b045f042f185e20e3a5f3c341071d090e37c824297c301f407f832b261e4f1c51f4bdd90021dda5e0d4672b1a13ec35c852d06b65a6a5cacf9f1dbe3e5257fcaff1ced087eb648f5884170a3c3688b95043e082a5cbcd6b0a122d742b88b66936726cc8694b8da4de345a5c1cd2717b52cbe6598ccf0b7a32f2351c123181d18663518618964b3b049c48e848ef751a43bd90e4898b03e4262938c943f287c76544c5a50a1312591cdf91d1d287e76485dd1d6527a6a318d552a4925c680c90170bb23e3a26fc4df20b51c5635296ca81930324bda4673981615c460b466f8e1e4e8a2cacdc71f81137e82c85d91f5508e6709877709be19bc4f4897110021a942ca86091a02345c6678d0f194e2dec18b8431047217940c095fd129a224443182a50e2908e65bd8d0f047230a22cac9e910021a9433989710c12297c2ca85e5123600b401485310f9d165650f86b1062e55e40c095ad0b29287e67f8ca51a1a332c93793012449165650f859515ba084c74545958b7a165250fccfb1832325c57482171706400250ccb7916d62d8c50c8b4a8b2b148494f8663100623dc8a385950cce1234650923b17f527a64b888010d4a27a46348d011a2e333c6538b7b0d8a2bf24f4ca5f14b6287c0c089e894b7316c6288c390ab6319c52d8c4694bf2de45b58b6316ae3f745a58a5b8d62) (ReplayFast.packedGroup 6 0x5acae1875b25ed0fb614488f7214a23ec40483ed11b2583459541ed832207b4245d3ad0e26165c24541edadea0f040f6448f891e141c5ec8b1b0c262ed2283c48f2e260c8c2da87770e161c64b7a83c10e7a025c283833707465a9c88b88fb21e222fc9a2823b017e4ed4bfe8391178206fc0b584851b5e3cd2283c5b5012e0f5c7fb8de51ffe59a42a28f39039606fc0ea83810a7a4e345e0448f8b6a1c64b7a83c10eee025c2478bbf0a3a122c88b8b93097223da247c7770b6a5bd41e0809703da122e24f81910e7a0f5419b83a32d4e1c4c97b92510a5e05ac86d839100d228fc4ed948483db0a2438c834d222e30944cd899717f623ec18893770cba4dfc3478897081a0ccc19a977d08123f44b6981ed03d6123c24582650a0e4362391c593146d1c364db918d1459030663487190d621d9447f884111ee451c47c887d11f6225c8788521136226d45d196f5062231246a4855d03da1634333865909260ba4b6995e31bba0302370c4471a7518de10980a51126325a2eac1891a6e198469045a3878216865e88b1d179515366748c0f19b61ac40c48a2489e30fe41468a312ed512ee6078c19169a353a21ec16b156d0ece68b8c6717b23f14612421f8e1a5082081c3f92e7d025e04b85d5020507264e094468207072456e8acf0a3a2bf438c80970b6a15bc57c86b10eca23e443e854d0272040c5378115155e0fbc3979316822b0c5c38c86b10eca23fc42088f7214a23e443e828307ce184c22983b31a921e8c2064103812e16d42b781c915ba2b3c28e8afd0e322be435881030eca23e443e854d27a2294c08a8d811f96087c57e8add0e3216d457c86b10eca23dc567851d07ce10f49d68a9b09731c24370443d95fa0f9c0c88add0e3216d457c86b10eca23ec44b90f1159e1cf4497892b0b962ba42d693f3227a498c54283290cce196418895e321ee5b4c3d58d8308e2096406f80c68207072404b8afb159e1c0457e8add0b6a2be40818c5c843f57ec55741c9822a36040e481130eee1cf452993d1087a2dec10f8d1706560c5c2b495c2843f04543bb84b90e6e072421e8b7b27a2294c6c08d1706560c5c79a821f017912e60e4843d0eee045404b8b7b18d20a0c66793d114a616d46c08d1706560c5c2e585ad1a02340c35292d31e9e18dc448803b101257fa21ec1c9199e1ddc08a80971b023f2c21e84b9275a30a409185cb1a063b7221ed3d114a610f225cc77703921cf404b85cb096f31a466781130b6a16b46808d0327e64b4c5ed889523425972234cddb1b790d3e6de84b71b49095e38c871719cd072625d81c9022a360404b87770e6e4f44529843d06564444b8995c31b02025c08a877714a64f4421e834f0d4a129c19591110e6e1c2c3a1872f0e561d6c39093eb1276130c26394d1250a08c406e82570b460f2450684f103b2370416497131c1e11a4063443d8e6e1c2c2bd83d303224cbc21e872b0e424facaef9155098e1f8c1948de683931ddc39e809709764f4452981151b020724195834f092a1a9431b85a11002191cae1872f0e560f5c94282ef2dd21b041c384b91b6918de9e88a530c6e05dc7f080a32de516863bb8d81022a12ec04b81c9069e1a94529873d0b421b0406a87210b47130c839855701290d3e9e88a5306561cf42d680bd0c8e18dc0bb81310e5e15a4391802904660d3a0e4c73d27a2294c2da819103924fcc1948fcb0eba570c2d182ee8ebb3f2c39e819103924fcc2d0d3d114a60ca4177821f8e5e1cac3ad87210986087a0e4c1910d4e1cf452985ad14b60bbc2b481c90c8e570cafa83e706221b042d0427b87d609ec46c473782ee4ccc09883d1021e4cda21ec57b26661c2c1e9872b0e424facaef80b72212009c89c843d0fc51c86323875b0a79087e7358ea70346087a340c3d326611696acd8b632fde2daa2d1c31117462f446a78bca8b432e8c5e8889317950ad615a8ce887831ac49824115822a2bf456e818115f21ac42d08115155e2bf43588add0e32025c0e681d303022894a048a9a822b12ecaaa93d114a6025c0e681d3030216d46c0856f078233ac68b8ccf1a024d44969888f112a4524439881d0fc2468447785a318d2045468c957d16f60db419583171de60f445d38c28822b4c4c34692bf0229168ea048c2909a70cbc3f392548783025caaa93d114a6074c6c084d30782168c1b6832b2466444471096e919ad168e3bb859d8e16140e1e9980c8783134c04b84bb2aaa294c0e681d31b02140c1b683c12c0d140e9e887770e7a1c2c0c886a70e5e58dc3608ca089a7025c25d93d114a65f0c0e987270b5a1a9424a85030326004c4f5832909a60db4a23849503a61be445384d1090648842c344d38e1655541e991550e5e1cac2698df88a0707340c085b50a060bbc358859d18b63484628459da812214a281c5ad092a1c9c352870b0e7a4f4452981912ed60ca43289637034219ec049875b05a912ee2e5809685db0f9c685917482e34ff4b9096c4822b30a42bd8b7a812f55246c0856f012e04541768add16b22ba40b88a5327a22bf438c8af906521ac4866866302724572176c115012e36043bb8a5327a205c439e832b06520644866816b27e607262d686471caa3f220b8c2ed02e2072434042ed94a6025c9e8832b06521ddc0c8870b0e7a0454176980d27e616b2176c77714a6)))) (q (q (ReplayFast.packedGroup 6 0xfa4aed40c1abb245a438c818111b63484060820d17a2151cb90971a841f0f44a1d40c58eee00641078ce9181e07bc9918b630d461c2c18b83ef067e2704a239221026e084c126829700b6495c062802d2caa08dcb808ce4849b2d8c674831717960c8c17742138b5a084cb1a420f8eee00641d68719049a0ad451c8a351b1a309467f852126462de416c84a70d4a10fc3b288fb11f223dc4048873103a451c66587090246358c107853925a6498c2358417030e061424480130ef22f644249583086910fe1e083ed892a004a16cccff0a421c646529275091a200c9318661078221b4b0642b5849a1c643bb80190d62095c15a8b4d180a2cac60c8765227a0c5c47d8d2124c62fec404866709121a94adc81a5002631245c942b5856a1ac438c82d9087e16f4290866311f623e4404889710e60fb434886a50d624cac895971304fa1a1422686cd2b7248ec15486390a0a028410684d12226109c6b18cc687db2d5c384812325860cb41f7932b24420c8cb8983ed163510fe65e8b6b02460c5c1f7833f265648841918bd107db04dc177c3e91df10b662d68a19062e04cc1f7833f26564884191813709910ad63588181056a348460c42b58d62060406094e703261c6416c89ab142e27ac38594470a621084b2a82b519f641b4ae58cfc85b306042d68a192b5a348465e87f9192d0ad65b58bd119f65c6cb90958284af1ddc9918018849b00643bb81ef87de2704a2380b505b107b61e99168818334845b540318336515c4ec401980321ddc6348c670062296c62d8c6918a21ac493184890cb2199c38c855b0eca23ec44b88090d4a0304bb58b3b062e226442a95b90d9a18e410680a10a0a444c26894691a7500c600c877718ce314404b8031167607b43488c69062e1c644db83a32d4e18e444c8fd1118a0f8cb7a9083276a24b438682490eb625920f6cc4716760c5c385873d17de0f5c091970d1872205c05285f3170100c63bb8097032200c4087d3ad0b56122a018c019188e2fbc3bb819118ce31a43858c510a3a1c6439e966900621a9c0c885072de900c609186a70e16446447d88f911ee225c439881d0fb2358c21380310b561264b8684d51e2a0b041fc8efd06222e8a018c42702461c243858c39087e1a3c94d9211041a18e41ac844d2f02101c25681b28033025c3bb80190062345c6678d0103de2dec3628ca70d4a07b418b870b1a06044c675873d07465a9c3898639021e1d6c12683f907da43b4211424dadea2f6c3069610821f0e8c39e92f7021e24b486d81d307f24c3c7ac41ef9a0633ac089873d0d4e07b49d683d5096e043e38992f7021e14c40b584a91e4a3d942a28f6883db333c680870b1a0633ac9a881130e7a30a438481232cd207b45ed81ef1a261aecb1b8edd0eb63b6a0f7c709065e1cec2f6871b11aa1fac3ed883110361f9ca3d4031803207bc1f382ef0d62093488c97b504ae1c644f38b650d72280466d859305061a4431980310b4109361f388fb11ee23fc4049147214a21042d241ef8eee093435280190e7a06440f78ce91966336c35883e72eb20624b2888f722325ed436e82570762428435c93f3106620d413e85a10c1e4524ad9855283df1ddc0c8824d00321cf438c81ef07aa0f9c177889327e60f9c88c88fb21e21ac45e88311117e4bdc19b83a304764f620f7c2ef03de12ea126c777003216b415a824d14320f9c31b8452849b4eb425d81ef140232cc66d854d1916095cb2c85930b4507be1f386b10e32446451288f703120ecc65e40198032333c3bb870b012e345c0f785ab09325c341268b7b07ae0fb434896f517b61834b5795e28c1b231c46790a5100a2104acd424d8b5633ac28e870b02261cf49d68c290e1207b49f98bda83db0cbc39d951b292607b41cb88310d162354687821f1a2507be68b870b0e7a329c347824d16f60fec1418317055a203446781ef2d4e18e432b95e30a0a599c5ed41ef87f6333c0898c2907ae59a40f7424d8226122c61486a71a2e329c347870b022607b42838bda83db546caf697ea80331ddc04b81ed003233a465986b10e1609342d584992e1a18342d583e70f0a4eb412b8c0f144a0cbc38481810dca146c863424d99d2322c309978916c500660f68777012e1c2c12685ab09325c3400c860d87ae0fb61fc83372d4e502491091d102d62adc603860d134d09360f680970cba0fb41f383f92d4e4ed431c823b049a5fec6888b770c26328a1f6c65d07da1cdc3aec32f0e120f9cbfb473797f630943098b2a8cbb1ddc353819103da141e146964c891f0e8c1ea892c8767147425c41ed8eee025c1e096f50e1607b46748bcb06220a249bf8767081223141cb87330c721b2c44c868f0d162d8c6458ce50b56192c9d68257069a303a0f6c7192dea0f043bb81ed0b56445c47d88f711fe2024852884107662efc5ec851d2b3612e458d93ad17250ece38c83c12dea16ac88b88ff108223dc85288fb21e20a2460896fb030219c4b7a83b3275a0e8cb8997cb238d0eceb7a83b3062243dc204823b072e471a1f6cccb18fa184c5ab41ed8e325bd41e08777012e123c3b688fb11ee23fc8f08809214a21040f68bbf17b22ed428e959b09722c6c5c983d5066e0e8cb5392510c7244145eb41ed8e320f04b7a876d051207b41919713212208ec1f6833707464ed4bfe8391037e) (q (ReplayFast.packedGroup 6 0x290c41d889d081a102c130839b0bc617840758573052a1424bc487b2852b27cc4f7831c814b07c40528295169a1d345f98c1f181619ccb77474d83e21c643a68bed17d214842b8927512651d360f8893507ce1a169498c02852b02941eb870b03e25c340928c3117e619cc5988bff0a120c5c14196de824b16ec0928571252617841f3889d14522fc2092cc0908222fd2052c3d70e1607c409280a5092a0a5434286a399aa1934626468583e20cbc342880f0ae2193443788730b6a16dc83788a10bce1414a49917917a91a16662868516bd1936407857114910a5638c85bb052a19346258c5f101e14745e2464d8b7607c463888fb11f223f447f889710e61e3c420880f0bc22cd42b7835a852b24d41f3874d2f6a290c47b980716a9029638582950d46029466a8c7716862dd463040a5865e02945c482830c99029608981f10e7a0b9c28487db1fba16dc052831717aa291436096c31cee465c74347db8a121a3c0f885e31146227c431889711e614e45b984b10cbe28f2351cc4116a21a8c64f429583e216ec14a84110e9a317c109c213138a1fcc2c986b50a211d3638c893507ce2dc4c048768882316ec4af8c70852b16ec38c8295169e30fc3a68c9c852b16ec0f88c7111f623dc47e88ff1012225c852878f108217842b7829516660d6e18b88992bda104214ac93507ce0d6a092c3d70e1607c4b8685cb024a06dc14a880f0ae2048c43c88730fc222849968a590bcd0a5608984e719b2313434f82e7178e0a544a541b783e231046578c8705ce203c2b88bb910e6599c45097d8824b07c42dd8fa7264a53ac7468f11034e3da40db81b51d863d1409295608f67321c13d8bae8f473c747dd81a91d311e16a7381350a5e431a3b6d04d0bba3e9a1ddc3eb07765e3a1aacc9518b2338c197828306a91d36141832f031221a41da45d58b761c6439b852124ea1754437880f18951cde62f834d17a5175638c832f069a17545e9421398be30fc1098ba88e3f172c24f86b90d0e0a4c14789bd04ad1c368419177287e3102362c8fb11ee286c47e46a3865e1a161418189076a4694a62465d901e331229cc53916e512f65b98d091a46327a22bc68b10d5050e0688142884b1aa40cc81950b96127c3a086b921420a3c4f089c90b36115c21284bd09f1193e11286192c2e1c7a31bcd63084e2f820c3c87d030d18ce7c78f5b034a39ea307cf992c563c1a306cf071f3206a474045a5941e2d3a2d1c30d16cd168673f94411f29156e7e68bcc8a9b5dac1a2898c8a030fa4b8490ef23c90916191805b0d26091412495bf0a0114e60528c9e8a0326348bc402d805a11720c3c33f030d122e24591a889770fa48c244b783362742182c6bb0609122eb6d96c487f70fec65c44878d6e5cb4b62443f948e338a20bc4a928690fee5a9861318f10f7e1fc9664829717b40a543c183020c441f2965d106641bc878883b21ee223420443b3af4a5b4a1add59b16910bbe14483eb26f50b66bdc824e856b0d6c27d4257939221c2123c64f048d0936188868f0aa508de35c8552841f1c642de85210e9906c611d84470a01065e6e88592830f41b40c392fa829f1cec1978709160904ce16983de822b08ec243410f8e2e2812060c27d2d79004eaa48012812f0cbc28e87092c4e20c4a4940198d520b2c268401381821ddc0098afd15ba1c6404b8af90d62043c1e895d9150a04545ac8ae90eca006447d8a6f112e5abcb0841158182043c1078776821f004c3bb8af915fa1ac40608add0e32025c0f78b5915d21d9447d88f7112e451c9918a6f226a270431c8acf0e16511c3998d35072e2b0446f8a8500b64ecc2989655029d03060098aaf0eee2b7457e8af901820f9c0878b5915d21484099811514dd04ce57485210e32446447b914711f6225c878873d03224eb4465858d0b5a199c32c848d27e62a1418896d32bc61eac2388866821f004c0608aaf00262bf456e8777012e1c6457c83e7223223fc42088f7214a043c537831708a6184c46196b30811043e0c8810e8183004c5578a9b15fa2be456e871907ce446447b83b3159d0066bff9600802700643bb801307a245a4060801900261ddc1e895d917b604cc68b86b3062233ac387970d26a2340452080970302064c0cb88db041a45045bd83232762151c401880d22ee233c2c791350a8a18e479c89b903960d1448d4013818200640998777036207b45bd86a51a2e0c5c24a8013064630a4667812302260876385874322d21d6cb348efc8363030400c81330eee4c8c5bd8d17062e30a43528ccf29ce048c24a801306465bf2099c0c10032345c3bb932316f60fec18b813306720f44aec97ab046d04ce3bb80190182345c675932316f60c5c1fd8ca7043a340424685210e7230a40d88181049a1d6c09995e51cf5093668b8b7b062e577c5ed83231bc6244a0d8c3fb194e3404afb88950fc251fc0d8421d83de087211bc3231ced08760cd978484271adc3f9403187de00c20c3c139267103163c488aa818300641d68777018a03046748d8d0e320f44aec8bd907820d243b288fb11ee23fc40490f1228e21041f4821319fe332c96992630302061c0c286670cb21244b008b792e2647948a1821d0551084e1e895d917b21c3c0cd970d2c023294b628b78818300643bb80c5041e0f44aec83c104ae0c8cb8980c11796) (ReplayFast.packedGroup 6 0x1a3c284911106161f6a192c1f10d620c5c34893030fb6274c28286930b2608ec1248c8f0c4e2634370429599120a545b042ed92f607c40c38171014a084c1f7957d0ab60c8c5dd94e702463bfc0dd8ee0842702940d9c6a507d9061e0b88125014a07c40d982ed0b72322434785090426061a176c6b103e225ec9958bb10d1e14241f7957d0ab61f6a14ac69d062e09ee28487da836705c409280a503e21a940d985b907da2f241f48311081a430441f8cdf0d720fbcabe962916c106ce0b880a512f64cac1f789c12afa156c1918bbb024608720c3d32b179105c609280a503e21c642dd864d03660a5413d8181030e05c42908d212eae23c45db83e3260655f458f417197a632741f7957d02e22dc20c3c1810b761c641f982ed0a42348446586b5111e061c28842ed87e606040f88a23193a55f45b88d1b0fae420c2c9918d0a2109ee0f885bb0c9a16ec38c827b0b4d0a5609280a50d4a0a540c08cc11a420fb4be442958b761c6409280a503e2330413dc52124ea20ec1f7932b2afa2f0c25d8b5c836707c42dd864d024a25ec0d9827b030226ac2d3427b814a07c4208932b175d06ce2dd897b03e2193409280a50d4a06cc0c089ab07da2ef20d9cc7111fe210447e878f11f6225c2dd897b03e2193405285e10ade06be99583ef2afa1c2c1ad8b14825307c43268cd8824b07bc052c1f1014a04940948c17142633dc62c8ce305ce06245e7859319ea1c2c35781af06aa32545b4827b0fba207c41984d3197506be3608c5919c606240898c170e7a1a949f983d72cd258dc5be8cba8253049405281b30d6206bc0948beb169a2fdc60686c50ed504a60f88129135e313c61a93930d8a31248c68a2d173d04a635881f1065e0f9c1738129191210fc5e485092ed609ec99e849d107e16d4206830b088506ce62b8ce124de0c920d7c125014a1ac40d78beb169a303447988f70ed506be35886a5024a02940f8873d035e26bc9c98c49173e12542c9976b08a22cdcae583170d22314c3ed87110a0a34ec3bd8be0835f1ac409280a503e20cbc1f382e7092a04a44fd8bc92ed62d842c983172182337a094c5b903120bb2092c0a503e204940948c1719ee316464a82e7179e127cb33894b2ed611dc1eb938d035e2da2094c125014a07c40948c1517d62fdc1f386130d1e142495b8b272f122e3a094c125014a07c40948c57186a1a3c2848213173e07c424f976b07ae06ca109c3e9256d06ce24f8c352cce252cbb58477271a2cdc0d7c84d20ed04a609280a503e20f9c09485cb1922282c197873d19721c24091870b29d20604b94936f128a146c37296690e2e144435c8593179a121c3ad875716ce3c24772871f0386519a094c6b103e20f9c17381af267a16d4094832f0e7a1d4c3ad849f0366048ca7481810b521bd4b348f0b1dca06de51f93e283670fecbb58bba835f14142849667176104a60f882e70d620f9c197849f2e52060451294e90e2e048c65b83fb0f1a2eea092c0a503e21cf435285ab10020f5c0c88125182e33dc62c82e727e62f3a092c6a50b5620041eb8191014a07c439e8125132630545f583e7025216d433889e1030226ec2128b8f18261c5c686412998924fcc5c741258d4a16ac40083d7032202940f8873d024a310c09483e927e62e7a092c5ab032207c439e83e70252049465c41298b56048c3c28294824b0b9c09293f31fc50496358832f1ada0bb2052c1f10e7a02940c881b7024a2d340948c3117e6307c0c488f3298a227c44a85e323421424b308bff27e62e62094cb4d0e9904960db80a503221a9c0f88125186204a45ff868f0a1219cc2f388a3112e5b4c2838b9882532fcc61881910e7a16ac9f9972909ea2e6437c86b3078104960f8812503221a9c09483e907ce141c5c541298b5616ec38c81f10ed24a4c47b88fd11fe1f643c788410bc61784206840b0a0a03ac2b982610e2a02840d781b3131e04a20dbc1f1036e0d44109839919aa31dc620870d0a12464a1ccc1f1073216dc479864d113e178c66c839b8a12321a1ccc1f1193e342428487b3198909ee431868f0a125dac24484b10142225c14686a72f063594185841a84270d440db80a503e209ec1cc839b042630fa1cdc5bb0d623124208926308922e6a1cccc5f082230da13dc5bb03e21c64150832f126a0f9c13d943910762274206840b072e0e6c1cc85e30bc21a8c0758573143a288418e46a383221c2c39e84111766275427883f921d9169e660841118f50d460db80a503e20d442d386a28fb7392c2f145a783221cf40f893f30baa0b9c68485a719b117565e38bd50b4f16dc3264351836e02940c8873d0b7607c41a893f30baa31243268b9c86a31c6449a83e704f6290c9f98bbc836f02940f881b70b560d442d38c4d0f0a1f6a2d3c0a5036e0d442d581910d4e07c43c285a70fb715c40918ee91b023c722d3ccd905ce141c5e3435183e216ec1a8864d0b7606443538c4b1892141c5ce43518b7607c438c84990b560cbc1f38769287223dc41d90a5081649540c085a70f0a146c3728351052b3ba4bf18f14836f07c414a81b718ee310428487b3189906de14a80a5065e127c0db976b0fb633645f2880f2c8a10723edc1f105ce14245e387b3901e15c4b6e4295814a07c42dd82950c9a30cc2088c4a852b16ec0f8871905420cbc1f3834d2872))) (q (ReplayFast.packedGroup 6 0x1c2c1ac815f001a02ac39695c30aca03ac052853f1bb200942f482310b2a3ba47dd826302c603740ec81d700e1037609e80471e6501c6699856504623eec77481630bd207742b18070804b28d46658a39184a048c7748f1d1e4207ac01240ab82be0034aa487770e161cccae1860f04c202ac2b280a50a7e03742f48231045a076c0ec8dfb027b3ba47dd8f33006a4e3c3e2813c81bb183cae180a501620134a6880ed012208b40ed81d50ace26842b5817f0df211ec10540b1814a14fc20380dc80e315940588a1f05c201c4118c5dd1e3a068c7b940719dd23eec03880352be5057e006954902be08763bb8bdd0d4e1a94ad6415f814a024caa487770536080a06ec0ab01ba3e647748fb71f1e3eec7598261006a11bc0af42038eaa10ac1eb41afa75e4cfa0d6cf1903463dba0d4c5d71f19061e6dc8c8d02ba3b3a0afc0450c1502ae2878d51015505167d1839b1ec9040e0a980a481af0a6c052400d801a16b2055cf9702c20594773402584c65afa006d549001a02941a887770e7a1d4c01280930156194410140ab8cea06444ab836c804b55243bb875b0ea61d5c39e800d06a202940a9815f02061f7c1a880a52a921ddc3ad8145001a1cf43ab875302be22bc14d97b90952054c24a84a70a7e06b4150819116461944b1b830b03421ab4037808501325f84106826f11a20ca470580d70a2e516c21393971ace02ac05281452a921ddc0d4829b02a614fc397837b030e00946128b9307822fba0d6c323052a3bca0afc29b2f7212a40a9849502524ea49e581b9035e260417887df16461aac118872d279a4e6c95541518b0a160c04141438ad618a4b4d40c78c9636b2019c5f506b900960d480d9006600940558047008a3aa2012c47107c61cf41cb872f2ab20dfc204818702be146c705883f06aa031c8788bbf188e096445f400d814a0d441df875b028a1d4c3ab873d092a054c0a88143098e130c2ac8309258e45e401281df01a2534400689e5005e0a3c17d90c3244e1cbc2c182430da100960a981af277a03d49df8567279a1be4b4d91c5073200949e14143814a0a6caa4853d025226043ef93bf028608740d68295884a0a520a1c12902860b546fc828f12ae48bc4174425ae263f9cade94030b721c5c39b4187830e1774824441b82a610469a3910e87f74f2c9d481790d790efeaa4877682bf057c77281631f45057e0b3815f1e190b26a998db281570b2401981a90b4211c41328d950f361e943e580ab027e39621cdc1a51d1106a678581a902e10bc60d793cb275204a40a993bf119a319417883bf051a0bd472b4399a38a1bec028899d06b708044704359a96a04dc99994ab2cd109160c8824486ab1c240918d6310420d621a8c5d101490c96147899c835306a47434145826e04d4999814485db17642eb8fa0852b2c3cb4041b78d4a06dc891427b895a407a122c2910d4e37e47328686843b3da478881a71d19017607b805d0995084e0d38f0e835f19b433e80012962109c95541ad9dee39dc0d38f58830f05c428285e90eb63e9c2eb8fa282e33edc3ad8fa0814b55243bb80a5002504a603389fc824b069c78e40a583e205c40948c31024a2d3460f80a5182e0bb45ff81b317321acc188818716621a443ed8505064645b41228c0b0ce6222c3ad917e830f4c8c052412982e204940c38d0919ee16dc094418782e202940f88187035e2f3c0d68c950a12292c9918b68835b084c3528171030e07c40528125035e2f3c3598ce30e7a0fbcabe80ad16d217b4ae5869104fe33c43888ce31976048cbcd86370e7221d443c86690fc2162c0d6421382e2061c0f880a5035e2f3c18886b302260fbc8b6957d16d20c8c34887db19761414091821d048a539c3ad8ef6835f284c02d83f322221a4c0d981af04d232545b49719232e31942848746830f05c409280a503e2061c109827b0b6e193414a42ed8b6e14243d342958a4216dc1f7957d052a321c2458b5e852b2ee45598b2084f72f5499184bc8427061c0b88125014a07c410985b70c9a0fbc8b6833f2afa56f419185d516be1acc34887db0a0a09143ad83c7200606ec7c242459f1e55ec77d4213830e05c409280a517aa084c1f7957d1fba091443a865c848b1a4418886b31012225c2a395830d960834bd38d04842705c409281f10c9a33120c3c171024a02940f88213030e16dc32685b726560604a629177113a0e6c2f1418787e6289c0c385b5048906be1e9854c830f327c28483f303e2178c44f87d92afa4cac29c967682e3049405281f102e22d340c38c150d6206bc6248b8e835f444418581b317ee1a3c13d4187824a05c45a68719030e30742909275113a30f42b88c08830f04940b88b4d014a061c63888fd0f1e0a5461e85710ade26ac0c081f111fe210447d8897189206ba14ac1f117220fa43424187824a05c405283f318e223ec44b86b12afa4cac0c089ab16520c5cbc181b317f105c609280a502e2061c93783ef2afa2d9c14a8bcd06460fa4b6c4295814a0fbcabe8b67024a33840f8932b03024c0c0d98c90830f05c409280a503e2061c2da85b913f60a545e483f3048b4444abe8244852b0fa4188840d218220fc66f86b907de55f4b148b64830f02940c38193030205c409281f112f60bb414a8bc917624c0c1f7957d162d0a561f986b103e255f414a8325168e) (q (ReplayFast.packedGroup 6 0x28e16080a2832b008c006823300460654639423380164bda0cac195001a008c37b85f30bf208cc049872f21a63f641ba42338046003437b85f31d7a1cbc1ba82c71321065600084270cfa19b40ab813f1a5a13440ca42038e56008a097c273025d06de37b85f30bf20644bf39487025f0dc409741958eb63b120b0c371268244c2069c4c32fd9008e0698797004603ce0b5819480471bdc01180f3036e53b2079c0f302c20004213867d0dea1bdc33686e92d8206dc3cb800d04f2258426885ad040506de0b08023279a03bc07e8f7082c3008c0dd802301e61bd437b86ef0dd207040db40f380461bdc2f985f92e221e5c006827906ea090c869402380021bd4011816101e604fc71e81110ace35ec7218dbd1b2214d42ec8545196503ce11981570dd2008c0b082950eb616bc09987330cea1ddc0798772826719fc37b866d00ca2584515827904e6067c09942958466055c00084270cfa19b426884788467058401186f500c2044471f85670025058601186f50dee1ba4b608ebd04d611a2011c0230dd21ccc069c3a30019008e10c813f08d20444011872d294e2582011c219027e11a40b08111000238f423584270cfa3a6c9c58101004614fc6de8d91299a034a011c219027e11a40b08001084e024c33e8e6f1d3603dc6fa807b2aba064415081110046002471e846b00721bdc37785f50bf21ba49228d8b1c0e1ccc722820b0fea0c7416d87772ba61dc416f4219846601840ab87b91a5901860308191043108ce2f985f90bee0a542cc87270b5a06443ad8c1b06da024c03c806704660ddc00642959d7a09de3ad82310b5d090e1638232846b19fc37b8771079a3e2a118c5cd0eed08960b481671b61067e33e85f90bee067c0ce421d91d20f82047c7f1108e023a10dc01d2915084e16385d28417098c12d95431ba9082637b85f30bf25f9c15b42039b4a35140d38d7a83f701b40338518803b0074034813083d70ce4b0541d195fe399a0e5d3a9046506de09481c5133106be0b5813e832b1bdca5c826d0721061e0ba85ac82ff14d4422415f82ca057a092ce99024a3dca08bc6f3022e5d4a0b0c001084e56b4ae78ee282bf056c0b48f3082af54046d9413fa90636f209ec46108d638ba09acf851dee068c7ac41278bea1d0424f931c824727e46c94103aaba3dfa071c0d1024d0376a5b83c481b30a44942403581565cd42b386f10dea00d205bc0f700ba57d2052c62d278501d6781902280e301c40b28fc680e33e640b08ee880af015c4dd87be80b34124176876c806b0a6cb1b40238ca6061a006c00d014a42dc00680a5216a008c0da800d033202942e385270e825524094877700ae1d4c01a4023801a06640ca80a50b8e149c3a083bf0eae1d4cc088d150046072c01ac56d08aa2792011c0a50a4e171c68a815303ca149c3a090fb0ada02dc10482fa801b008ca758023001a55240528777025200d45ee85d1036e26043ef80ef038648bc06c4035aa921ddc385873d00464f2c09480a50536054c00681e90a7e002c3ac83d70ba226043ef90c30ace4efc22a851b0df203641f181b9038600d41cb872d279a5c4407e8ccd0d423cac264840b107a429402c85d700ea3d240ab8f1c80b34aa4363831100e22efa01ad3bf05424f2c9d4812903d21ccc1c88081049e43142fd861903f60894213890305a6138405094c902aa366401a80dd073a392402c80e300ea3dd47668f4b2e0a406203ac07501d6175c7a48f73060e3b2a071cccb177e0b9c62340dd904a209c3e287f1027e086c79b40d982a6159c37c93a90536106c1ca82d907f5035e7918732816f00bc4ce924e816315ac02989a080eb3cec77e8075202d02ae375856680ff3a2c1098f6680e33c84833853520b9016609193351ac500d68178f611e0e40cc75f803502c611bc02280df2a9d008e052802300e20164999886100fe138c8df407f90c201ce2e881de80b3008c00680710c8e3f24aa4807329a20b3402c877703220332039c0710d060292038c023001a55243bb873d0e1601c45ee821d0cda1a94b038a3f24a501c6052954900161ddc3ac873d0046035c1eb820303222224081802589c246fa011c00d2a9200940118fc90eee1cf40384023804a008c00695490eee2f7410e873d0e1619b4353960720d6494a012c0232a9202943bb873d0eaa002c012807306b21c82039d5490eee1d5439e8359004655243bb8755014a002c012800d0a7e3a5c039872d1ca211c40a9807f03a6073c1de85e901b20f5c15e837f1c5a382c3d184a513da0964305407f814a008c039827502a655243bb87550ba25f840f2842b2b5d01ce05295490046002c3bb87590e7a01fc0e981cb077a159cbdc82030df21bd4444814300e501fe05295490046002c3bb87550e661d6439e807f039a0a6c5f392b3072643acb1b407f814a002c20d40258582226c13b97ae8047003401180252c0e539c7974025804a552402c877700e31c2c1ac40299ee63a640d28fba804b02940058023001a02947108e970c8e038c29f87a300521cb472882630d8e00942f485dd03a207343008ee91bf636e426084bf271d00a632380290bd2074c11640298c1a388432380b1039e08b2011d549001a01c40af8fc90eee04d409b802b0052008c03f807d00ee02dc8398609301a08d40d74071814a002caa480590eee) (ReplayFast.packedGroup 6 0x9bc88f897d01e50186008801d06e6001490b86f706ea00243958023291a386200ec005002244c2002c0090002109c33e866d003a0184002817700ca3b64a2d80a280cb0024030912f003a008c72a872b0c2e00042f98e371ba639146a285ff095a2b0a002c061003a00240058001084e19f433680051db2516c1608045a7a20caa002c01d0bea17dc004800b18de018402280230e5e1cac30b822114a64f44032912f1caa0012032c1910655001637b837500020f841508dbd1c6e01c46a28e09000a543a030c0090e5e0074a50403d9a4a00042f98ad5160210c4563403991a616c200ed5492151004639780098046000421380110f2e02cc004801d007a258401c808e807b1bdc03e812e8073002405980110f2e00740db8060803b002405980110f2e008c00084270cfa19b401e9399003a01f4a45896109a200e201ec0110f2e01e403280090cfe258413680d30cda367c169875b07ba00f43bb40798eb6002405980618002109c33e866d043649da004c0b300221e5c00084270cfe1bdc33681010012434ca658061299e2584242806500f2555c3d74061802200243cb86f721a6532c90b8639004619fc33680610a0a019406982d10002109c2f985f5153a2a7c54a8aa114c61c1492096051f5e1abc153886a80c302cc0808e3f002200243cb86f721a6532c0118061043254aa004c101016600440b087970002109c2f9866d0bea044ca678961090a01e412887ad0f5e129c088800929aa13cc7188e3d02fe35ea089c75b0e4e16cc2d78e3f098604ca080c0110f2e008c37b810121a6532c90b8a9a820302cc00887970c72008c08087970c72008c00084270dee19b42fa816f0a0a2584242807904f21ebcae78af715f22a6c0c886af1c762bea080c6f70be61d6c3938af5126216bc57d8735026d02ce00887970202019405994a0820302cc0118001084e023a079c1910002109c33e866d24ed0116022823d1b9502ce00880b301e61e5a059c01102c21e5c0118001084e19fc37b85f30cda17d405990d32996485c080896100ca034c12887ad05a2129c0308a63153a2a5448a9353085e07dcb024101802244c400887972b8a00443cb830b0dee434ca6592170c72064470f85f30bea30846118c05184a309c38295cc816700443cb867f0cda1d6c059896100ca034c13982d3002208243cb40b38eb60004213867d0cda49dc37b86e90dea00443ad85af2d8208d43bb40618dee0dd4030945c811f3b8c01cd4cf04050046a56812b1b7a1cb409580110202055c3368039100202cc08981cb011e39e2089c6e905ae044c6008de482270b5c396813e816704ac0ab81010022044401c872d0046550ca6a84f3027a05f201cc72d00460004213867d0cda039c01c84d5016606443ba954503f6044c0c08001084e17cc1018e45291e49044ba89a9080a362457540b38e5a00e405940e78002109c37a86ef0be61ba4138836101cd02ce059808f81fe09d43bb96e5065100e600280230be617d42fc80f90222422410995cf2722535415084a709e637fc09e8e4500721544569863f15a100e60008039084e49041058795011e374a095c12b0e5a370c6dd8d69004625b2095c0230e5a04ac3ad819e827f00042f98d391b922cb470c412b800a00440808ffb02ae1ba4095813f1802550c16b413f82ae0404008800502563fec33f866d05aa1cb40e580230e4e04fc70885d91c2d04fe2f98acf15ea25d470c412b8e5a3fec01186750bea17e437485af0b661c9c253819501fe09d4897877718020ca409f877305420bdc1a4838111a253eca6a8dc509e604f484e812a832b3fec059401180221cb401181ae825700042138d312c0a34a469f812b1a95004601180110eb61cb40cf40118b5e1bd4118801082030404a67810102df00042138ee30046080a080c19502de040210cc5990002109c33e866d0e4e16b40c88c1b28b60db20b7ce3f0b3209ac70f4101832a086401189310406306c080816e8433008c00085f30bf22b3c57a82031836084c4ba872d29c23902101c0010be65cac56741cb8002109c33685f904e24b120cac72d032a38fc0118277033d065601180010be617d45678a2f032a01820d7ce3d1c8a25b46bd413d827a00020cfce111c3225b46b8417d801200042138e191ae237246c3904504be216a080c10102f90656a788e4082fb008c0008e1123aa35c20b0c2251aea36ea022c04b008a35720abd5392a7504fe37b86e90dea5b0433a867f07b6260c41c819e81670e941d1821c80c3000421394c6804704fc03080230dee17cc2fc872f28a200341b880b31cf2072a09fc0230016360403040b380c24ef40114061804604fc0ab816102ae02cc0308e1282af008c09f81770166120c0058586827f02cc09f81571d7a3fec709413f804602cc241800b032a05f409f80f90dee11a49238375001906563ad85af0432008c00586e92f86251209bc19f07b503dea04800c8167008c07b800b1c26008c07b800b032a55541648177026e160c1018001084e1bdc33685f90e5e0dc48458079258a064405985b282c3555416440f781ee31cc01140f7801a03dc0b086e70591058600084270cfa19b4268800d08f20d3c0d7826681ef0034011872f0dee17cc2fc81610046065407b800d0e5e08cc2e687750b5e5282119c7770772155a07bc17701ee))))) (q (q (q (ReplayFast.packedGroup 6 0x72cb2443558312281c26c86db0dc645249fa86670cbe0eda17bc3e711e9034e1f182f6816f1c6446e962111bd017605b805d01a50a7eab5829f0b0615aa1a8c3e523f500ee01d8157188d0c2619c970e807755241aa86390612301419b83a32d4e1ddc39e835119960d5431c8359198e18ec66493b3177e0c441448309180a1ddc39e96a7199e0f9c358833716ae0c8c22980a107824dfc2068acf044200ea1acc3550c720c2460287771996333c35892e922264aec1068b5705060c5ca0b920286ab0c24602833707460d54b70801286ab0c2460283a319964ba466783e706aa11347e888c70dba1c64852841d196601c45df435599960c246028311177e01c4009435187aa0d3e11090d2866b184c0fb43098692003456742fd862e0bf4aa48b5085fb0c5c17e80f906220c24589431d8a4e258c894430992a6260217ec317169616ec63888fd0f1e0bf42f083090a7e0c5c5cb430985fa16ec38c853f062e35ac21642fd862e07c453342fb8bbe228c44f8897228e2824b6941f78d621a441418453062e230c42a84090d9a103412e847102ca07da17bc1811b11052e4f4946304de5c5a09dc349001903e609d8c9501f25b945d8413b957a00340a58b470276582461a413b957a00340a58b470ec204ec1fc83a3125a0f543bb414b957a003464582a102960f8c1f383e9186a2ec419f932b07464884a04881900b65c64b8794ed0262073464485b10b723e6a0a5cabd02960bdc41e883b0f1222ac6498c910d625ed4a0b85b9186a07bc64442f7957a07c417b414b801a07c447b88ff0f12210445584bb19262ec40a582f7ac3e32420a5c3e7103230d207cc2db0eea511407c413b875a03e45d88c9102761dd464a413b99161acc18883e505122b5a07ccc93186a2ec4aa48c9509d61a346484085810a2a3407c88e5289503e653d81051506552454783e7150a420c83791592f8e2a242dd85c3150102160828a8314f6552454783e7150a4ad4487890b02960d240ba8a810e3216ec3b488f911ee23fc439887d214a210417b8a7d0b56126435293ad283e0ebc3718333066a352453f916b0f0215c417e813b0a761f2c2138415099a13543c180f9010a41ca17bd549151e2a140828a83029605d4540871914f60f9c2dd876911f221cc19b92b505ee0f5453f851d24964f5c54342f7aa922a3c53d82f714c1052e0a58a7885ef184c545414b820a2a0caa48a8f14f629fc95a83e7065e5fdc540814b05ee06042cc83b1234223fc8ac87df15110bde08290b51505052e0828a830e8255245478a7b14fe1c2c95a83e7065e5fdc540852702ba0d0c4ae89110b8e271a082ca7b2a922a3c1f38a8509b221fc43b9149020a2a342dc92b514fe362428f818b031a1ef42c688f70cce1244852949102962a0438c82f0829755245478a7b256a243c485853f0ba2054c3ef8a8902960ccc3c187cb02823d2c3ad8f4485e316dc4ee42ed838e0bb2177c1c7001a0bb60e0940885c31c6433185bd0a42152a16fc2930c9103d607a838885b3267410142d78d621d3a169cb192cfd0b36347869d14e90b2e5078dd70b490b261888966830f0f8cabe40018002061a08bc001022d0176000805c816f000405b401980020062162c001071d0ade00089ba8447000411142b58002131214ac00109ad09e6000866e84ef0004a2c40cd80020332139c001070d09c600095f484db0004b61405f8002017a135c0010595099e000963684bf0004ba9425180022d6a121c0010c7908f60008640846b00043324233800213ba118c0010aa90896000896882eb00040ba4221800215a210ec00121f5086e00096e284330004389421380022222105c00127e50826000964c840700043e74095800202520fdc0012a95072e0008650836f00041b341af80020bea0cfc0012ab1065600090da83230004a32417f80024fea0bec00121c105de00090ec82df000488d416180021a1a0aec0010df5055e14d801282570e8c095406f898e01ba09fc0010e865ce209ec765231a1c64570413787d20f9c53d41338b82144a097d32b0561048e1a2812282570cdc1c841138622103a088c00106d102ce24f958d09fe448c296867b0165038e24f80e310e1040627c8fc30d72046207ac0012abd03ce00090be81cf1c0454a40d3858a57a2059c1270569028e35b82ee811f1adc1dd407d8d6e140203cc3090b8900761fc801c80e3054cb81400782b6001a008c6b30021019625a847c80c31434225403d8d1e1b7a01cc15d08c9008e3828a50803b0a34bf2401187ca43da004c705149d00162cc801a800300140008cab0022000600080090f2d0006002872d000219fc33693cd2e6e03d416a81cb027e3792000c005003a32ac000401d80020046002922f01de155a000c0050dd2000407e8011279a1cca008c00500024ea44b0400180021ba400887332e6e0012008c001000a4f2c656400180121ba439980e7000a004400084271dc6008c01e40118cfe1bdc336875b2e221ddc1698c1b00720f72004d1d3000b00448e0801d00221bdc002807106e20024030817704de25f42f985f92682019439580232732000421391bd0cfa19b426a8dbd1c8a380c71b8d451b4a059413284ad123e07da038c06110c201c2032c00900c2004400e800500c901c600e8011256501960bb86f70be617e499983712682) (ReplayFast.packedGroup 6 0x3202051c5b50fbd010e3588042811b004401d808d18f22aec2dd81f1001a0f547d482ef20ad023601d801107ce2aec0f8800d275a0f542d690431f5206e418e401187ce273c31c801119021c5c641863b223231fc47d88f711fe202444b90a5108207dc5a292bb07ed0046641801118fe18e4345808d095a3212046c01118fe190c34586450c72110c18882890d620f9c4e589cf09822fd425b8b450076114c9bf840d0812028c070808d185a05949c244c1865e0d3404784bf8e3212f62da87df01f112de39e83a32d4e0f5411092ea802318e41f389cf190612dc64292112ad64ecc31a8baf0476004440890f10f224294402883f119e524c0fb8bf525762d1225bcc830d1a12b62758443a7662eba1eec3d51219067619f873d07ee0f44392827925c2089c2d691730a5a110c1ee819c87ef003455d410f891a14246b24041808231141548cc32a92331425a8c03021e2d543a58cc0855300ec566800d05520f545aa8cc10eea0fdc66244ab8cc2524222dc745077d0aa6aa487772a923314660803b07ee2d5439e845b06222ef425b8041188a0f9c15483f9208240ec26d976a88b71ac40208c4507ce116c20690c1107e4dfc65f889704fa196c14496bd17790fde3588041188a0f9c141831726fe116c20643cf841616b2154c5bb0959010656683cf228212ac5de83cf00823304188800d16aa0c8c13f8691001e20a410682a9101220fc3ba8cc5007607c425d404189562ef41fb8b55061a330c5aa869b09562ef413f800d06720f3c3a1821b041a010495e43f7801a4a1c25e83f7198912f6087800c879f2b340069549198a12ac5de83d1079e330c5aa86ff03e2055a255c4ab2a923312255cacd001a57641e783d116aa330c14d84ab1962004c38c85bb20f512e636b86d3284512de284820b18f512d61a484b489571ad40cb8cbe821f00ec2d78acd021e3114b0083cf250e06e48d5410f89562394841906f021e330a25ac00d159912b62178cb0821f5f1c2da810e8957330ca058cc0821f00ec2dd8cb1085e1f7c5de8cbf0d6e043a252c42f010912669d9808489170f9c14d8aa8890f083442a44858d6e5eea241c32f011d0ee6b5492f6800b00141dc4151800a0542192c00506490b7e00282de863b001418e42d9800a0b62071c00501c5048e002812288fb00144d9447b800a13f202bc00500ad095e002825688f3001425b4469800a13c211cc0050471119600295b688c300145c24459800a275a225c0050e45112600284aa88870014aee443f800a2782217c005130110b600289cc8857001442c4425800a26e2065c0050195105600287c2881700143f4419d800a06721ffc00529910fee00289a687eb001447343dd800a167a1e1c00513490e4e002899e825700144ce4129800a265206cc005131902d6002898a81070014438406d800a435a017c005005d01ae002808280d303649f0401b8aea07cc2f0400580360012033c3d30795006e00d800c80a71ac47d840518ad614c2027c6950725013646297828087505c4628898800b01a403381f9127e010c48e800507f2021414483fd12921adc1f1805300a20134027831126fe10241cb8391065a4ddc04787190b6a2854493404387de001200dc051009e04aa002c01b078602d4034806700d601b400281f92eb9006e00d8941078616d405a891d00d2019c021806b00da24fc094877512920f9cbda88fb11ee23fc4048897214a210419a8909275a245c92a81812eb90f0e034806703f2570205ac01b12821c2c05a80f280370f0c49f8745120201a4033804303f2006c04283dd028e24721eec3f71bd9006e028804d0d7e0fd40348067009a013c035806d07fe5b9c2e6801a87b70c3453a43cd8b462f321dec31101090eee2eb9018845737cc11541a98bb606a21dcc70f0fd205721dbd0031ffe17647c243b18d520a3c0b04151892a255c0a88d60845714242468d6e82a308ac149828f02a220ba192c6a902c20a4c19242df8e1e0a4c1d882de876707c48b7940a876305f475d425f8216097a1d2c68f0a120e6e1d9949287331c24b5843938a3e12349334389906623ec9b0434384760042132c5b9112223ec3f2858c843b098413286ca813f025404f419980425cd201ac0130ba22be4009803b0eea2bf41c38085006a2ba428f8157155e0e3c1f4803b125e1c5c8ac853311f623dc47f8af5101243c444b90a5097221040088a9b066a08ec5018a6e806b1dd457e8013070e02141f48af90e1600d449884b72ea208745578ac10c2629bc353815306860d0485a90fd2e6a0a7c0cc844708b21cac6d69348870f004c4988980806b1dd40ab8aaf07120604009875915fa002c2e883e7070e468447f815322b200d435c8af68713004c14d8aaf071229bc1eb828300262be4010877515fa0f9c3588767118a28ea1c4caaf0eb6004cb9393ad071219e42e8941b0026174454d832f15d22bf41f3803b0a3e1c243728717071f1f7c57b4389955e1d6c9d68a9b065e004c57c85d12ed6021417383110d6607a48c080bf06a10e1e92a88c315360f5453743818e7a09e42cd93ac866b1ac41f3833522690dde0058a528093012492c430786ee1f4a06dc15901b60c1a1bdc35f02b90dde3e4837382b24d7a1b4c00d010900b623d80a50c5a00b21b3c00d16150d862a285d71aa50d761a48dee86b3)) (q (ReplayFast.packedGroup 6 0x344bda933d09b223fc282850b0a1a1e3c4209281187a11442bc8717022a2e9409d8b11275a08bc94e815107aa01ba09dc1f12c3d045644b88b923c21a2c382915f0c7644cc4b9860281a302941ec8b9e816743e40878ba4814b55245d68ba3175231c447e878f010a07c42dd85e10ae22e7204bc4a70031020e39e870b02b902061fc8084803300b404080a500322a9439e820b151e1acc188808307a62ae4a4983e5283a0a24419839721e222fc11d809715ce02cc58486b90aa657843458b0281671cf41058a8f07a62ae4a498831065e1cec1cc8ad8812f17440a991c500424d1a041c70b014a0064552873d04162a3c359831101061a9cb868ad915e6147c39c80b3161217b404b832d067e2ae4173949307ca07a44198831106a053c1a890f1112e0e648a480bf117e2b9c30f85d12302195c0c085db25a5025e384820b151e1acc188849502ba025c33d910115720b9ca49832f03d220c41e0962706a22b9c05f8682812f05bc1928ab9012e2b9a059c20b151e0c4430d90a10d7202b413e82911572524c1f28833106a154c8a48a0880331cf410580a5151e1acc24a870f07aa0cdc97b822107464b8413c8ad92d4e06dc928820d0c72208ca428b030d721c1400c850508ad029639e820b01061a9c006870f275a0f5419b92f70b5605ac110848f07464b8413c96a7044605fc0db83ef07224944052930f290a430c850841705720514aeb8311041e15c45e740838e7a2bf4009800d0ba21f7c1ea8337033a4bdc111824f02224712040d323005a1c2c35884950e7a082c3538081001a0d249d683d5066e0e8c97b92e104f216ac928834f02d605fc0db820d2d4e055498794850c72208c85086b905be0ae41338019082605147af95d70a0a09841ce8827108e020c235843508661c1422b40839e8237bc7b140818d62125439e820b010a0fa41888081010616ac2e584f52e5210fc37c828f07620f0440984510a661e2c08a8ab081071cf41058085006a034404283e906221c2c05987bd010623fc2b78841297e1cca068ca99155a0d3424187170b6a2d64060c7df15d9020e1f484d90b721ef48a4878f10ee177c47d88f70bc2143428590f1112e42940f983110d620bac2ae80c10a3e020c2c696710cce196424982e9043a4dca060c0c1152902ce042831107d218e4059864b01a223ec47b8897228e42942268659020216e42c6851f05c5040654c88d9155903463de915915d902ce05987bd15322bac7e98aac81670c4447d88f7112e4294226868b153a236455840818e7a082c042870b0d621a9c9d683d5066e0e8c97b85ab24a20d3c399816b036e0e44a42823b01024284861827d16b20b9487797b481071b4c36b870926ee2a42016c02d07464c8c01683970d4e00345648a93154e1ac41f3951b010a0a343608209157e0fe421780d525ba2af418585bd0ab900b60168309005a003424f870b0e7a4eb41ea833725d6000413c8381069e088c0db859701061ccc51f80d1016500b638586a70e7a04040168a9282030c74080813b14fa1c2c046828b07a60a4419f850303920f2c2cd85ac85170fa4553834d0906290c38b85b901f22b142e18abe82771c2c18e81010d4e1cf414686c12ed608241458489093a2afc21685b902ba146c2d685030b1a5fa455341018d4e1cf4385813b17f600b69d683d5066e4bac37e800104f24fb4111816b02fa06dc2d6955108560e441438077147e521498785970c5600b41388100827704ec01a431d994e2b2418e8c9f001a1cf41ea8175066e4bac37e808d192a494408e820d19521a2c382932710ea478459e863904425a9a18ec58915920c262d693ad00190bbe147960285271c148e1853685170a4c2508160850f0364bb5420f86222f1a0fbc68f0a125b4c463914706221acc246803d23521644143828b0a461494bd440c98d1e1ac493185b90a12217c0644167912e218c34784b10d9a028418592de819313645b6933d01924524432816708e615f40fa85912cfa030e0618882833b0e7c11486fc824f49bc68485b719ed03865348921066a2aa2060c8d91551023664181f7175e5524643808d168a004461983e90182321435880e111f643c444b91e5113208ec31c9547190214cc0ce8c7e81c300ecaa48c8703ee2ebc1f48c832f6a456463884bd190102360088c33018232141e982910d4e552464381f7175e320c0468c7f0a66320440081270b5902360088c33018206746424011aa92321c0fb8baf07d2320c18880c1190a1ac400880e10512010c3658b452aea023463f864b19024564bfd88f70476280c852949117e907de0608c851906552464382ef03ee196caba869118fe2d14146820f18660f9c046864b1902456447b90a529220f745fa42ef818232146419549190e038417741f783ee23fc42088f7214a23ec40480c1190a320caa48c87139e083c61983e7066a2d14353828d0076082402085b906aa2aea107c0c1041e32120fbc0c1190a07dc177cc33041f20641fb41f79906552464386b107ce00448ac804319022d1414696bc81830fdcaa48c87018230cc55d829b2a92321c0608c33190631e4107804106122ebc18883e90766004a0b2c00d16b1030664183e702ca23dc8ac8c81118e0044358868d0f6e20b40608bae82cb1e24a058c8281c31ac41f388c52106456488b97b5097e) (q (ReplayFast.packedGroup 6 0x572c04286392c8100260598009002a013e0068ab8802b03cc218848d002a032414880891122223c8a4887311de022c944804f1619022600a82912d1603ca027c3d30d4e492200fc49109261de2004c01f019200242ff804f10de02246438ac90117147c6b14089809e21bc42e801f001217fc06482150bfa00dc197801505421c1c24680b30a3e4c2c6b180b70a6e12bc0728473128e1e548e4952d014e022cb16404f8166032419787070bd61ce428f87eb003e002405291772c7a42ec24685fd0c72013c45e861d161202249798ae68113162429f8b58809f032400480a522ee57f40c6818b065e1c1c2f587390a3e1facb1e8289010a013c38d81971611013e00a894722ee57f40c090bb0a3e123400f85ff019208442fe8037041a0a843838ae70112013c29b847110ea218c98580e52a5a1e9458588430efe18ec08240898b6a15bc04440a5a0de45dc6438ac9252e199cb5c4089ab42054c66980cf016100260048667011245dc0528c872d722b22052c0890012199c32d80c9065e00541508707016645dc2f587390a3e10c4011894d259e253c912963d0fd60a4c458854310ca21dc25780b701ca030c2df4089819222a404492cf01650026004851f01650026064832f0e0e17ac39c80a500121faa052c0c9115202249678ad92ee6469494b408990360cbc643976d15910026064906f252e2b24064906f252e007c2f58739091a1a5445e8ad90862008c967894f244a002445884730a86219425780e50d8604ca00ac01f01921c1c2fd85eb0e720344273851f002a278c4ef8b5118821a5c10b832f05061724052812f24765f3c1578263023e022405481210f4a0d5c45687ff103e206c0c591e120de1fac302942508521dfc3ce82dd02dd04be19782170d2e1c1c403880b109e20743c7860506ae14d41a98caf194e178431d80ac823f1724141832f042e1a5c28f87070f321e1c3d287fb025e047c0a282af100e200c42787a920de0ed40c6879302de18140ff84290ef105be30f8240828b172404480a8825f0a0c19782170d2e1c1c45689f5031a02a2052c51f08e611b414940898112124c05240158bf60344273801f002a032208ac00d14ed005600a8b7b022a16245b48cf91359045631c92f3170e18ec5c440158d2a085c011801518d10346064800d15b22b2453b8217021225344598181101a560c097401f81e6034406487070bd61ce424680b30a3e27dc218895109ee44141d488a9116245dc43b95fd12aa358c044811f003e15042a184190fd60cbc19889472f51007e05980c9003e0342082c44f0bdd007e39c851f12a20ea4383848d003e0394284846f220a22a48bb95fd116221dc4aa80b70862358c08f8089116620344fb85eb0afe220444188512392029c10b8547022a1fac1988105089e10643bc8a1114ae45c44c34105a20a22a43458104822b44142bf888711521a2c38e81058d5e1df415195f081a302cc06880f3801a2b22068c51f01921c1c2f58739091a10c44a884f7220a0ea400f88a9116211bc2eb917710ee57f44aa80b71ac6022408f80d1110a1f542bf85431466063a068c0e510ae144a064c00d154902de28f843112aa058c29b401585060cbc21881091a82005445484012e3d029628f8283065e52041da408d891a032201dc2a9011a02941e895d9016e2f0c1f480d12c022d7401d87bd11fe21046168ad481a3023405b80a507a257645e183e90552060414d855f197102de046877519b10296046800d15a9023604683d328f2023435383d31002025c2d6408d8eea003e154808d001e029401d85b9001a29a419f932b07de0a6c08280b71595029601d82a9011a003c35881811a4202948a480d109b10296154808d030216e4385858f0a3603ca046c0b3001f0aa41e88339011a00ec0528b5f062e003c22c83c7079632ec14b85b706462b640f88f85038e400a007c0a516be00ec1e88181001e0f8c56c88db0276083441f88090a8e57645e3400f814a2d7c348831707a200ec19c95a7068a0f141918bc704fa0a7435982d9197616dca62803d1122321c44b86cb0c72003c21240a587a200ec19c80a5030204541f183b8822b1cf4478851b12fd02961e881ea811b0aa4046833907a21b54668803b0b7202940c083c707c65ed447f884102762b42052c03b06720f4438789ab196a080c1c9851b07c623c2046c03b0eea0aa404685fb16be0c5c08a8323178e1acc13f80a5190e05141e881518ede053e0b592f6828b2d7c35983170bf61cf4c0d8c0b2b06201c406884f119e42048c78813084e141472789890eb6043208ac08d103202ce0068ad8814b1a2c2f58739091a54a4bc1408d855200ec2fd808d0c76029447e878f11f6202431c868b016604541e88a69152a2b4cac18498822b426c08a83e914fd0456164808514d22b4c13f8236816718e42dc800d2d7630f2052c5b90e7a5ed463883e3014a00341e8833904a2315410d408d8b721a2c04688c9118a213c84188c12f6a31c43698603041a02cc068c00d014902ce39e83d10672086a046c6b128521b2c04686a507da0b22052c48b159501be5d4836900de2e840528175173d01be0378bab06d22e8caa48bad0b722e7406882d680df0da45d19549175a16e40688b7f014a2e7c5d19549175a16e43588369010a07c42e8873d06922e740598b9b092a) (ReplayFast.packedGroup 6 0x2840fc8646818b39ec74884011d01030e06f85808183041c02380e927dd02d605a96a0816f24bc49580c915f2055c5578387028e0212059c485106e5d0a051c00f14d10226581915115b101ee536800f15e501260cd83f48063003c3588031010a028c05983e307ce0354024808914ca01ecbaa828d2ef622dc556830b11920824b338689221502ce35891170e320222051c4a50063028cb8d87190061028e97685b507d2456405185b9071d028e14d80a2809f012445a807b0d62033c8ba85b50fbe456402788c7001e1d84539842f010a5b4c347868d00322c1a051c6b1019e45d42da91590146030435891170dba1b4c8ac800f0ec2170c24f90b514e606040ba919d153e2c1c04b802d2ed62bdc1d2808481472ab4228807d8a4e51d203dc00f0d62029c38c9755222e1d94b8d83e307ce16d40428a65155a065c146849f109625aa027c6b10a0a012402780a70e325d5488b971b07ce02dc042404f8d62033c8ba80a3009e003c358876122b2445c2288a730da61b7403d8aed0b722bda03dd0b5030246745838097005a142457b404faf6a46344b540498d62013c0248663053600c2027c04f07de5134018404f8a7e0342024c29b15b631746388d2a801f003c47b804900aa0342007c0c5001d012602a8088801f01540098055009e02cc072800f00aa004c38c8c7111f6202444b88f7214a23e443e887305421ac402480e107ce12e4a1282f080c31a9439e84950d221d6c77d80a1055a5f0413e808500b71b040b04049923201540098691062e1c642dd80530a1231c447d8809112e23dc852805b092a148447e878f228e23e443e850d018611c428282a101c21e048b588bb0b1e006c2238107092634ec0c780850fa6012403e405b954e247c19a400f81ca01540098c7111fa1e3c47b914711f221f447d90f110121a4418b87190b76014c06182a10d621d8402d808507d201f44f882eb0eee09642c4800f0f0222ec00d86210922018202dc0e500aa004c34883170e3216ec0298505018618e415086b107e60a5c02d97ff2d49016e385881922221a4c134832b00f61b0406a805b07e61d0c0a595a1067e4ecc922847a81cb01540098c7111ee429447d889721e2202434883170e3216ec02985090a0a02cc072808501e6599c57881b3157d03ceb338aad12520cd2072c0550026142434883170d620fa413f919f27120ab2059c0551076420c05980d198e2004a05bd667155902ce41d908300620156061863925e6015405b88ff108223dc85288fb112e202449b8335016501562e880b711fe210447d889711ee429440488b924e60cd4061863b019e1ac48c7850521e218e43488317085e021413f82e9017e448c14d815300aa2ac4308928d053e083425393890555033e1f484a4816f02dc042853f019d02de06186390d621d841f492ed22b21ddc01a80d10bb6463c4629417016d03463b08777006a0fa434892b70bae034205bd2f3016d03463b082a105b61ddc39e8323018618e418b84bb276220fc3978021044220247f692eb1dee151c979925a8187030c3488317089a231484188c9116e010c068842f07c61ac40cb813d0b6a1d8c07284510c4606c431240e58d62065c09e876108c22d62068c0c30d220c5c7e88719085e0222067c42f0061032601a8afa81871a4418b844d118a420c8fa88c7100a1ac404283e904fe238c17491590a8e5f040fe82532ac21ed411f40b7a2b202ce14d845081634ecc56240a99606002457940a7814e552457340a781122b8a052c04f15c5022e1a3812281132b74027c03111ee1e2447d808b010a0224572868d009d022e01888fb112e43c440486b101162aac1f7834b2afa29ac187978307d2467c9c497c08117248c492808b028e2b92045c03111fe210447b90a511f6225c40486b10ec2249418883352f0629ac04b80f880631d840528085014e5ed48ac85b516b22b840188aab0d720a240548ae5011658a4535824d003102a605397b50b6a1d845ac8031155602940428923124a051a053c137014b1ac405380a5032e04f2052c7610149029e8ac819715c1022e358876111f6022c042819715c204f48ac80a58b6a2d6401883e71555022e47d88330ec25c6c97686dd0b6a2d64018841d155502260cb8ae1112e1ac43b080a50c7218ec56f921121ca022407c809714d6022c8c740a5912e22e435887612852188c07c8447012e29ac34886c90117141424a8d3a8113225c358868f0a12463c535828d2d7a29ac44b94290c72142434786b115c25e4c56f8711021e51ac56d90e51295013e3a88aca802b524c55c40098012005406480a506ce0224045804f0d520a44054408b814e022a054c00d276e23b444b87430562241c8508b08814f0294004809706cd02961b380890eee56f419181150192005400695cb042e17ec55c82b11612229431c954706f20a0408640898012022435283ed002a013a044c0150112013a045c00d1619022609f8008802b003455280b30bf62cfc0048b0b002a1a2c2c48b0d0e9223b440485af01121aa44b78a76811300242fd80b3167e1a2c3a488e522ee1254477878f11da225c552851f0b1202243fe8427099a141471d97930cbe1acc584858d010a45c40b24089892a2bf42fd86390c762c2497986b90c622b9c5ac94692c66432a00ac015012e29da00ac7930642)))) (q (q (ReplayFast.packedGroup 6 0x37a021ca7711ae29a2010c10d00420a840a8402180420a841f080210542043c1eb4021869600841f1814480430d2c1e8805b00420cdc1d196a700e2471431c823b0086238c037405b826e016c358813b222e1c6467783d119ca003c0a08c52827723fc420800f0276004a09bc7450695016e1a5827f050609f418b86910d62043c0378c6300b6463c4629083028e31c40298c53033204da02dcc630e7a142402d8c3a828f1c5c38c845122e2314a0a2c10f0e7a0a841eb8337180e48840ca40e58e7a0a8435383d507a6003406280b701ca2ac447b83e7214a524ca48808504fa082c1048ac3011a2baa0a0d37f027504fe38596550d4a1cf406781611b3a1cb46aa9112809b1abc3be804c827b23f4bf940c78d3e04f4ab580c6827b192c31a9463222504de217939282672ccc3529074825f173c00b412b8b1200340544125865e1cc2091c00f14d504861f383e900dd047e0608af28147028c56a41159592003c53341139a3a2f7c8b88cf0821f0f44086c00d001d033e067817704620a64017406b89f619dc38783a3066e49140bd80d6800b1c3c0b681bd037e1f440e084fb0cee001419b814d276a4914125862f00d5001633584550e1e17442b08149032206d400283ff082a13fc33d9230820f2e5480e84051fd9000e0018eb2820b11bc9ac40f78e1e0dea035c24701b20c0c03540f38bd21d6c02c40f1816a0fbc0f240ed8e5e0d3a05ac00d016a181c0dc85e4816b003419c80ed08f245048b683ef22d255ec1a283470116246c2d6843b0169016e352805a80af42dc3ab805681df1b0403a40ed81fa53649e690d281d70fbc86f40c9819216ec82840e99e5a3cf479c40e784ea1372072c031160103861f38a6481bf2a9c04b8a6481a31234284963f04c9033e1a0973a819b34240048d1e81932f542db8bce818b003404f408995e60224564405b892a016a060caef001e29b2055c09707ad027e04f8a992a922a9406080b70b7202ac54b87190a4249d444e80c515222a542d785ad0ae21a942f083ed010a1adc1f4975724c61364249887f22d6041c183818e816715c438c85b90f020b8443d865f2f3902ae2e881530fbe2a7caa48aa5013e2a6405b85b9231a23ec45c80b303d2030447e878f0bc215bc8df84470c4618e405585e30a0a23fc42085ad092a45e43998085072e2a841f4811281671f7c54f80b305362a42059d549154a027c54c80b70b72463447d90f10d6a10bc04283eb016606040ef80bf268a0c4455040c1816e03145488aa101922a8c06686d301810336aa48aa5018a2a440648aa3013e2a6440a8a9481932a84aa48aa5001e167453140c595425524552809f153202dc0628aa3001e0f9c531808d2a920062062caa1016e039c060c09f1532552455285b9211e0c0454b87170ba21f7c54f409f893e5524552845b15462a84018800f0d6223ec53188972ed6021405b83112f060062048c085077a0f6a03fcfcd079901d6109809e80db1bc419240658e860912011c6950045017e39e881280a311d402f4037885e112a003c70f0e8205fc23e4003800e000c01b800d304e10f201cc40b000a088c0954037800606f40b58fc8800703dc00394d12aba1aa4076807f001a070c0ed81d501220fe40288fbf1e6600dc0ce8fc900ca000c28a84e9048601b437e40039f0206747998337092a1aa400190b100da0e42001cfb7020e3efc82384f90a92118c19481411bce3e3c3e5836504aa03ac001815b1f3100de083955d092a534435480ed304e0aec1608273019a3df40d78f8f2bce3edc01b825b1f6a03ac2a4803908c63eec3f7847f02aa056c368839f1f310146003807f001a557407681db29a24eb40ea9601066e1254048959d0e1e1aa40d18075057609cc06681af2bce0304062815d02fa088420f8050818b3e2c1bf8ef48183001ca68955d0d52024403a80cd057606bc160982700fe068c0e181d50476031450695c3035a159476a825508c6056406040c5801a0cdc0ea8363072101d603f80070386534400681d507f202441a482a11f923d0c1b987cd0fee01947f493431fae0d9415f807480cb53440ce870f2aba1aa4076837f00ca0d6c37e824f02fa0ae41e14091800e070ca68800d1c2a133c6df82c106c634f46fb407f800e369caae81db1eea070c7a9800d0e1e534404880ed00fe3d840cf837f07420e7cac7806b0256145400981110bb6159203fc397080e3d6c15f82c10df901960768702800f001c0328da7001a01fc7a98f2f06be0d8c7b080c502d6076c0648013080e3d6c07891c504f25e7c11282c3056625dc2b540c980ca01fc0f88f52818b019403f8f53000e003479783631ec2100c7b5407f80fe001a032c00700ca01fe0b981e680cb001c0068f2f06d601fc1b195f904ba0d74032816b000d01fe7be81a51ce5019672d81a51e65001e32380ef000e070c78a81f9279a575420084c901aa4c3a003c647037a001c07781a7245e049472d8065038a33341b084e31e55019600381a71d2a191c077922f024a351c09c93710f8e1eec0e181c5001a33342b583490f3e3db400985d703f24f3479580c500ca0b12003c64701de398c76e81bd1e4e001c9178124800f058c08e80a10c8e03bc03f81a703860034a8a84a306921f3441580c902f25754200839d000e3d6c12e8f571eaa0af4a2440c9823a) (q (ReplayFast.packedGroup 6 0x1a9c00c93cb2752004400683d5002a00ac14693ad0e7a505496f82d1047a4ef4a90826b0f1a434c036968880570eacb9b83ff25bd0056008800d07aa4bdc00c8011001a4efc1ea93cb0d4e5484a6c82d5059e08bc00a803f27d200ac2204015802201f400640118002029c008808f018900460f6808700021dd40038b59002607b40538011010a10e4041801d23da22548a491a109b2005200ecaf309062ab2008c001014e1dd4003801115e62ab41f38a430969004600080a7003a00b40088aa713fe1142008c001002614841f38a4311d60042016c001003a029c009877515922ae458491ed065e17b438d888f12f22b6200cc7750002001c055834902ca01dc05b801907c600b402181ed014e1c643b488f7228e42940408349010647b408040438eea01dc055873d041602149918097011100b63ba807700ae025c03b80070eea00040558019005a015c3538af315ce0f8c05b81ed15922ae405891ed091a14240428891112a059c8d084aa805b1dd41e98ab900022b9c39e802d1592082c02180b1010900b6003877500022b9c57980b723da22548d094930101006603b80ab005a1a0400c81e3000202dc3ba80070692059402784df0eb64102027c7750872035404240198d0201dc055802d015e075c00380b70d4e0a8439e8019010a5dac10586c12ef6136c18f82710b5a013a00cc001016e1dd4003834902ca0a8421c80890162120c556808d003102c605b877515720e9400c40af8eea0004003868100ee02ac1a481650d4e1cf40ee8ced017e08cc042827d0872022418887ab102243c485288fb29264bb455c40ab815601de00683d525ee02bc24783d5275a1dd43858001000e1cf419b83a302fa04c42d6816b00ee025c1c887030026049c34c40af891e0f549d6870b00020a84003873d03b602bc19b827925c20e8c8e3817d023204c421185ad0d724c3c13584a72bae3d7c20381d11d5e4de47a840afa75a001c39e83ce8157027c00080a7011f0e8c07d811d275a001c2d683d500021dd45ac80b70e7a0cdc13c809724a2146c5858ad515de2c0438c92750e0a21bc993408980021dd40038b59011d020e0578ac880cf2e540838403080e3fda016c72f0002001c04186a70e7a294c9e8822101f6027c0168329051a022440085ad010e019c1e482f90891021e3ba8001014e021c02140898002294c9e8832906161cbc39e822101f6027c3958775000e2d6405b86a707a61d6c16082bd014e4a3402180a90e32230435880e511f61a2c44b80530d965e0c282863b023602c2016c0830e5e1cf411080fb013e29340008a530e7a08843538775000e02ac38585030106029c0218087293a1cac3978b59016e15bc0428311005a4a3472380890a1202be2418aa6805b020c04283110e16140c35388010eea001c05b82c7005a0e943478985155a2ae421380d081570d2400093d10e56020c38580070e7a1d6c2d6820b015601949f59139098e1f8a055c08500021dd40038b59010e023e58584831569021e3ba809681071cf400683d5066e03b203ec0072e39018e006857b0169013e0278087143d013e7368e990bba3ab2000c0010eea10bc2e88063018a003402786ed0d4e001c0a9934700161d7c2d6809715de2c2c1c280ab15a9018e19f804f8eea013c2958082809f0004003800d009e018c04b8aee80c7000400680630002031400680b700fa023c055809715a9023e1f3808e8157147c05b85b909b21ef48a488f70b1a42943339491011f025c55a407d800e0f4c947803b01a6019a027c0070b5a0004062800d016e1a9c39e880107a61c2c0ae851b0156013c5858ab902562b241d280850c9e0a1a027c0b70b72013c553832f011e01f2055c0070b5a1a9c40083d3016e2ab45778abf074a01f62348084809f16e48d488eb2292451c55a88fd009d019e14880668073001c05b8aef11e22c2a000c3d5275a001c39e800100fa00e424b85ac80fb4eb4003849b0b5901b68cc86550452379a000c3d5275a1c3c39e827907460cdc000819d091e4bdc1fc91c500da089439982230c56093a031c097161501165298044809301243ad93b10bae400a024c3bb202d00de571812315cd00c68cb81e0800f00c402480c50b961cf413c852f0a5a00dc003875b00b70e8c19b870f0e7a4b840a7834f0ede0e4434f821f0259001e0248031018a1cf413c859b0a5a0e8c2e585ab093e1a9c1ea956f01c6053c0038257015e040a024c031018a5ca424f8049036a018ca044049aa9200c406284f50df24eb42e590b7002610fcb9480490eb20adc02d8323012225c4397822506ea089c86a97fc80931cf4024405ba16e004c0f88031018a4eb42e5843f2e5213d4aa48801056e0c8c02d89712b7a01fc2dd8fbe80b708941bb836d09da3884ade85bb00fd01260768238806300c41a485cb001a01240428ad500ae07bcaa483e9156a0cbc9bb8a430e2e2b8c03e940280af552458540498692172c0249549001a00c402b80a700872c2c55a875d15a900c61a4849f2a92172c00680b700625dac02483d700b65d6c02b831705fa010c053404980925c3a02dd667129611dc24f976b001a02dc2e583d72eb6015c4268a3f232e161c1db4031aa920d2400680b7010a07bc0188ab9074a1c2c56480ab2e1900c63598311016e003c01888fb11ee225c85297832926) (ReplayFast.packedGroup 6 0x22448a491e111fa0f9c8c6845100220054084802280131dd40178009006a007428f800f0002006c62c8c6d018e31dc010827f085e01ba00dc775005e00d400e800f050600e40048007005a186c00880cd00360e94089402d8012147c0038021019a054c01685d1053d008634e848d0e720c5c0268c2f015a34742c68021112100e6004869d091a1ce40008cf1018e33dc67a8317009900be01a8775003a003c0178ae7003a00d401787750d3a2ae400385ad00020e8c0388b0b010a0244191822a805f147c42f85b92eee0f9c0909149032e04f2016c0010d3e5a74b6a9211040a080439683908047147cbbb888f10e6224443185b90e0a43e421880232ce20a944d184b2803b1dd400e40219012218c1a480010a12359425786610d5a1abc2138a71170e121cb6a401b801230aa00cc1d9066e4b841d1876f07f2089c8e3821f2299005600086d5004231aa008c001018d003e3ba8019002202dc0008007002a10e4042801b004e01ec18b800f15720a0c0cb8b090d5e00b401e801c805b10e404286c10e160f8c000873d0d4a1254016833704f20e8c910892d019e06543ad841f07f6301a016c001000e04fc054402796160f9c55a401b8002038453b40158eea005400c801107c602dc29f8001000e1cf400d808501220fa40e48a7715e62c2c348827f0d6600f456486a5092a009c3668505005a42b4895805f02c21d6c9e495e706da00bc87295a2805f06ec453934e805b00441f1833f2442001c38580b70a7e000439e803b032a15c401692f701165954054402d8eb64ec45298068804f00643ba800100360244008808507d22c2c53b827f016e1acc0038af3007a2b240e4851b067e0f8c4639147100a00ec2b892d305f606042828061078d006e00a9110803314fc003954916b1005629f877500221c2c000801506460f8c39e8019066e065ca0493b507be49140a6826905e60bd4adf847a803302dc1f1800120d643a400c870b002a0c8c0038b590e7a027c0fd83d7003633b4016802700b2032c397826f040d009e0a6809f000241ac874801506460f8c39e819703ae1b040a595a101b234ec872845d248a009c210837d01ea518471a84371bfa00fc201827b003900b638580010072300200dc00120d643a400c873d0e160054191800709525ee40e5802f053202640cb86c12a4a01d422e82692b7e1f0200cc00106461cf419f909b03920a5c99587590eb600641c683950e5e55140e685e880330bd4124812902c100560009194802300440038775002a2bca008c7750a4202dc2db80110002006400e82cd23da1234448914922ee218c44b84d9113a2c2c53b801b0a120c5cb698a55210e463c257808501aa18e423686af084e2c2490895471606435432285ff0db23ad200ec0010039006605b8001003200b42b880a2805b006438c80b70b6e136443f8001230604e40518719016e16dc3b488fb21e213648a480110002362494988bb030207a43338ced03ba021404892e68033129c008853f00021cf45858a77062e0064016832300721b0406a905900ba1d6c592403980020112016d009200e1d6c3978a53245e019a00cc0b70ae22b62008c0b70032004426c914910fe1e3c38c85bb00021da447d90f1005a29d4534857125a64a4c3c0916b1176006c5b681f5088e199c24485051a7602140489290805b004400c8521016e13648a491ed0e3216ec3b488fb101200e447f884111ee429443f802d11760fbc00fc6590cce003c0009311156a0ebc0c5833307f2007c04280910f4212ec30a82ac80730004482800f127100b602580470a9d00ae00080a2803b045456340198022001c00ac00101810046003801107fa2bca008c01107fa000453b83f9010a0c3413f80b70b6e2c2c19186b3007a2b241f7801520061d6c80c4015861a071c0ec81db002a3ce47c280db1d71005634886b3061a00041eb83a3066e471c11d91e510221e4440288cf00c21414b6940118a4202dc2db80010b1e22548d083ef07fa29dc4618ab88003001c00087750022060400c802b016e007401680150076147404b8038805b061c00c401d814a2b9a00ac0150056021405b801d0eea001c0168af315de2afc38c83110a121a3c029402d802a00ac04280b7003a00641d6801103021dd42908cf30072251c4a181f7159100ae0008013001a07c400c83d300c600ac008801907a61cf419c80ed0522037400e8fbd0d4e001c03292830d32024c11a82772a2200bc20f8eeb0e5200ea015c01100320f4c19c829101ba4a1c031801d002a073c0739109115e05ac078401d80320f4c148801500221dd400086a7000e1cf42da816516b2004c0c9928706724b3405a81270192073c0768cdd06221acc345801d2f06241c3668505035213ec073805122125bcc17780f9078616dc64d401d8002001c3ba801500260324093831116b207c400c83d302ca1cf419c80ed250e0f8c2da80b500220a440c086a7118e233c3ec8841081e0e5c49d845f023a08a40d580a105aa03cc07f8328803300640088001000e1cf420b8278803300040038011002a06043ba8165018a00340538085003a5d5c21c8521024a2ae200ac3f900325dac24e808b002900661e980158022001c38586a70e7a1b0413340118d4e00649e593a9002200341ea8015005600b4874817321a60cf419d8286805b))) (q (ReplayFast.packedGroup 6 0x4c008960700361d6400b8019001a1c3c39e85b50bd2002c63781cb00f1004600080032b9e004400dc00f001a005400980070012000c00083231c4256f416985b900331b9c39f4011801a0054004800f0002000cae796070eb2001c0088e212b7e1b0408b828480230054004800f0002000cae78013003207347cd81530021006605c800c801f0054009800700060604000810b0342026400c800f0d4a1d6400d919720023f6c0008007059656f4169848d0b7216448a4812109b1006e0018019001e00343ac869f000e042c0d08099013a000427f81cd0edd006600a801b0d5a004c00380030302000436083230032007427289712b7a0b4c690807e803b00540098003001a1b9c2f44019803600742e885e8802b005400682190006001c2d6801f082d005e001800d0e1e001c39e8032802b1d6c97b800c8027001c00197b9001a1c3c39e801306b2005c3528267002a00643ad92f7003f1d6c0038003001a1c3c39e86a504ce0d640e584a91c1a54440b58733004a0a549cb83710ba24d1a00cc6a5001a1c3c39e81cb0012000423280191802388400ec16b0049005e0018007001a1c3c39e80130396068404c809b06b25ee400085ad0032005c396801d273205ac835801f0c124004bf394852e260dc418281d3268d007e0008003003a4e64835816b000e004c39e800d0e1e0d642d68019002e1cb4254875901ee0dac1338481290a1aec0a197132dea074c804401d8012001c001873d001a1c3c1ac85ad0396068404e96070eb2002400980010e7a174407780312e26388200cc0090016006cb034017ad4e0032008c001000e3f7418b81268007000c00b8011001a0024000853d06de5eba00bc01100060034004875b0c8e4e9455b401180060004835800d0e1e1cf40db40038012000439e800300221d6c31995c30036005c4b8934f09ca0ad200bc003002200243ad95c3000218cca68816b00e6004a008c00300121cf409a82210006000400495d7026a00443ab94d1001a1c3c0b581df00320772008c00110021a9405d40038012004400b800303e2007a001c011001200040018017000e5bdc0c482d30eea001c68483e70039005e008800116820c34037800918ce07c400b801d87f2605200bc021002200045a0830d00de002463381f129a20f8c20082ff03ba0e0c00b400380120004008802129a2001c0118b41137e317c633831506260c340f8801d00de000c2c087b10eea31dc01383e305fe07741c1822c804f07c42dc8fbf1f5613640ec878f1e6630f408285e2804700240008011000e007c0f8802305a6009c1fc8faa803f001c00f8cfe804f001c1f387751a110046008801d00290046188802100021cf400882b5004e1b0403740278002002439e82b5000e062436082d2802300540108011004e0c5c0008007001206244ad895903e20c6c18883190012000c7128fb701861cac396850b025e1ec484c8fba804f00240f88311062e0004a68806f1c4a3edc2848b3302665a3c36785d10be1004618b8001002a0c44a6887570052009c03780112a922d0a008c00129a21cf4360801104da255c3678b350ba2111c0598b36805300240f883170002001c0c4817105a614245a495492d1e2dcc2e8804105ee2d82010c0090e42008439e811080430084014800116820c44015806f07f2019a015c06f00121c84006875b06c60fe4116402980420024390800d062e319c0f880290eb60dac193402980420c5c6338007004e002400e818503e2270c4df8313062a1c84006873d1cce0a9c7bc83652b1605ac1108f5f01d2057c7d185710055009e000800716720c5c62f40218eea0082011c3a7001100860048721001a0004003801f004207c40118b7307ce009c3ad836b06c6006c7be80092bf2000400382d3001a1c3c1a4802902d214a40cb873303fa2dbc31c97fa804f0f9c0008007001200840f896cd05a5008e004802103e2001c00082d30e42003439e8315062e0c4c5108a1d1a120f9c0118183004e399c1538f7906ca01040b582211ebe0bdc074815f1f4600ae2bb923c804f00341b583f908cd008e72e8f51054e0dac7a640218002001c5b5831719fd007e004800103120074b89842f002500761c5800880371cf41104015801a000400983f12e250046000873d017a41cc3528094801f001c39e825e801b0034004c7750012003c0008a6b001200040038a6d016e00240008a690022147c2dc800900020a6c0708a6509b21ef48a488fb11ee163487890a50cce524404f8153085e0cdc1d18391010a0d0c53a40118012000453b400980120044aa48ad8802300ac004c775001e000405b8015006e00840088009013e00745858ab90d220c5c2e8842f010a0c8c024839a8013004401080b70eea005428f800f000200dc00484a7003601542dc8ab5127a24e401397e90f7a0e242c688f711fe202485288410746174400f841a8037006c5854011801e00043ba80108043003c0008775006e0a6c39e8221001e00043ba803700161cbc975809f0e121cac2b780b7002a147c003801d161602a455c921122260a0c213820d0a6e5cc442a401d80aa111455a401b8ba20e8c0a98337085e5a9c8e28411010a18e411d83e311c500263ba8009002b0004003811e80131dd4004800f0002004614d80368013007428f8035005e002442f85b92eee) (q (ReplayFast.packedGroup 2 0xe8c97b91c50016046406b856a800f00140048003000e4f2c00681bf038601aa002c00327524f2c00680052811002600182ed0019001e00180fd279a4ea49e587d129b232ac0068001066e2adca048391040243541fc821f049d000e3ba800700060034387873d06b2002400a8003000e003400797b90952) (ReplayFast.packedGroup 1 0x77e00040018005052e00341e8805a800b003400183d101d5000e00183f90009000e006870f000e1cf40018005038e06fc0bf8337156e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39032 : (runProg 6 (evenMask 217) (s39032,get4 s39032 0) p39032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h103 h106 h112 h120 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R Z7648 u30 30) u46 46),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4596 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),(R Z5373 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6514,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z173 68),Z3725,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1030 53),(R Z4775 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),(R Z5667 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),(R Z6835 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,(R Z3894 u78 78),Z387,Z387⟩,⟨Z1177,(R (R Z4890 u78 78) u120 120),Z1177,Z1177⟩,⟨(R u103 Z2028 103),(R Z5822 u112 112),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z599,(R Z4238 u120 120),Z599,Z599⟩,⟨(R u91 Z1373 91),Z5181,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2268 u60 60),Z6174,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3322,(R Z7419 u46 46),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7691 u30 30),(R u65 Z27 65)⟩,⟨Z892,(R Z4635 u120 120),Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5397 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6602,Z2623,Z2623⟩⟩,⟨⟨Z228,Z3760,Z228,Z228⟩,⟨Z1076,(R (R Z4795 u78 78) u120 120),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5687 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2785 117),Z6893,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z456,(R (R Z4011 u78 78) u106 106),Z456,Z456⟩,⟨(R Z1229 u96 96),Z5072,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),(R Z5864 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7168 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4298 u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1423 91),Z5227,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3372,(R Z7447 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3619,(R Z7738 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z942 u27 27),(R Z4672 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1762 u106 106),Z5531,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,Z6682,Z2672,Z2672⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3806,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1116,(R (R Z4842 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1964,(R (R Z5764 u106 106) u120 120),Z1964,Z1964⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6992 u30 30),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4044 u78 78),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5111 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2194,Z6006,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7249 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4406 u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1479,(R Z5272 u106 106),Z1479,Z1479⟩,⟨(R (R Z2426 u15 15) u39 39),Z6338,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3418,(R Z7484 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3674,(R Z7837 u46 46),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z4751 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5565,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6769 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R Z4871 u78 78),Z1137,Z1137⟩,⟨(R u103 Z2009 103),(R Z5792 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,Z5157,Z1325,Z1325⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3211,(R Z7349 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z754 79),Z4510,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5303 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6442,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3458,(R Z7568 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R Z7656 u46 46),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4606 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5378 u106 106) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2600,(R Z6534 u30 30),Z2600,Z2600⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z4779 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨Z2753,(R Z6843 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),(R Z3980 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1181,(R Z4897 u78 78),Z1181,Z1181⟩,⟨Z2044,(R Z5834 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2956 57),(R Z7128 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z609,Z4258,Z609,Z609⟩,⟨(R u91 Z1381 91),(R Z5189 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3331,Z7427,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z7701 u46 46),(R u65 Z31 65)⟩,⟨Z901,(R Z4650 u112 112),Z901,Z901⟩,⟨Z1720,(R Z5402 u112 112),Z1720,Z1720⟩,⟨Z2645,Z6618,Z2645,Z2645⟩⟩,⟨⟨Z250,Z3775,Z250,Z250⟩,⟨(R Z1098 u30 30),(R (R Z4816 u78 78) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1928,Z5697,Z1928,Z1928⟩,⟨(R u117 Z2789 117),(R Z6907 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z464,(R Z4019 u78 78),Z464,Z464⟩,⟨(R (R Z1233 u96 96) u120 120),Z5080,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5958,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3094 124),Z7190,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z663,Z4374,Z663,Z663⟩,⟨(R u124 Z1435 124),(R Z5231 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2347,Z6286,Z2347,Z2347⟩,⟨Z3378,(R Z7451 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,(R Z7754 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z954 91),Z4686,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1787 u39 39),(R Z5546 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2692 u60 60),Z6725,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u103 Z311 103),Z3828,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1120,(R Z4848 u78 78),Z1120,Z1120⟩,⟨Z1969,(R (R Z5769 u106 106) u112 112),Z1969,Z1969⟩,⟨(R Z2880 u64 64),(R Z7023 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4048 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1288,Z5130,Z1288,Z1288⟩,⟨Z2207,Z6018,Z2207,Z2207⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7283 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4418,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1497,Z5277,Z1497,Z1497⟩,⟨(R u103 Z2441 103),(R Z6362 u30 30),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3425,Z7504,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,(R Z7849 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R (R Z4758 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5571 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6784,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3875,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1153,(R (R Z4876 u78 78) u112 112),Z1153,Z1153⟩,⟨(R u103 Z2013 103),(R (R Z5798 u112 112) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2932 121),(R Z7078 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4174 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,Z5164,Z1330,Z1330⟩,⟨(R Z2239 u123 123),Z6110,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3234 u64 64),(R Z7359 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4562 u106 106) u112 112),Z758,Z758⟩,⟨(R u32 Z1562 32),(R Z5330 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2507,Z6462,Z2507,Z2507⟩,⟨Z3472,(R (R Z7593 u30 30) u46 46),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z7665,(R u1 Z18 1)⟩,⟨Z873,Z4619,Z873,Z873⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5384,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2607,(R Z6550 u30 30),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z4785 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z5676 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),(R Z6852 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1191 32),Z5059,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2053 u39 39),(R (R Z5843 u112 112) u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2977 121),(R Z7134 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4278,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5200,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2319 u46 46),(R Z6218 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3339,Z7431,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7720,Z35⟩,⟨Z911,(R Z4654 u112 112),Z911,Z911⟩,⟨Z1729,(R Z5414 u120 120),Z1729,Z1729⟩,⟨(R Z2660 u123 123),(R Z6638 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z264,Z3782,Z264,Z264⟩,⟨(R Z1102 u30 30),(R Z4820 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),(R Z5753 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),Z6940,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4024 u78 78) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1244 57),Z5087,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z5974,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3098 124),Z7197,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4393 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z5249,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6306,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3385,(R Z7464 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,(R Z7760 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z4695 u120 120),Z970,Z970⟩,⟨(R u103 Z1796 103),(R Z5552 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2706 124),Z6736,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3833,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1124,(R (R Z4862 u78 78) u106 106),Z1124,Z1124⟩,⟨Z1973,(R Z5778 u106 106),Z1973,Z1973⟩,⟨(R Z2885 u64 64),Z7042,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4142,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨Z2216,Z6042,Z2216,Z2216⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7297 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4478,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1533,(R Z5285 u112 112),Z1533,Z1533⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6382,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3441,(R Z7518 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3708,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R Z4762 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5579,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6796 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3879,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1160,(R Z4881 u78 78),Z1160,Z1160⟩,⟨(R u103 Z2020 103),Z5806,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,(R Z5168 u120 120),Z1336,Z1336⟩,⟨Z2243,(R Z6130 u30 30),Z2243,Z2243⟩,⟨(R u128 Z3247 128),(R Z7384 u46 46),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4574 u106 106) u120 120),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u91 Z1592 91),(R Z5336 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6474,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,(R Z7639 u46 46),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7682 u46 46),(R u65 Z23 65)⟩,⟨Z885,Z4626,Z885,Z885⟩,⟨Z1680,(R Z5390 u112 112),Z1680,Z1680⟩,⟨Z2611,(R Z6562 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3754,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R Z4791 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z5681,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2761 53),(R Z6874 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3993 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1200 32),Z5065,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5852 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7154 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4286 u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1405 32),Z5207,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2325,Z6246,Z2325,Z2325⟩,⟨Z3353,(R Z7440 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R Z7733 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,(R (R Z4659 u112 112) u120 120),Z916,Z916⟩,⟨Z1738,(R Z5525 u112 112),Z1738,Z1738⟩,⟨Z2666,Z6662,Z2666,Z2666⟩⟩,⟨⟨Z277,Z3789,Z277,Z277⟩,⟨Z1108,(R Z4825 u78 78),Z1108,Z1108⟩,⟨Z1957,(R (R Z5757 u106 106) u120 120),Z1957,Z1957⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6972 u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z493,(R (R Z4033 u78 78) u120 120),Z493,Z493⟩,⟨(R u121 Z1268 121),Z5107,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),(R Z5990 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7228 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4398,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1474,Z5257,Z1474,Z1474⟩,⟨Z2404,Z6326,Z2404,Z2404⟩,⟨Z3412,Z7476,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,(R Z7787 u46 46),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),Z4708,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6754 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3841,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1128,(R (R Z4867 u78 78) u106 106),Z1128,Z1128⟩,⟨(R u103 Z2004 103),(R (R Z5785 u106 106) u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2920 57),Z7056,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4157,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1314 u30 30),(R Z5151 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2222,(R Z6062 u30 30),Z2222,Z2222⟩,⟨(R u128 Z3199 128),(R Z7333 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4490,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1548 u96 96),(R (R Z5294 u112 112) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2461,Z6418,Z2461,Z2461⟩,⟨Z3452,(R Z7528 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3715,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z4768 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5663 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6823,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1164,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1164,Z1164⟩,⟨(R u103 Z2024 103),Z5816,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2944 121),Z7109,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4218,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R (R Z5174 u112 112) u120 120),Z1340,Z1340⟩,⟨Z2255,Z6150,Z2255,Z2255⟩,⟨Z3317,(R Z7401 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4590,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5355,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3496,(R Z7644 u30 30),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R Z7649 u30 30),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1612 32),(R Z5374 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2582,(R Z6518 u46 46),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z174 68),Z3726,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4776 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R (R Z5668 u106 106) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z6836,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3907,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1178,(R Z4893 u78 78),Z1178,Z1178⟩,⟨(R u103 Z2029 103),(R Z5824 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2953 57),(R Z7118 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,Z4246,Z605,Z605⟩,⟨(R u91 Z1375 91),Z5182,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u124 Z2276 124),Z6178,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3323,Z7423,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R (R Z7693 u30 30) u46 46),(R u65 Z28 65)⟩,⟨Z895,(R Z4636 u120 120),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5398 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6606,Z2634,Z2634⟩⟩,⟨⟨Z242,Z3761,Z242,Z242⟩,⟨Z1079,(R Z4797 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1914 117),(R Z5688 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),(R Z6897 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z459,(R Z4013 u78 78),Z459,Z459⟩,⟨(R (R Z1230 u96 96) u120 120),Z5076,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R Z5865 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7170,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z653,(R Z4299 u120 120),Z653,Z653⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z5228 u112 112),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2344,Z6274,Z2344,Z2344⟩,⟨Z3373,(R Z7448 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7739 u30 30),Z88⟩,⟨(R u91 Z945 91),Z4674,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1763 u106 106),(R Z5542 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R Z6690 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R Z304 u39 39),Z3823,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1117,(R Z4843 u78 78),Z1117,Z1117⟩,⟨Z1965,(R Z5766 u106 106),Z1965,Z1965⟩,⟨Z2865,(R Z6998 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z522 91),(R Z4045 u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5114,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2195,Z6010,Z2195,Z2195⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7253 u30 30) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4407 u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1481,(R (R Z5273 u106 106) u120 120),Z1481,Z1481⟩,⟨(R u103 Z2438 103),Z6342,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3420,Z7486,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,(R Z7838 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z4752 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R Z5566 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z6775 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1146,(R (R Z4872 u78 78) u120 120),Z1146,Z1146⟩,⟨(R u103 Z2010 103),Z5795,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4167,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R Z5158 u112 112),Z1326,Z1326⟩,⟨Z2233,(R Z6086 u46 46),Z2233,Z2233⟩,⟨Z3230,(R Z7354 u30 30),Z3230,Z3230⟩⟩,⟨⟨(R u79 Z755 79),Z4511,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1553,Z5306,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6453 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,(R Z7574 u46 46),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,Z7661,(R u1 Z14 1)⟩,⟨Z859,(R Z4608 u120 120),Z859,Z859⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5381 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6538 u30 30),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z181 1),Z3733,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1039 53),(R (R Z4780 u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1877 53),(R Z5673 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2754 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3981 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R Z4900 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2047,(R Z5838 u112 112),Z2047,Z2047⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7131 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z618,Z4266,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5194,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z6206,Z2310,Z2310⟩,⟨Z3333,Z7428,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,Z7703,(R u65 Z32 65)⟩,⟨Z903,(R Z4651 u112 112),Z903,Z903⟩,⟨Z1723,Z5407,Z1723,Z1723⟩,⟨Z2646,Z6622,Z2646,Z2646⟩⟩,⟨⟨Z251,Z3776,Z251,Z251⟩,⟨Z1099,(R Z4817 u78 78),Z1099,Z1099⟩,⟨Z1931,(R Z5698 u120 120),Z1931,Z1931⟩,⟨(R Z2805 u120 120),Z6910,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z466,(R (R Z4021 u78 78) u112 112),Z466,Z466⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5081 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7191,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4382 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u124 Z1436 124),Z5233,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2382,Z6294,Z2382,Z2382⟩,⟨Z3380,(R Z7457 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,(R (R Z7755 u30 30) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z958 91),Z4690,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1788 u39 39),(R (R Z5547 u106 106) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2694 124),(R Z6727 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u79 Z315 79),Z3829,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1121,(R (R Z4859 u78 78) u106 106),Z1121,Z1121⟩,⟨Z1970,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1970,Z1970⟩,⟨(R Z2881 u64 64),(R Z7027 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4122,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1291,(R Z5131 u112 112),Z1291,Z1291⟩,⟨Z2210,Z6022,Z2210,Z2210⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7287 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4473 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1498,(R Z5278 u112 112),Z1498,Z1498⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6370,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z4759 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5573 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6787,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3876,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1154,(R Z4877 u78 78),Z1154,Z1154⟩,⟨(R u103 Z2014 103),(R Z5801 u112 112),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2933 121),Z7079,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4175 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R Z5165 u112 112),Z1331,Z1331⟩,⟨(R Z2240 u123 123),Z6114,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3235 u64 64),(R Z7366 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4566 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1568,Z5331,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6466,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3477,(R Z7601 u46 46),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7674 u46 46),(R u65 Z20 65)⟩,⟨Z877,Z4620,Z877,Z877⟩,⟨Z1659,Z5385,Z1659,Z1659⟩,⟨Z2608,(R (R Z6554 u30 30) u46 46),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z4787 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z5678,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),(R Z6859 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3986 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1193 32),Z5061,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2055 u39 39),(R Z5846 u112 112),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2979 121),(R Z7135 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4280,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5201 u112 112),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2320 u46 46),Z6226,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,Z7432,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R Z7723 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R Z4655 u112 112),Z913,Z913⟩,⟨Z1734,(R Z5522 u106 106),Z1734,Z1734⟩,⟨(R Z2661 u123 123),Z6646,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z270,Z3783,Z270,Z270⟩,⟨Z1104,(R Z4821 u78 78),Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R (R Z5754 u106 106) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6942 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4026 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1253 57),Z5103,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7198 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4394 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),Z5250,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6310 u30 30),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3386,Z7465,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R (R Z7763 u30 30) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4696 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1797 103),Z5553,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2707 124),(R Z6738 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u103 Z323 103),Z3835,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1125,(R (R Z4863 u78 78) u106 106),Z1125,Z1125⟩,⟨Z1974,(R (R Z5779 u106 106) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2914 57),Z7048,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4144,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1310 u30 30),(R Z5148 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2217,Z6046,Z2217,Z2217⟩,⟨(R u128 Z3196 128),(R Z7303 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4480,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1535,(R Z5288 u120 120),Z1535,Z1535⟩,⟨(R u79 Z2446 79),(R Z6386 u46 46),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3445,Z7520,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3710,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z4763 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5580,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6802 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3880,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1161,(R Z4882 u78 78),Z1161,Z1161⟩,⟨(R u103 Z2021 103),(R Z5807 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2941 121),(R Z7091 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,Z5171,Z1337,Z1337⟩,⟨Z2247,Z6134,Z2247,Z2247⟩,⟨(R Z3263 u123 123),(R Z7388 u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4575 u106 106) u120 120),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u79 Z1593 79),Z5339,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6477 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3491,Z7640,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7683 u46 46),(R u65 Z24 65)⟩,⟨Z887,Z4628,Z887,Z887⟩,⟨(R u65 Z1689 65),Z5391,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6570,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),(R (R Z4792 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5682,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z6878 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,(R Z3994 u78 78),Z436,Z436⟩,⟨(R u32 Z1202 32),(R Z5066 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2083,(R Z5853 u120 120),Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7159 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4287 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1406 32),Z5223,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2328,Z6250,Z2328,Z2328⟩,⟨Z3355,Z7441,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,(R Z7735 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4660 u112 112) u120 120),Z917,Z917⟩,⟨Z1744,Z5526,Z1744,Z1744⟩,⟨Z2667,Z6666,Z2667,Z2667⟩⟩,⟨⟨(R Z279 u78 78),Z3799,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1110,(R (R Z4839 u78 78) u106 106),Z1110,Z1110⟩,⟨Z1959,(R Z5760 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6976,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4034 u78 78) u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1270 121),(R Z5108 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,Z5994,Z2160,Z2160⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7234 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4402,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1475,(R Z5268 u106 106),Z1475,Z1475⟩,⟨Z2407,Z6330,Z2407,Z2407⟩,⟨Z3413,(R Z7479 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R Z7791 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4714 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),(R Z5559 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2725 53),(R Z6760 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1129,(R Z4868 u78 78),Z1129,Z1129⟩,⟨(R u103 Z2005 103),(R Z5789 u112 112),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2921 57),(R Z7058 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4159,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1316,(R Z5152 u106 106),Z1316,Z1316⟩,⟨Z2224,Z6070,Z2224,Z2224⟩,⟨(R u128 Z3200 128),(R Z7339 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4498 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5297 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2463,Z6422,Z2463,Z2463⟩,⟨Z3454,(R Z7553 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1018,(R Z4770 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1854 68),(R Z5664 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),(R Z6825 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3884,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1165,(R (R Z4887 u78 78) u112 112),Z1165,Z1165⟩,⟨(R u103 Z2025 103),(R Z5817 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7112,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z590 68),Z4222,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1368 91),(R Z5177 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2264,(R Z6154 u46 46),Z2264,Z2264⟩,⟨Z3318,Z7402,Z3318,Z3318⟩⟩,⟨⟨Z811,Z4592,Z811,Z811⟩,⟨(R u91 Z1597 91),(R Z5356 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R Z6494 u30 30),Z2560,Z2560⟩,⟨Z3498,(R Z7645 u30 30),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R Z7650 u30 30),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),Z4600,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1614 32),(R (R Z5375 u106 106) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,(R Z6520 u46 46),Z2585,Z2585⟩⟩,⟨⟨Z175,Z3729,Z175,Z175⟩,⟨(R u53 Z1033 53),(R (R Z4777 u78 78) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1863 68),(R Z5670 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z6839 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3977 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1179,(R (R Z4894 u78 78) u120 120),Z1179,Z1179⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R u57 Z2954 57),Z7123,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z606,Z4250,Z606,Z606⟩,⟨(R u91 Z1378 91),(R Z5183 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u124 Z2278 124),Z6186,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3325,(R Z7424 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z7694 u30 30),(R u65 Z29 65)⟩,⟨Z897,Z4646,Z897,Z897⟩,⟨Z1706,(R (R Z5399 u112 112) u120 120),Z1706,Z1706⟩,⟨Z2635,Z6610,Z2635,Z2635⟩⟩,⟨⟨Z248,Z3762,Z248,Z248⟩,⟨Z1082,(R Z4798 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1917 117),(R (R Z5689 u112 112) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),Z6902,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z461,(R Z4015 u78 78),Z461,Z461⟩,⟨(R Z1231 u120 120),(R Z5078 u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2102 57),(R Z5871 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3092 124),(R Z7178 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z654,Z4306,Z654,Z654⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5229,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2345,(R Z6278 u46 46),Z2345,Z2345⟩,⟨Z3375,(R (R Z7449 u30 30) u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3621,(R (R Z7744 u30 30) u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z948 91),(R Z4678 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1764 u106 106),(R Z5543 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z6694 u46 46),Z2679,Z2679⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3826,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1118,(R Z4844 u78 78),Z1118,Z1118⟩,⟨Z1966,(R Z5767 u106 106),Z1966,Z1966⟩,⟨Z2869,(R Z7005 u46 46),Z2869,Z2869⟩⟩,⟨⟨Z523,(R Z4046 u78 78),Z523,Z523⟩,⟨(R u121 Z1279 121),(R Z5128 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6014 u46 46),Z2196,Z2196⟩,⟨Z3158,(R Z7254 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z740 79),(R Z4408 u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1495,(R Z5275 u106 106),Z1495,Z1495⟩,⟨Z2439,Z6350,Z2439,Z2439⟩,⟨Z3422,Z7501,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R Z7843 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4754 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z5567 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1151,(R Z4874 u78 78),Z1151,Z1151⟩,⟨(R u103 Z2011 103),(R Z5796 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2929 57),(R Z7072 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4168,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,Z5159,Z1328,Z1328⟩,⟨(R Z2236 u123 123),Z6094,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3232 u64 64),(R Z7357 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4554 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1555 32),(R Z5309 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2479 u64 64),(R Z6454 u30 30),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3470,Z7576,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,Z7662,(R u1 Z15 1)⟩,⟨Z864,Z4614,Z864,Z864⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5382,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6542 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z182 1),Z3735,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1053 117),(R Z4782 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z5674,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z6845 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1184 32),(R Z4903 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2050,(R (R Z5839 u112 112) u120 120),Z2050,Z2050⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7132 u30 30),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z619,(R Z4274 u106 106),Z619,Z619⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5198 u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2316 u46 46),Z6210,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3335,Z7429,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R Z7708 u46 46),(R u65 Z33 65)⟩,⟨Z905,(R Z4652 u112 112),Z905,Z905⟩,⟨Z1724,(R Z5408 u120 120),Z1724,Z1724⟩,⟨Z2649,Z6630,Z2649,Z2649⟩⟩,⟨⟨Z254,Z3778,Z254,Z254⟩,⟨(R Z1100 u30 30),(R Z4818 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨Z2806,Z6934,Z2806,Z2806⟩⟩,⟨⟨Z469,(R (R Z4022 u78 78) u112 112),Z469,Z469⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7192 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4386,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,Z5234,Z1447,Z1447⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6298,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3382,Z7458,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R Z7756 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z961 91),(R Z4693 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1789,(R Z5550 u106 106),Z1789,Z1789⟩,⟨(R u124 Z2700 124),Z6733,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3830,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1122,(R (R Z4860 u78 78) u106 106),Z1122,Z1122⟩,⟨Z1971,(R (R Z5772 u106 106) u112 112),Z1971,Z1971⟩,⟨(R Z2883 u64 64),(R Z7031 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4126,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1296,Z5132,Z1296,Z1296⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7293,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4474 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1499,(R Z5281 u120 120),Z1499,Z1499⟩,⟨(R u79 Z2443 79),Z6374,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3428,(R Z7508 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R Z4760 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6789 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3877,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1157,(R Z4878 u78 78),Z1157,Z1157⟩,⟨(R u103 Z2016 103),Z5802,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2934 121),Z7083,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,Z5166,Z1334,Z1334⟩,⟨(R Z2241 u123 123),Z6118,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3237,(R Z7373 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u32 Z772 32),(R Z4570 u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u91 Z1590 91),Z5332,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6469,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3481,(R Z7633 u30 30),Z3481,Z3481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7676,(R u65 Z21 65)⟩,⟨Z879,(R Z4622 u112 112),Z879,Z879⟩,⟨(R u1 Z1663 1),(R Z5386 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R (R Z6556 u30 30) u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5679,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2759 53),(R Z6865 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3987 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1196 32),(R Z5063 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u103 Z2057 103),(R (R Z5848 u112 112) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2981 121),(R Z7141 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4282,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5203,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2321,Z6234,Z2321,Z2321⟩,⟨Z3351,(R Z7434 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,(R Z7728 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R (R Z4657 u112 112) u120 120),Z914,Z914⟩,⟨Z1735,Z5523,Z1735,Z1735⟩,⟨(R Z2663 u123 123),Z6654,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z275 u78 78),Z3786,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1105,(R (R Z4822 u78 78) u120 120),Z1105,Z1105⟩,⟨Z1951,(R Z5755 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z6950,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4030 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1254 57),(R Z5105 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7199,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4395 u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1472 u30 30),(R Z5251 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3388,(R Z7470 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3645,(R (R Z7764 u30 30) u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z4702,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1802 103),Z5554,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2715 u120 120),(R Z6744 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3837,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1126,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1126,Z1126⟩,⟨Z1975,(R Z5781 u106 106),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z7049 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,(R Z4150 u106 106),Z546,Z546⟩,⟨(R Z1311 u30 30),(R Z5149 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R u128 Z3197 128),(R Z7316 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4484,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1544,Z5291,Z1544,Z1544⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6394,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3446,(R Z7526 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3712,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R (R Z4764 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5582 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R Z6814 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3881,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1162,(R (R Z4883 u78 78) u112 112),Z1162,Z1162⟩,⟨(R u103 Z2022 103),Z5810,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2942 121),(R Z7103 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4206,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R Z5172 u112 112),Z1338,Z1338⟩,⟨Z2249,Z6138,Z2249,Z2249⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7392 u46 46),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4582 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1594,(R Z5353 u106 106),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,Z7641,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7688 u30 30),(R u65 Z25 65)⟩,⟨Z888,(R Z4633 u120 120),Z888,Z888⟩,⟨(R u65 Z1692 65),(R Z5393 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2618,Z6582,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z219 65),Z3758,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),(R Z4793 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5683 u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2763 53),(R Z6879 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,(R Z3996 u78 78),Z440,Z440⟩,⟨Z1205,Z5067,Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z5856,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z7163 u46 46),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z644,Z4290,Z644,Z644⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5225 u106 106),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2330,(R Z6254 u30 30),Z2330,Z2330⟩,⟨Z3357,Z7442,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,(R Z7736 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z938 u27 27),(R Z4666 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1760 u106 106),Z5527,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,(R Z6674 u46 46),Z2669,Z2669⟩⟩,⟨⟨(R Z280 u78 78),Z3801,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1113,(R Z4840 u78 78),Z1113,Z1113⟩,⟨Z1961,(R (R Z5761 u106 106) u112 112),Z1961,Z1961⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6978 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4035 u78 78) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1271 121),Z5109,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7238 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4404,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1476,(R Z5269 u106 106),Z1476,Z1476⟩,⟨Z2413,(R Z6334 u46 46),Z2413,Z2413⟩,⟨Z3415,Z7480,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,(R Z7813 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4718 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5561,Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6764,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3856,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R (R Z4869 u78 78) u112 112),Z1134,Z1134⟩,⟨(R u103 Z2007 103),Z5790,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2922 57),(R Z7064 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4162 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1319,(R (R Z5153 u106 106) u120 120),Z1319,Z1319⟩,⟨Z2226,Z6074,Z2226,Z2226⟩,⟨Z3203,Z7340,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),Z4506,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5298,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨Z3455,(R Z7562 u46 46),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R Z4772 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R (R Z5665 u106 106) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z6826,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3885,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1172,(R (R Z4888 u78 78) u112 112),Z1172,Z1172⟩,⟨(R u103 Z2026 103),(R Z5818 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2946,(R Z7114 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z592 68),Z4230,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),Z5178,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2266 u60 60),(R Z6156 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3319,(R Z7407 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z4593 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5357,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2573,Z6502,Z2573,Z2573⟩,⟨Z3500,(R Z7646 u30 30),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7655,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1623 32),(R Z5377 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2599,Z6526,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R Z4778 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R Z5671 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R Z6842 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3978 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1180,(R Z4896 u78 78),Z1180,Z1180⟩,⟨Z2042,(R Z5828 u120 120),Z2042,Z2042⟩,⟨(R u57 Z2955 57),(R Z7124 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,Z4251,Z608,Z608⟩,⟨(R u91 Z1379 91),Z5186,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6194 u30 30),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3327,Z7425,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R Z7695 u30 30),(R u65 Z30 65)⟩,⟨Z899,Z4648,Z899,Z899⟩,⟨Z1712,(R Z5401 u112 112),Z1712,Z1712⟩,⟨Z2639,(R Z6614 u46 46),Z2639,Z2639⟩⟩,⟨⟨Z249,Z3763,Z249,Z249⟩,⟨Z1088,(R Z4814 u78 78),Z1088,Z1088⟩,⟨Z1924,(R Z5692 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2788 117),Z6904,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z462,(R Z4016 u78 78),Z462,Z462⟩,⟨(R (R Z1232 u96 96) u120 120),Z5079,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z5954,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3093 124),(R Z7184 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z657,Z4310,Z657,Z657⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5230,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2346,(R Z6280 u46 46),Z2346,Z2346⟩,⟨Z3376,(R Z7450 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3629,(R (R Z7750 u30 30) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z952 91),(R Z4679 u120 120),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,(R (R Z5544 u106 106) u112 112),Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z6716,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3827,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1119,(R (R Z4845 u78 78) u120 120),Z1119,Z1119⟩,⟨Z1968,(R (R Z5768 u106 106) u112 112),Z1968,Z1968⟩,⟨Z2878,(R Z7018 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4047 u78 78),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u121 Z1280 121),Z5129,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6016 u46 46),Z2198,Z2198⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7279 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z741 79),Z4414,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1496,(R Z5276 u106 106),Z1496,Z1496⟩,⟨(R u79 Z2440 79),Z6354,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3424,(R Z7502 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R Z7844 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R Z4756 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R (R Z5568 u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z6783 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1152,(R Z4875 u78 78),Z1152,Z1152⟩,⟨(R u103 Z2012 103),(R Z5797 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2931 121),Z7077,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4170,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1329,(R Z5161 u120 120),Z1329,Z1329⟩,⟨(R Z2238 u123 123),Z6106,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3233 u64 64),(R (R Z7358 u30 30) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4558 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1557 32),Z5328,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6456 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3536,(R Z7663 u46 46),(R u1 Z17 1)⟩,⟨Z869,Z4618,Z869,Z869⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5383 u112 112),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2605,(R Z6546 u30 30),Z2605,Z2605⟩⟩,⟨⟨(R u1 Z186 1),Z3737,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4783 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1881 53),Z5675,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2756 53),(R Z6846 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3983 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,Z5057,Z1186,Z1186⟩,⟨(R Z2052 u39 39),(R Z5842 u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7133 u30 30) u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4275 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5199,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2318 u46 46),Z6214,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3337,(R Z7430 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7719 u46 46),(R u65 Z34 65)⟩,⟨Z908,(R Z4653 u112 112),Z908,Z908⟩,⟨Z1726,Z5411,Z1726,Z1726⟩,⟨Z2658,Z6634,Z2658,Z2658⟩⟩,⟨⟨Z257,Z3780,Z257,Z257⟩,⟨(R Z1101 u30 30),(R (R Z4819 u78 78) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5704 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R Z6936 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4023 u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5084 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5970,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7196,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4388,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R Z5248 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6302,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3384,Z7462,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,(R (R Z7759 u30 30) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R Z4694 u120 120),Z966,Z966⟩,⟨(R Z1790 u39 39),Z5551,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u124 Z2701 124),Z6734,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u79 Z321 79),Z3832,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1123,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1123,Z1123⟩,⟨Z1972,(R (R Z5773 u106 106) u112 112),Z1972,Z1972⟩,⟨(R Z2884 u64 64),Z7038,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z4134,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1302,(R Z5134 u120 120),Z1302,Z1302⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R (R Z3183 u30 30) u46 46),Z7295,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4475 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1531,Z5284,Z1531,Z1531⟩,⟨(R u103 Z2444 103),Z6378,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3430,Z7510,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3707,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R (R Z4761 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5577 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6794,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3878,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1158,(R (R Z4879 u78 78) u120 120),Z1158,Z1158⟩,⟨(R u103 Z2018 103),Z5805,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2939 121),(R Z7085 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,Z5167,Z1335,Z1335⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨(R u128 Z3246 128),(R Z7379 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z773,(R (R Z4573 u106 106) u120 120),Z773,Z773⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5333 u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6470,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3488,Z7637,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7678 u46 46),(R u65 Z22 65)⟩,⟨Z882,(R Z4624 u112 112),Z882,Z882⟩,⟨(R u1 Z1666 1),Z5389,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z6558 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3750,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z4790 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5680 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),(R Z6870 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3988 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1197 32),Z5064,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u103 Z2060 103),(R (R Z5849 u112 112) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z3010 57),(R Z7148 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4285 u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1394,(R Z5204 u120 120),Z1394,Z1394⟩,⟨Z2322,Z6238,Z2322,Z2322⟩,⟨Z3352,Z7439,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z7730,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,(R (R Z4658 u112 112) u120 120),Z915,Z915⟩,⟨Z1736,Z5524,Z1736,Z1736⟩,⟨(R Z2665 u123 123),(R Z6658 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z276 u78 78),Z3787,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1107,(R Z4824 u78 78),Z1107,Z1107⟩,⟨Z1954,(R Z5756 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R Z6967 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4031 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5106,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2157 u46 46),Z5986,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7211 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4396 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1473,(R Z5254 u120 120),Z1473,Z1473⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,⟨Z3390,(R Z7475 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3647,(R Z7766 u30 30),(R u4 Z150 4)⟩,⟨(R u4 Z978 4),Z4707,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1803 103),(R Z5555 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2721 53),Z6745,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨Z1127,(R (R Z4866 u78 78) u106 106),Z1127,Z1127⟩,⟨Z1976,(R Z5782 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z7053,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4154,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1313 u30 30),(R (R Z5150 u106 106) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2220,Z6054,Z2220,Z2220⟩,⟨(R u128 Z3198 128),(R Z7328 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4486 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5292 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2459,(R Z6410 u30 30),Z2459,Z2459⟩,⟨Z3451,(R (R Z7527 u30 30) u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3713,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z4767 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z5583 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R Z6819 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1163,(R (R Z4884 u78 78) u112 112),Z1163,Z1163⟩,⟨(R u103 Z2023 103),(R Z5813 u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2943 121),(R Z7108 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4214 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,(R Z5173 u112 112),Z1339,Z1339⟩,⟨Z2253,Z6146,Z2253,Z2253⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7393 u46 46),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4586 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1595 79),Z5354,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z7643 u30 30),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R Z7689 u30 30),(R u65 Z26 65)⟩,⟨Z891,(R Z4634 u120 120),Z891,Z891⟩,⟨(R u65 Z1694 65),Z5396,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2622,Z6594,Z2622,Z2622⟩⟩,⟨⟨Z225,Z3759,Z225,Z225⟩,⟨Z1070,(R Z4794 u78 78),Z1070,Z1070⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5686,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2784 117),Z6887,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z450,(R Z4003 u78 78),Z450,Z450⟩,⟨Z1211,(R Z5069 u120 120),Z1211,Z1211⟩,⟨(R u57 Z2089 57),(R Z5859 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7167 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z645,Z4294,Z645,Z645⟩,⟨(R u91 Z1422 91),Z5226,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2334,Z6262,Z2334,Z2334⟩,⟨Z3359,(R Z7444 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3617,(R (R Z7737 u30 30) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z941 u27 27),(R Z4670 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,(R Z5528 u120 120),Z1761,Z1761⟩,⟨Z2670,Z6678,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3803,Z281,Z281⟩,⟨Z1114,(R Z4841 u78 78),Z1114,Z1114⟩,⟨Z1963,(R Z5763 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z6988 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4036 u78 78) u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5110,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,Z6002,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7242,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4405 u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1478,(R (R Z5270 u106 106) u112 112),Z1478,Z1478⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6336 u46 46),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3417,(R Z7483 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3672,(R Z7833 u46 46),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R Z4720 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z5562 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6767,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,(R Z4870 u78 78),Z1135,Z1135⟩,⟨(R u103 Z2008 103),Z5791,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2926 57),Z7068,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4165,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1320,(R Z5156 u106 106),Z1320,Z1320⟩,⟨Z2228,Z6078,Z2228,Z2228⟩,⟨Z3209,(R Z7343 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),Z4509,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1551 u78 78),Z5302,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6434 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3456,Z7567,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3722,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R (R Z4774 u78 78) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R Z5666 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),(R Z6829 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1176,(R Z4889 u78 78),Z1176,Z1176⟩,⟨(R u103 Z2027 103),(R (R Z5819 u112 112) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2951 57),Z7115,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z595,Z4234,Z595,Z595⟩,⟨(R u91 Z1372 91),(R Z5179 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2267 u60 60),Z6162,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3321,Z7408,Z3321,Z3321⟩⟩,⟨⟨Z833,(R Z4594 u112 112),Z833,Z833⟩,⟨(R u79 Z1599 79),Z5362,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3501,(R Z7647 u30 30),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39032 ok39032)
