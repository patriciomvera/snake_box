import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s34283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 990893084097576996) (lf 90117)) (node (lf 7046832169) (lf 1117019160351539302) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 8486529217773582450784) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 5903633721598635327502) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1646761) (lf 3187075) (lf 108864268189756) (lf 1646761)) (node (lf 16174686353) (lf 1080989262411497500) (lf 16174686353) (lf 16174686353)) (node (lf 44535523155985) (lf 1022435872601735188) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 990910674807488526) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 125353251864622) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051498) (lf 9371783757939645825076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882073) (lf 138003608813606) (lf 66526426882073) (lf 66526426882073)) (node (lf 991351) (lf 122060555845652) (lf 991351) (lf 991351))) (node (node (lf 2214813719) (lf 1080977167783411717) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 117661435084876) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 999877191997177868) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 6936804518712649908250) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3490135) (lf 7010591501604692099110) (lf 1204363)) (node (lf 3959775243) (lf 131948911902748) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 9372063008604333998182) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355938164704931299370) (lf 999883789201260558) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 42333143965709) (lf 138547391594503) (lf 14899724350) (lf 42333143965709)) (node (lf 33538930286613) (lf 1080962874132037678) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 138003608682518) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 6936669407425293664276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 12080701492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 8486529193584326639668) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570696) (lf 1022431476971077688) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 999887088273063958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214830097) (lf 15435874309) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878448541828) (lf 126457662455886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644037) (lf 6789095450437302304780) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326229) (lf 114359544709146) (lf 3326229) (lf 3326229)))) (node (node (node (lf 122887) (lf 3490145) (lf 1044957170481561638) (lf 122887)) (node (lf 15906250893) (lf 1080966172666970140) (lf 15906250893) (lf 15906250893)) (node (lf 43435743043599) (lf 1022431474018287628) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 7305658328797149446158) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 1105948) (lf 8560262136579375169606) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 1080977167783411758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 7231862348601457147924) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 918836587491065914) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 8855355991966666555450) (lf 16980091061) (lf 16980091061)) (node (lf 16913244364) (lf 16845881406) (lf 16913244364) (lf 16913244364)) (node (lf 2072701) (lf 990896381692985366) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 125358687682646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 90169349013516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7969822190140798730272) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3285391) (lf 14899609648) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1117005965339246620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 124809334865934) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941709) (lf 999902480899211278) (lf 1941709) (lf 1941709))) (node (node (lf 11879587985) (lf 139646903238684) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1080989262411497518) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1022420480512458788) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 101165002326036) (lf 8121131109) (lf 8121131109))) (node (node (lf 12483518610) (lf 1144016568860000314) (lf 12483518610) (lf 12483518610)) (node (lf 12819341473) (lf 9150548933142830039098) (lf 12819341473) (lf 12819341473)) (node (lf 193520556703776) (lf 1044959922616074328) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884563640382) (lf 127553416003606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6912598055) (lf 1135030259721961477) (lf 6912598055) (lf 6912598055)) (node (lf 14564270279) (lf 139653278580836) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 990899679556829196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227961) (lf 118757993938976) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 990895283120865316) (lf 548875)) (node (lf 12416524455) (lf 1135039056419192944) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 9298240000213807661152) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 7674521152677973508110) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812045835) (lf 3416479) (lf 14765490236) (lf 1812045835)) (node (lf 483379) (lf 1080990361923141660) (lf 483379) (lf 483379)) (node (lf 101553310987325458780586000) (lf 15234924564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 14765113358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836931263069331460) (lf 131948911902727) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11584834533905444192282) (lf 9298086853637220974644) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691792317210438467608) (lf 1022418282294476848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 127553281785876) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128791) (lf 1144027564110495822) (lf 4228128791) (lf 4228128791)) (node (lf 14161600707) (lf 131955086458956) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 990895282449776666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7010609516003201613862) (lf 1597587)) (node (lf 12550758563) (lf 927840484519739420) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 9372081028500401651824) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 7010483402019495477262) (lf 1941707) (lf 1941707))) (node (node (lf 13758472331) (lf 98959536390149) (lf 108864805060676) (lf 13758472331)) (node (lf 93091568025198314593337364) (lf 927843783054671918) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 1022405086678351898) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 999883789603913748) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 1008905281503756340) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810909) (lf 8855473082258443518004) (lf 68723570810909) (lf 68723570810909)) (node (lf 9150593986187843141784) (lf 1044959920468590648) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 6936723451720333836310) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10625756950164750401552) (lf 16107217008) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 139651802185806) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 990876589812301836) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522845) (lf 14765211674) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1171591) (lf 3424613) (lf 8560118009296671146032) (lf 1171591)) (node (lf 846773498378748044) (lf 927853678659469340) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 12322920481182758518798) (lf 124809469067276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389501029) (lf 91268994875406) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 125353251864604) (lf 127556637229126) (lf 3288473613)) (node (lf 3825623079) (lf 14362001454) (lf 3825623079) (lf 3825623079)) (node (lf 48934106488855) (lf 1022424878290599968) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7010510426915794632724) (lf 2056439) (lf 2056439))) (node (node (lf 14563877013) (lf 963872580610506757) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 8855364999165921312826) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862863) (lf 124809335324742) (lf 140202833862863) (lf 140202833862863)) (node (lf 208915598770236) (lf 990900779739562006) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10773348921001831055364) (lf 1026938371845161046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 138552827412566) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 7010555458514021908492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522863) (lf 7674692299359418548256) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253511) (lf 3457393) (lf 103366441533496) (lf 1253511)) (node (lf 1450033) (lf 15033171996) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 16845488142) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 7969849201842958352398) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 102263507337262) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 1117019159478976558) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1022435873675477028) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 999902481301864468) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236565) (lf 13690830855) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685090993) (lf 8855464078357723643962) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212065) (lf 127558584336488) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443678942) (lf 7010483408616565243930) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035920284480454790) (lf 1080989262411497477) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 139653412798566) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 122060555780108) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 1044957170078908448) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 14765293604) (lf 1138821)) (node (lf 15637749925) (lf 1144046255808168048) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 9298240002412830916708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 82472901722126) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3539325) (lf 990906279982137406) (lf 13624254603)) (node (lf 12148170899) (lf 1117024657037197340) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 1022413882503069718) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 5903633724897170210836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 98966046916740) (lf 139647037456430) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911276699) (lf 125356405981236) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987383320) (lf 1022435874480783408) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 7969687076654419230742) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228079631) (lf 15033171973) (lf 4228079631) (lf 4228079631)) (node (lf 11953832472922519257092) (lf 8486529206778466173004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 7305766421785276301338) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106501) (lf 3391835) (lf 990896382766727206) (lf 106501)) (node (lf 12684976293) (lf 1080962874132037660) (lf 12684976293) (lf 12684976293)) (node (lf 8707854109071898132676) (lf 1022399588180606988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 87970459942926) (lf 1958091) (lf 1958091))) (node (node (lf 5301985295) (lf 102263641554972) (lf 114362363281476) (lf 5301985295)) (node (lf 103915996995749) (lf 1026922976333217838) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906966672) (lf 1022425977399590938) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974947) (lf 6936696429023057936404) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1035926879268028468) (lf 2214797333) (lf 2214797333)) (node (lf 1548475) (lf 9150666023434607001652) (lf 1548475) (lf 1548475)) (node (lf 23220338714) (lf 1022425979681292348) (lf 23220338714) (lf 23220338714)) (node (lf 1121531563521933496) (lf 6936804516513626652694) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 9371972923417646891086) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 6936696424625011425292) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 6125057710773940551712) (lf 3211553) (lf 3211553)))) (node (node (node (lf 139269) (lf 3408231) (lf 103365904662576) (lf 139269)) (node (lf 1062952877562298508) (lf 1080976068271767580) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912858300559) (lf 1022399588314824718) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 96766553096206) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436219409) (lf 136347495137285) (lf 14899871824) (lf 5436219409)) (node (lf 3825524759) (lf 16643981358) (lf 3825524759) (lf 3825524759)) (node (lf 12618104419007622332438) (lf 124809335013408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 91269397528596) (lf 2056419) (lf 2056419))) (node (node (lf 7969822190145161576596) (lf 1026922976333217797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516143) (lf 123157785346106) (lf 516143) (lf 516143)) (node (lf 139653010940118) (lf 16845946950) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548161054703804) (lf 114359276273686) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12148088997) (lf 1080981567373705302) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 131956428636256) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 101164465455116) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 103364830920736) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253509) (lf 3506547) (lf 118759604551736) (lf 1253509)) (node (lf 11216124826914795094032) (lf 16643981340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 1022408384810631188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 104463134605326) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 376837) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1135043453861691438) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 1022418281623388198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 999903580813508628) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025429) (lf 1135019264605519877) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466222612656) (lf 8855473085556978401338) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709890961617) (lf 1859806) (lf 123709890961617) (lf 123709890961617)) (node (lf 9408965512754617893054) (lf 999887088541499418) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751782949) (lf 1117018060839911524) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138555109113976) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 127552744914956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 6936723459416915230756) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 990888686185218086) (lf 1138823)) (node (lf 1400875) (lf 1144050653720461432) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9372081021903331885156) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 7010456380421731205134) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3441023) (lf 118760007204926) (lf 11476885643)) (node (lf 1482805) (lf 1144050653250650140) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 1022431474689376278) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 82473304375316) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 188435) (lf 927840484519739397) (lf 188435) (lf 188435)) (node (lf 9224227824150620029082) (lf 139650057355316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 16845766704) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 7010483406417541988374) (lf 16577781975) (lf 16577781975))) (node (node (lf 1288063580436086798) (lf 15301640197) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 125907840344261) (lf 9372081008709192351820) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 81373255860236) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 999903581216161818) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3539291) (lf 114360350015526) (lf 1155205)) (node (lf 11879620749) (lf 927843783054671900) (lf 11879620749) (lf 11879620749)) (node (lf 8707854107422429315212) (lf 1022408384273760268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 90169483231246) (lf 2056395) (lf 2056395))) (node (node (lf 113259362508934) (lf 113258757996572) (lf 127556503011396) (lf 113259362508934)) (node (lf 134702591025317) (lf 1144016568389681198) (lf 134702591025317) (lf 134702591025317)) (node (lf 712787) (lf 1044959918455324698) (lf 712787) (lf 712787)) (node (lf 811059) (lf 990879888884105236) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1135006070465789957) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 7600977394952135344186) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 1044959920737026108) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 7674692293861860409366) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 9372026966613175435342) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 990879888347234316) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 6936768493214165762080) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3539303) (lf 108863462883376) (lf 335889)) (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606508239) (lf 1022420479036063758) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 8560117990604973473806) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 138546786828293) (lf 127557845188696) (lf 14026940559)) (node (lf 11437512784544570687526) (lf 1135024762163740718) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 122610110881991) (lf 16845635616) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 6936804515414115024916) (lf 1728691) (lf 1728691))) (node (node (lf 3959660571) (lf 1080966174076698682) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 136351925076026) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1044959922079203408) (lf 1843297) (lf 1843297)) (node (lf 210015244697710) (lf 1044956069896192022) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 126459138850916) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 990899680899006496) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384593) (lf 3408249) (lf 127555697705016) (lf 1384593)) (node (lf 1450129) (lf 1080981565829988380) (lf 1450129) (lf 1450129)) (node (lf 1712209) (lf 1022424877485293588) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 8560181040999756775438) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 117656670355502) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 7600896326860307644468) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 1022425978204897318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477261) (lf 1008919575154917454) (lf 33537319477261) (lf 33537319477261)) (node (lf 103366442483872) (lf 9298276008120105762874) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976714764496) (lf 6124958620587021942796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3514795) (lf 91269800181786) (lf 3514795) (lf 3514795))) (node (node (lf 3288670245) (lf 1144039658604183652) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 8855473100950141190230) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 999880490666328078) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309885) (lf 6789194542823244169252) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 8560118002699601379364) (lf 548869)) (node (lf 7046897705) (lf 1135033558861054054) (lf 7046897705) (lf 7046897705)) (node (lf 927853687049044106) (lf 8855464099248444571744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052579048063144) (lf 6124994650483552600078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 114361826410556) (lf 7379454317793767374980)) (node (lf 1466419) (lf 1117018059967332380) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 124809334915092) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 999917874062229518) (lf 17114718415) (lf 17114718415))) (node (node (lf 83417800140907063963435012) (lf 126452763508782) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11584834534455804051482) (lf 112162266251316) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769417) (lf 1044959919260631078) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800679) (lf 1044956069761974292) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813711) (lf 1080977169192976462) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 78074720927756) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227913) (lf 999900282681229338) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3178841) (lf 990893084231794726) (lf 1335435)) (node (lf 1400995) (lf 136347495284764) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 9372081023002843512934) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 84671925010446) (lf 1958125) (lf 1958125))) (node (node (lf 9887580933094851559428) (lf 139647037456389) (lf 127556100358206) (lf 9887580933094851559428)) (node (lf 31339638464533) (lf 1116991671687872558) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1044959918186889238) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 7674539170375017906196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117657945956486) (lf 963869282075574277) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064504349) (lf 8855464075059188760628) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008925627905540248) (lf 1022435875017654328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 87970996813846) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509830173) (lf 15436128358) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 6936669403027247153164) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375389) (lf 999917874867535898) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3514795) (lf 14899527718) (lf 188423)) (node (lf 12684927117) (lf 1116994970222805020) (lf 12684927117) (lf 12684927117)) (node (lf 12322920481182758551622) (lf 1022435872064864268) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194661) (lf 7674593210272011567118) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 117656804573212) (lf 118760544075846) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1117005965339246638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117661905731730) (lf 1022413883174158368) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007267) (lf 7305649324896429572116) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 927843786745823290) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 113262180548666) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 15235317828) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 999903580947726358) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 126458199326806) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 7010510422517748121612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 999900283083882528) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 127555160834096) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 1135020364117164060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439694991) (lf 124809469083662) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 8560136005003482988558) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 98959536537605) (lf 14027071633) (lf 14027071633)) (node (lf 3825639465) (lf 1117018059967332398) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415255) (lf 1022424878559035428) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 7010609506107596963860) (lf 8121131061) (lf 8121131061))) (node (node (lf 12483518602) (lf 927853682484691020) (lf 12483518602) (lf 12483518602)) (node (lf 12819308721) (lf 9371909862027747311674) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401054597152) (lf 15235481688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204310388927) (lf 6493974574551758274586) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 131956831289446) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 990900779068473356) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 122060555943968) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 103365099356196) (lf 548883)) (node (lf 15637749927) (lf 1144046255204073477) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 9150621013826612281444) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 7969669057857863204878) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3441021) (lf 14899707964) (lf 9597722763)) (node (lf 417827) (lf 1117019159478976540) (lf 417827) (lf 417827)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1044957168870948878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 136348368306222) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559979) (lf 9371873829932193398836) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900407449987498008) (lf 1022420481317765168) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 974951) (lf 5903651740395191353366) (lf 974951) (lf 974951))) (node (node (lf 4228128783) (lf 14362001413) (lf 4228128783) (lf 4228128783)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 999902481704517658) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3293529) (lf 990895283255083046) (lf 1597603)) (node (lf 12550758539) (lf 12080021532) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 9372081032898448162936) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 7674566188674247294990) (lf 1941675) (lf 1941675))) (node (node (lf 13758505101) (lf 98959536390151) (lf 7969930296323065118788) (lf 13758505101)) (node (lf 93091568007182266614972436) (lf 12482723886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906966728) (lf 1022413882771505178) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958563) (lf 84672327663636) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1026919677798285317) (lf 2214797335) (lf 2214797335)) (node (lf 1423171021246464028) (lf 9150620987438333214772) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1117015867454455960) (lf 15235219512) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 7305658333195195957270) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813465) (lf 16107044871) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 8265105228598277226574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 999883789067042828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408159) (lf 1044957169676255258) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3457381) (lf 101166881374256) (lf 1237127)) (node (lf 1062952877965000868) (lf 13690830876) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322920480632667160590) (lf 1044959917515800588) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693645) (lf 7674638246268285353998) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 125353386082332) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 3825623063) (lf 15033172014) (lf 3825623063) (lf 3825623063)) (node (lf 12618104419557713788998) (lf 1022425977802244128) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023651) (lf 7231871355800711905300) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 963872583764852794) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 9150512904345811009594) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579599) (lf 124809469542470) (lf 140202699579599) (lf 140202699579599)) (node (lf 1711436585663037500) (lf 8560181045397803286550) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10773348927599102173188) (lf 1035945571099918422) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416071) (lf 139652339056726) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 7674638245168773726220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 990895282852429856) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3482023) (lf 104465953177656) (lf 1384583)) (node (lf 62125695688745) (lf 15301640220) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606491791) (lf 1022401787740766228) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 990896381156114446) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 102263641554990) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 1144040757645852718) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609976533143) (lf 1044959919126413348) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 8560136008302017871892) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236557) (lf 1026932874152804428) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685090977) (lf 9150611983537613340730) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179345) (lf 1859804) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678910) (lf 7674566195271317061658) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 126455112851590) (lf 1080989263820882020) (lf 126455112851590) (lf 126455112851590)) (node (lf 14564335817) (lf 136355548954736) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 1044956069225103372) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440955) (lf 14899478560) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 14899511332) (lf 1204357)) (node (lf 12416589993) (lf 1135043453861691397) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 9372026978707803340900) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 5903651735997144842254) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3359103) (lf 999913479236878398) (lf 10403045515)) (node (lf 12550824099) (lf 1135039055815114780) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 1022418280549646358) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 7969669061156398088212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 98966248267908) (lf 837768490630152197) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911211163) (lf 131953475846196) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509769) (lf 124809335144496) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130775) (lf 990876590483390486) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228046863) (lf 15033475168) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 9298194953222417596492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 7674701303260138422298) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3440987) (lf 999903582021468198) (lf 172037)) (node (lf 11476967565) (lf 1116991671687872540) (lf 11476967565) (lf 11476967565)) (node (lf 8117504253868195217548) (lf 1022401787203895308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 6125057700878335901710) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 112155286536197) (lf 8560262135479863541828) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 1080966172666970158) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906933904) (lf 1022431474957811738) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 7010483405318030360596) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 1080962874132037637) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 9298239976024551850036) (lf 16980091067) (lf 16980091067)) (node (lf 23220273178) (lf 1022431477239513148) (lf 23220273178) (lf 23220273178)) (node (lf 1121531563521802424) (lf 999900282412793878) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 8855473096552094679118) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 7010483400919983849484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 990882088712699936) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204805) (lf 3424615) (lf 990896383437815856) (lf 204805)) (node (lf 1062952877964951692) (lf 1135019264605519900) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122609573945543) (lf 1022401787338113038) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 7010591488410552565774) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731956877) (lf 136348368306204) (lf 127557308317776) (lf 9731956877)) (node (lf 4228276263) (lf 16912449582) (lf 4228276263) (lf 4228276263)) (node (lf 122610110882003) (lf 124809469231136) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 7010555462912068419604) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 125356808634426) (lf 8523341871) (lf 8523341871)) (node (lf 139653010940110) (lf 1022435876628267088) (lf 139653010940110) (lf 139653010940110)) (node (lf 1139548160517701820) (lf 999917874599100438) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15369314469) (lf 1117010363385823237) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 136354475212896) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 7010609501709550452748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 990896382364074016) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3539315) (lf 122060556140600) (lf 1384581)) (node (lf 1369155862660448272) (lf 16912449564) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092566125297806) (lf 1022413882368851988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 999906878945787918) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 1089582) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1144050653250650158) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 1022420480646676518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 104463537258516) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 1135019265209892940) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222612640) (lf 9150666026733141884986) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961569) (lf 2056414) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 87971265249306) (lf 3162371) (lf 3162371))) (node (node (lf 3288670247) (lf 1135032458745249797) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 139654620758136) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 6124985643284297842702) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195197) (lf 7674593222366639472676) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 8560081975002093977638) (lf 1204359)) (node (lf 3959808043) (lf 1144052852743716988) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 9298240003512342544486) (lf 112713566560397) (lf 112713566560397)) (node (lf 811083) (lf 7674539167076483022862) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3473791) (lf 122060556189758) (lf 13624369291)) (node (lf 31339638579237) (lf 1144052852273938460) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595473) (lf 1022435872735952918) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 5903651739295679725588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 712727) (lf 927840488210939956) (lf 712727) (lf 712727)) (node (lf 9224227824150619963546) (lf 8855401024664405458996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 1022420481854636088) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7674566193072293806102) (lf 2039929) (lf 2039929))) (node (node (lf 1288063580033433614) (lf 15301910628) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 918844288368394372) (lf 117661569302606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 990874390789013516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 104463939911706) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3318163) (lf 118758396592166) (lf 1220741)) (node (lf 15906250917) (lf 12482723868) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898083468) (lf 1022418279878557708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 6789149494732342476814) (lf 2056363) (lf 2056363))) (node (node (lf 113259295359110) (lf 229381) (lf 7969930297422576746566) (lf 113259295359110)) (node (lf 134702322458773) (lf 13690830894) (lf 134702322458773) (lf 134702322458773)) (node (lf 680003) (lf 15234973722) (lf 680003) (lf 680003)) (node (lf 679987) (lf 999887088138846228) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 1135006071070359604) (lf 5973155865) (lf 5973155865)) (node (lf 1548469) (lf 112162668904506) (lf 1548469) (lf 1548469)) (node (lf 15034196172) (lf 15235252284) (lf 15034196172) (lf 15034196172)) (node (lf 2072827) (lf 990895282181341206) (lf 2072827) (lf 2072827))) (node (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 9298276019115222040654) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 999887087601975308) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 7674638256163890004000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3309929) (lf 114361021104176) (lf 598033)) (node (lf 26941189316623) (lf 1008919572671741980) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945487) (lf 936826794463068174) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941733) (lf 101164599672846) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 138547391594524) (lf 1818844) (lf 10805715085)) (node (lf 11437512784544570687510) (lf 1080987063388209198) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 135804653084887) (lf 1022408385884373028) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 7010591491709087449108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 483355) (lf 1116994971095728186) (lf 483355) (lf 483355)) (node (lf 17047216314) (lf 138550948364346) (lf 17047216314) (lf 17047216314)) (node (lf 53332287299617) (lf 15235416144) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884563640382) (lf 14765178902) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3154452519) (lf 1026943869403299936) (lf 3154452519) (lf 3154452519)) (node (lf 7047159881) (lf 131956697071716) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 990896381021896716) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 990906277968871456) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646737) (lf 3424633) (lf 999903583497863228) (lf 1646737)) (node (lf 1974449) (lf 1135024762163740700) (lf 1974449) (lf 1974449)) (node (lf 44535523156041) (lf 1130511268542185492) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114734831) (lf 108861181181966) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 117656804573230) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 102266661453876) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 936839988602601510) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 108861583835156) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537050976269) (lf 1026933971449659397) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 6493893502061884063756) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 7010555466210603302938) (lf 3547567) (lf 3547567))) (node (node (lf 3825541157) (lf 1144039658738401380) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 9150666042126304673878) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 8559955861018387841038) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 101166076067876) (lf 90119)) (node (lf 11342766245) (lf 1144040758250029158) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 7010438366023221690382) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3375485) (lf 118759872987196) (lf 1138699)) (node (lf 434227) (lf 1135032458745249820) (lf 434227) (lf 434227)) (node (lf 62128917192783) (lf 124809469132820) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 118756785979406) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10182728842672787832836) (lf 131948911902725) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834534455803985946) (lf 8412634130898297126964) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769369) (lf 15235072038) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 14765162516) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128795) (lf 1135020364117164037) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 125358016593996) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 101165404979226) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3211609) (lf 8560118003799113007142) (lf 1597579)) (node (lf 1532075) (lf 138546786975772) (lf 1532075) (lf 1532075)) (node (lf 130306960662733) (lf 9298276037806919712880) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731))) (node (node (lf 81000833945388945089052676) (lf 8925855772) (lf 990900782826569796) (lf 81000833945388945089052676)) (node (lf 33538661720085) (lf 1135006070465789998) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 15234940950) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 7969687075554907602964) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117657878806662) (lf 963869285229969460) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570860085) (lf 9150611980239078457396) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454570648) (lf 124809469427768) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456473) (lf 6125057705276382412822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6509830169) (lf 15436144742) (lf 6509830169) (lf 6509830169)) (node (lf 56630151028807) (lf 136353267253326) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440925) (lf 118757591285786) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3375461) (lf 127554489745446) (lf 319495)) (node (lf 15906152589) (lf 1135009369000722460) (lf 15906152589) (lf 15906152589)) (node (lf 100949364581849158054887438) (lf 124809334849548) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389533805) (lf 990883187016384526) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 123151744991237) (lf 14765572166) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 1135020364117164078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1022418281220735008) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 990882087907393556) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 12482723845) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 8265069188806141919290) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162959) (lf 1022431477910601798) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436585663037500) (lf 104463671476246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 55528894308389) (lf 1008923973335646294) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 990883186882166796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 101165807632416) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1106053) (lf 3408241) (lf 7010609525898806263864) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 1144027563506122780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 1044959917650018318) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211047) (lf 103363622961166) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 98964972404782) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 1144039658134208558) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 1022425978070679588) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 7674692292762348781588) (lf 8389566565) (lf 8389566565))) (node (node (lf 102264984453258) (lf 13690830853) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819308705) (lf 8855446063959214129210) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 16846094424) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204310257855) (lf 6789122479731647971354) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 92370185240710) (lf 1035953267547095140) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027399365) (lf 136354877866086) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 108861046964236) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309881) (lf 1044956070567280672) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 104464611000356) (lf 548899)) (node (lf 11879653541) (lf 1144046255673950320) (lf 11879653541) (lf 11879653541)) (node (lf 12248998395249496195084) (lf 9298194966416557129828) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909421) (lf 990874390923231246) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3473789) (lf 127555966140476) (lf 10403029131)) (node (lf 12550840499) (lf 1135033558256893980) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 14899331086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83572884127876) (lf 138547391594542) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 117659824472116) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495359512) (lf 1022425978875985968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 974935) (lf 7010456384819777716246) (lf 974935) (lf 974935))) (node (node (lf 1812127759) (lf 14362386518) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 8560136011600552755226) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 999902482509824038) (lf 7158066364012550996100)) (node (lf 11879669925) (lf 1026919677798285340) (lf 11879669925) (lf 11879669925)) (node (lf 130305886822541) (lf 1022395190134030348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958115) (lf 990879888481452046) (lf 1958115) (lf 1958115))) (node (node (lf 918813498284261508) (lf 98965106622492) (lf 999913479639531588) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 963872580610506798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265082710607389065360) (lf 1022418280818081818) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958547) (lf 6493974571253223391252) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 3825410071) (lf 3825410071)) (node (lf 1423205656064114716) (lf 9298194940028278063156) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 5570650139) (lf 16845832248) (lf 5570650139) (lf 5570650139)) (node (lf 136904835801273) (lf 91269531746326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 16107233392) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 9298122896727891165262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 84671790792716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490079) (lf 14899429402) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3506533) (lf 990895283926171696) (lf 1368199)) (node (lf 1062946280492531852) (lf 1008918473160097820) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858300615) (lf 15234859020) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 990888684574605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 126452897726492) (lf 122060556337232) (lf 3288604689)) (node (lf 4228325415) (lf 15301640238) (lf 4228325415) (lf 4228325415)) (node (lf 12618104419557713788950) (lf 1022431475360464928) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 7305658332095684329492) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1008908577555300357) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 9298086856935755857978) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621446862) (lf 1044959921408114758) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139104664527069) (lf 108861718052886) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12148056227) (lf 1080981565829988357) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 125359358771296) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 999902482107170848) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3424627) (lf 108863999754296) (lf 1646727)) (node (lf 62125695688721) (lf 15435874332) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125297862) (lf 1022405086275698708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 999903580410855438) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 112159112134702) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 1135039055815114798) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 15235055652) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114405) (lf 103364025614356) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477275) (lf 1035940073407561804) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685025441) (lf 9298185936127558189114) (lf 12685025441) (lf 12685025441)) (node (lf 123710025179297) (lf 2056412) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443547838) (lf 7969714100451206758426) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 126455045701766) (lf 1080989262411497479) (lf 126455045701766) (lf 126455045701766)) (node (lf 15638077641) (lf 138554572243056) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 14765096972) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 127554087092256) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 127554355527716) (lf 1335429)) (node (lf 15637815465) (lf 1135043454465704056) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 9298276031209849946212) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 6125012664882062114830) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3383707) (lf 114361960628286) (lf 11476787339)) (node (lf 12550824083) (lf 1144046255204073500) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 1022420479572934678) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 990874391325884436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 136351522422836) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930391) (lf 1044959919931719728) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783975) (lf 999883789738131478) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288063580436119574) (lf 15033171975) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 11953940559313576148996) (lf 9298276018015710412876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 990873291277369356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 7969849208440028119066) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3473755) (lf 104464745218086) (lf 303109)) (node (lf 12684976269) (lf 1135006070465789980) (lf 12684976269) (lf 12684976269)) (node (lf 8707800064226900869260) (lf 1022405085738827788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 7674584203072756809742) (lf 1859787) (lf 1859787))) (node (node (lf 79174434898054) (lf 112159246352412) (lf 118760409858116) (lf 79174434898054)) (node (lf 103916265447573) (lf 1116994970222805038) (lf 103916265447573) (lf 103916265447573)) (node (lf 8855446076609772716176) (lf 1022435873004388378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 9372026952319524274228) (lf 12685107381) (lf 12685107381)) (node (lf 190221015138330) (lf 1022435875286089788) (lf 190221015138330) (lf 190221015138330)) (node (lf 9187586568371679461560) (lf 101165136543766) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 9371981930616901648462) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 7674566187574735667212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 90170691190816) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598021) (lf 3457383) (lf 104465416306736) (lf 598021)) (node (lf 26941189349415) (lf 1144026463994478620) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 1022405085873045518) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974509) (lf 990893082621181966) (lf 1974509) (lf 1974509))) (node (node (lf 10805715087) (lf 136347495137287) (lf 14765719640) (lf 10805715087)) (node (lf 4228177943) (lf 17046683694) (lf 4228177943) (lf 4228177943)) (node (lf 119311441748167) (lf 1044959918857977888) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 990888684977258516) (lf 1859795) (lf 1859795))) (node (node (lf 3959660571) (lf 1035930177802911802) (lf 3959660571) (lf 3959660571)) (node (lf 1040447) (lf 126456320278586) (lf 1040447) (lf 1040447)) (node (lf 1144037465621446862) (lf 124809335406672) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9335178535360133824700) (lf 118757322850326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369412773) (lf 1117010364392734806) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 138553498501216) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 990895281510252556) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522869) (lf 999903581618815008) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646725) (lf 3252619) (lf 14765457464) (lf 1646725)) (node (lf 1450153) (lf 17046683676) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125265038) (lf 1022418280415428628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 107761669537806) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 1105966) (lf 10403111059) (lf 10403111059)) (node (lf 136901614280873) (lf 1144052852273938478) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076770979996205891734) (lf 1022421580158320678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 7305793440084505690132) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 13825064965) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222547104) (lf 9298239979323086733370) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890896033) (lf 15571116136) (lf 123709890896033) (lf 123709890896033)) (node (lf 3416479) (lf 90170288537626) (lf 3416479) (lf 3416479))) (node (node (lf 3825541159) (lf 1135032459349426276) (lf 3825541159) (lf 3825541159)) (node (lf 630859) (lf 139654889193596) (lf 630859) (lf 630859)) (node (lf 136905372803301) (lf 7010429358823966933006) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244349) (lf 8560036937906308562980) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 96768163708966) (lf 1335431)) (node (lf 3154468875) (lf 113254932529180) (lf 3154468875) (lf 3154468875)) (node (lf 121509793849485) (lf 9372026979807314968678) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 7969687072256372719630) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 1044956072580546622) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 837768490630152238) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556937) (lf 124809334931478) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 6493947549655459119124) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83573018345606) (lf 12080021509) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224218816401005428890) (lf 8855446060660679245876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 1022421581366280248) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 7969714098252183502870) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 123159127523406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 82472767504396) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277077) (lf 990906277566218266) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3375457) (lf 122060555993126) (lf 1351813)) (node (lf 12685025421) (lf 1008908577555300380) (lf 12685025421) (lf 12685025421)) (node (lf 1695823) (lf 1022420478901846028) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 6936723447322287325198) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 1089564) (lf 8560226107782356140102) (lf 1187857)) (node (lf 6936804533563976614036) (lf 1135019264605519918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 679955) (lf 16845586458) (lf 679955) (lf 679955)) (node (lf 13651122103079349665842) (lf 87970862596116) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10268893333) (lf 1144013270325116980) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 8265060181606887161914) (lf 16980091061) (lf 16980091061)) (node (lf 16913268957) (lf 16845865020) (lf 16913268957) (lf 16913268957)) (node (lf 2089211) (lf 103364159832086) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 9372062995410194464846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260709) (lf 990888685782564896) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3359083) (lf 118759067680816) (lf 335897)) (node (lf 34637904994319) (lf 1035941170838618140) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 1022431474152505358) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 7674692289463813898254) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 138546786828295) (lf 15571058792) (lf 11879456909)) (node (lf 11437512784544570589206) (lf 1144037459110920238) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 122610110881943) (lf 1022413883442593828) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 1135009369000722437) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819341497) (lf 139650460008506) (lf 12819341497) (lf 12819341497)) (node (lf 193520556769360) (lf 124809335472216) (lf 193520556769360) (lf 193520556769360)) (node (lf 210015244697662) (lf 1044957169407819798) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 56628003282983) (lf 1035951068658057312) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512069) (lf 136354743648356) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 999903580276637708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522871) (lf 114359947362336) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384601) (lf 3449251) (lf 104466221613116) (lf 1384601)) (node (lf 16174686353) (lf 1080987063388209180) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 1022425976996937748) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 990906276760911886) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 123154228576302) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8264979113515059462196) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 1022431475763118118) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 114359142055956) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799962124) (lf 1026933973664432206) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 9372080998813587701818) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 7010402336126691033100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 999895884634652698) (lf 3383707) (lf 3383707))) (node (node (lf 7046766629) (lf 1080990363332509798) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 9298239994716249522262) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 81373390077966) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3162439) (lf 7010609514903689986084) (lf 155659)) (node (lf 11879653543) (lf 1135039055815114757) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 9371981940512506298464) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 7305586271203111387150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3391869) (lf 1044956072446328892) (lf 1006739467)) (node (lf 3959857203) (lf 1144039658134208540) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1044959918052671508) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 122060555796494) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 131950321729582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11584825526706189451290) (lf 8855364995867386429492) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987498056) (lf 16845684774) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1040503) (lf 14899380244) (lf 1040503) (lf 1040503))) (node (node (lf 2214780943) (lf 1135020364721520718) (lf 2214780943) (lf 2214780943)) (node (lf 13624729795) (lf 126457528238156) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7674692296060883664922) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3227993) (lf 101166210285606) (lf 1335443)) (node (lf 1400971) (lf 139646432821276) (lf 1400971) (lf 1400971)) (node (lf 121510062301325) (lf 9372063014101892137072) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 9887797112474236461060) (lf 9060073500) (lf 999907982081310788) (lf 9887797112474236461060)) (node (lf 93091568025198314593337380) (lf 1144013269854748718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 16845553686) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 990876590349172756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 1008905279020367877) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 9371972909123995729972) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117012018962432152) (lf 138003608961080) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 90170020102166) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151012419) (lf 138552290541646) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229124) (lf 7969687071156861091852) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 122060555894810) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3391845) (lf 990893084902883376) (lf 581639)) (node (lf 15906349197) (lf 1144016568389681180) (lf 15906349197) (lf 15906349197)) (node (lf 12322920481182758551566) (lf 138003474382860) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 8560036925811680657422) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 125351036682245) (lf 14899789894) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 1144027563506122798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1022420480244023328) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 90169885884436) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 12483338298) (lf 12416393365) (lf 12416393365)) (node (lf 516155) (lf 8412643141396086767674) (lf 516155) (lf 516155)) (node (lf 140202833862871) (lf 1022435875957178438) (lf 140202833862871) (lf 140202833862871)) (node (lf 208915598835772) (lf 107762206408726) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10773132748219717271556) (lf 1026938369496236037) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 136353804124246) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 91268860657676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 7010609512704666730528) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187975) (lf 3441009) (lf 990895284463042616) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 14362001436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439662223) (lf 15234875406) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 7231979438893234110478) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 102258474074117) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1080990361923141678) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 1022431475628900388) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 990895282047123476) (lf 8389566517) (lf 8389566517))) (node (node (lf 102264984453258) (lf 13691297868) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819243169) (lf 9371954898024021098554) (lf 12819243169) (lf 12819243169)) (node (lf 123710025212113) (lf 15235530972) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 6936696432321592819738) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1035920284480454790) (lf 1035953267681312868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 138553901154406) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 114358605185036) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359035) (lf 14765260832) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144046255204073479) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 9371981942711529554020) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 999881590177972238) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3506557) (lf 990900782423916606) (lf 11476770955)) (node (lf 12148170915) (lf 1144040757645852700) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 1022408384944848918) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 127552879132686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 139646903238702) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 123157382692916) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584074776) (lf 1022431476434206768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 7674539171474529533974) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228079639) (lf 14362402902) (lf 4228079639) (lf 4228079639)) (node (lf 55530505183301) (lf 139651667968076) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 103364428267546) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3359067) (lf 103365233573926) (lf 1089541)) (node (lf 11879669901) (lf 1035926877187244060) (lf 11879669901) (lf 11879669901)) (node (lf 130306960629901) (lf 1022398488668962828) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 999887087736193038) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 102258473926661) (lf 8560226106682844512324) (lf 1171471)) (node (lf 101716973740197) (lf 1008908577555300398) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 1022420479841370138) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958515) (lf 6789122476433113088020) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 9371981916323250487348) (lf 12685107381) (lf 12685107381)) (node (lf 23220338762) (lf 1022421581634715708) (lf 23220338762) (lf 23220338762)) (node (lf 1121531563521933528) (lf 96767089967126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 123156108083344) (lf 16643981317) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 8855446074954330406990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074083391570215076) (lf 6493974566855176880140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522847) (lf 127553684439066) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1630343) (lf 3359079) (lf 999902483180912688) (lf 1630343)) (node (lf 1062952877965000844) (lf 1035940071326973980) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122609573945547) (lf 1022398488803180558) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 8560081961807954444302) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 131950321729564) (lf 14765654096) (lf 5436088337)) (node (lf 4228325399) (lf 16107044910) (lf 4228325399) (lf 4228325399)) (node (lf 12618104419557713690646) (lf 1022435873407041568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023603) (lf 990883187419037716) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 1008908580038639674) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 117660227125306) (lf 8523341883) (lf 8523341883)) (node (lf 123160269340878) (lf 15235334214) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548161054703836) (lf 990906277297782806) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369281699) (lf 1080981567239487574) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 126458870415456) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 6936804511016068513804) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 8560136014899087638560) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3473779) (lf 114361557975096) (lf 1187973)) (node (lf 1369121227842846736) (lf 16107044892) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8191291231262545068174) (lf 1022407285298987028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 8560145012202737745934) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 113258623778862) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 1144046255204073518) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1022413883576811558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114357) (lf 990896381558767636) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 1035940073541779532) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416589985) (lf 9371972912422530613306) (lf 12416589985) (lf 12416589985)) (node (lf 123710025113761) (lf 127558584352872) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555359906676926) (lf 990879889286758426) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1384489) (lf 1080989263955099748) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 139654083887216) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 14899314700) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506491) (lf 6789149506826970382372) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 6789194543922755797030) (lf 1597573)) (node (lf 15637881001) (lf 1135043453861691399) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301387) (lf 9372063007504822370404) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 6936669404126758780942) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3408255) (lf 999917877283455038) (lf 13624270987)) (node (lf 837768498751226002) (lf 1135043453861691420) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353743) (lf 1022425977131155478) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 999881590580625428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 204823) (lf 918833285130780677) (lf 204823) (lf 204823)) (node (lf 9224227824150620029098) (lf 138550545711156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509721) (lf 15235153968) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 84672461881366) (lf 17114783959) (lf 17114783959))) (node (node (lf 1288063580436119566) (lf 15033491552) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 125907840311491) (lf 9372062994310682837068) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 999880490532110348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 990896381961420826) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3490139) (lf 108862791794726) (lf 565253)) (node (lf 12685025445) (lf 918836583665713180) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898132620) (lf 1022407284762116108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 8560027918612425900046) (lf 1859755) (lf 1859755))) (node (node (lf 927820697673220230) (lf 113254932381701) (lf 14765555780) (lf 927820697673220230)) (node (lf 101716973625493) (lf 1135009369000722478) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 124809334964250) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 1116991672560844852) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021045) (lf 9372080995515052818484) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 124809335242812) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531562716496056) (lf 7010609507207108591638) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 9298239990318203011150) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 7969714092754625363980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 91270202834976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204817) (lf 3506535) (lf 107763951239216) (lf 204817)) (node (lf 26941189349391) (lf 13825064988) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1022413881966198798) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 999900281875922958) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 136348502523932) (lf 14899937368) (lf 11879456911)) (node (lf 7986274327) (lf 1080981565829988398) (lf 7986274327) (lf 7986274327)) (node (lf 119311441748119) (lf 15235022880) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 237595) (lf 1080966172666970117) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 131953878499386) (lf 8523341871) (lf 8523341871)) (node (lf 139652943757518) (lf 124809469624400) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089087) (lf 122060555862038) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 1135024762768031830) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 139653010145376) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 999902480764993548) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408183) (lf 104464342564896) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253521) (lf 3375481) (lf 14899675192) (lf 1253521)) (node (lf 16174686377) (lf 1035945568885194780) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 1022420479438716948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 999907978457432078) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 117653515911173) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 7527109350565335220276) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 1022424878693253158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982748852) (lf 8560172037099036901396) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 33537319477269) (lf 13825531982) (lf 33537319477269) (lf 33537319477269)) (node (lf 104465954111648) (lf 9372026955618059157562) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 5903597691702104670220) (lf 123709622460577) (lf 123709622460577)) (node (lf 3482023) (lf 7010510430214329516058) (lf 3482023) (lf 3482023))) (node (node (lf 7046766631) (lf 1144039658134208517) (lf 7046766631) (lf 7046766631)) (node (lf 647243) (lf 8486529212276024311894) (lf 647243) (lf 647243)) (node (lf 132506789388489) (lf 990873291411587086) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277117) (lf 91270471270436) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 6936804525309719674918) (lf 1597575)) (node (lf 3959775267) (lf 376860) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301381) (lf 9298276032309361573990) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 990876589946519566) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3539327) (lf 14765506622) (lf 1155085)) (node (lf 33538930286629) (lf 12080021550) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 124809469149206) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 6789095454835348815892) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 12080685108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227823600260169882) (lf 9298167918430513791028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930329) (lf 1022425979412856888) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 990879889018322966) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830105) (lf 15301927012) (lf 2214830105) (lf 2214830105)) (node (lf 1026930679425286276) (lf 125358150811726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 5903651734897633214476) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 999913476820959258) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3408225) (lf 14765309990) (lf 1613957)) (node (lf 15906349233) (lf 1026922976333217820) (lf 15906349233) (lf 15906349233)) (node (lf 44535523106831) (lf 1022425976460066828) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 7010510423617259749390) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 229383) (lf 114362497499206) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 13825065006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7010501419716539875348) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 918836583665713157) (lf 10805780631) (lf 10805780631)) (node (lf 2072765) (lf 8412634134196832010298) (lf 2072765) (lf 2072765)) (node (lf 138553499295948) (lf 15235268670) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056379) (lf 7969849206241004863510) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 17046741118) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 123159664394326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 990882087370522636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 96767761055776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3457387) (lf 14765391920) (lf 598041)) (node (lf 34637770711055) (lf 1080977167783411740) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 1022435872199081998) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072813) (lf 990895281644470286) (lf 2072813) (lf 2072813))) (node (node (lf 14026940557) (lf 138547525812252) (lf 15571075176) (lf 14026940557)) (node (lf 11437512784544167936022) (lf 1035953265466703918) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 135804250415303) (lf 1022418281489170468) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 990893083023835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403070090) (lf 1135009369605242938) (lf 10403070090) (lf 10403070090)) (node (lf 12819341489) (lf 8855401027962940342330) (lf 12819341489) (lf 12819341489)) (node (lf 193520556769312) (lf 124809469689944) (lf 193520556769312) (lf 193520556769312)) (node (lf 210015244632126) (lf 14899396630) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 6912548903) (lf 1080987064797626464) (lf 6912548903) (lf 6912548903)) (node (lf 14027399367) (lf 138553766936676) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 104463000387596) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211577) (lf 999917875270189088) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646745) (lf 3473785) (lf 107764756545596) (lf 1646745)) (node (lf 16174686377) (lf 1035953265466703900) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434573) (lf 1022431474555158548) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 114358739402766) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 125351036829701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 8855274923874838855732) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 1022435873809694758) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 118757188632596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478020865789331144716) (lf 1035941172919189582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5570601027) (lf 113263388508236) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976714698912) (lf 7674485122781442850828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178761) (lf 96767358402586) (lf 3178761) (lf 3178761))) (node (node (lf 3825606697) (lf 1080990363466727526) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 9298276023513268551766) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803241) (lf 5682272792713718054926) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 7010591500505180471332) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153639e80830a361532938c143023949be28f926d8952020a935c87d0fb149a6374886d90fa21b435e526790ea209a3cac8810f29499641388750f65498e91787ec8f17220c3c55261829a497e0708082a4bb18bc92dc27b0d3d4966364862f0d8217f434e925787d61cba92ac0e30105494e13d8378a4a314e46b6454d8a9a35ca927c7b90f01493687d87d6a49714443c2c0630f0a20a2923d2470f0549262468827248f21d440c524586d21a7a3ddc8750f7527ee4fc89fb0105490e06c808282c7053c041416182c600840b05241850209fc041523f8512056c8858531247b1fc43fe8838a4771cf438a867f0ed548e61a49100a2471584417d123105d485e3869216a3ff47fc3b5481f90fa207a40bc843102d48de30090dea46b053c10980e5010544f60ac913ca4671ff43f852318fb648be4358854a45b0a24915c3470601224e44987e724531d6c913c6b5060148968948884a447056c29951218e7e4482910c889107d487e1d48d4ea327161c8c9521d86aa440290dc7030cda1d6290cc0d7016d485e08d82dea42b0ea42da51bf908246fa909c09302bd448689083168ea319443a85211892211c2907c3f9086148361f48082a41712e429752098f0a018a3f0c8750fc1481e0588e8c8fcb20ec3f2520589721332901c6530d394806333877ca3ff1b3c18b485f8cce1d62310c85f0c4147f633d8768a3f7046c7af51e78e2e1da23bac775110d46b61fa864d23591df6420877d237d474e8f3881e8efb20bc3ac877d0d52474a8fcc895105d46fe29985310c2e46fa8fbc1a31fd547d603d807f035d47ce41f8560a3e319ec3b751ef816239b2420c893112e1df43ba8885106247ba3bcc779108145fe031917f05d947be29985310c2247b63568742a3d703d409245258cce44d2290c53f21b513de290807f0a4913c627b86cd09e147a633a870706a61d6a8f3c87d1131479620083ff0059478e3a187c923c31c0c336875aa3bf161c2dc51dd8b161a041dd87190b95476e1fc91b09bbb37740bd907aa3b3082c10285a883cf162c2c781e690bb1df442e86208e971d2c41bc621110a225442e4603906e180c89a51d78caa45a40f351d58ef220da8e9c8850e85473e8e78743110a47463be882f112644428e7c3f70ce61aa43568759239b12c429751cb911220c28e4c6450cce46bc3ac51c787fa0fec01644b1896220c28e2c02902bd470e19c865f049547068cd8898a37f1acc3ac51bd8b1a163c01651bb8e0a1d62407c86b101d46e629b865d0ea546de3728744a36b1a34443888910c946ce8708862a36319848b251af87ea46b644b87751062224c3be88850e8646ae356852ea353199c3ad51a7910a46963be88930eb1468e7eb8ef302ea377a8d0c1bf03d91fa62c4865b22c91f268c388928eef18cc31787c88883161c3f487ed0eea1ddc3e1885110be099c22085b88f930cc418b4441888218823bdc77b0f91467e2db919d8f8a466e43e8852a333086c13051978c6618bc1998316a32b0cfc89c5193875216e28c1c6330c4609a412547618ec2460c13051918c26187c3478257088d463e133861f088d4636058811b0335462e10d8289061146264179187912a22128c2c86b0f8d460e3e3886b1135047e05d80b9004201dc08f5181809a0792085c03901e6042a8bfc7e30f0b21843c2517d87020efa8bdc04d0b7a079a163c03d040a06dc0eb42bd857a1b1c1635179809a081c0f240f381e603c436d5177851a0c5a8bac03b0dde044a8b9c3df08aa12ba8b8c6cf0db213ba8b7c56f0d4545b626984db0db5456e2df83e322b545ae027838707f20ef28b4c207040a092a8b3c45f070e0ef28b2c73f044a18fa8b1c68122c30fe431f515b809a456a8afc0ef0215457607781470215456e0f4802b0781139627484e50db545661ef84530965455e02783e3010545567f686891fb9453e01c914ea2a70d8c7df51518b161cf438a86daa29f03bc15b810aa29b02b48a5c661049545261b2836f20a91ee644187b88013081402681b703d10016026820703d5000600480050002018c1d5877f100f2204403449d893a020a8a3c309033645163f488890f55450e3be88850e9545063f387ef0efa1de444288370a6214cc35686110e9544fe1a580b1032d44f6183913b8d7614d289cc73b0cae1bc43a8513785ee0be404151358e0e0d543b0513387da020a898c86d10fa1faa897c0ed022144b603b8522a25713ec2af5129912a1f9a893c2890e0e0c24892d0fd0eb5448e44a883c89631dd444b44ab895601ec25851218d8e1d4288fc73f044a0cc418d511d8fd21fbc3ba8779112e20dc3ac86170a65446e32f833f049d44661a6867504361d7c87e8304a22f197429d5115851a0b12889c5890b4d444633983f70eb21acc297510f85e60b02886c3e70e5d442e0ad8308a213438441e51078dd6440e39d9102a20b046c0ca51038cbe1d42880c7070eb943fe3ae875f0d5218343a250f9a1f21df444287470d521abc3ae830321fb225c87dc8890fd143e63f3889321ef0c0c35a875ca1eb0a1c18050f38e761d42878c6f321df1cec32f8754a1db092c1b182bea1d720bc418877d0eea221444b87430c1a1d62874c15b043614c435d8308a1cf0a2418350e587020f74376839ea1c7056c18250e1912a224a301c7791139180630080810c05) (ReplayFast.packedGroup 6 0x19548865271809649c2953c73d254d3bde39e8ef6a433012490c52658b164992943c491250d215632988548a9b1cec2a651f18e7a47c23a8c73b0ea147f639e91fca3cf1cf48f351a1809a4682927c20722f547ae1029180a3b316248ec517d809e45f28e1c225238546e602591eaa2ef1cec8dc51678e7e45da8afc04f22cd457601d915ca2b7082c8ad514f8076457a897c147229d07a602681e883db01340f643c1809e0f021e2c04f07890efe02783be877b013c1de43c3809e0f0a3b6c73d0ed91dae39e876a8edf1cf43b747698e7a1da23b8c73d0ee107ae02681ea863f1cfc18f40ad807202b20e0c58f03810e2e2c6838a822300ec088410d8076043205dc0490175172e2c585caa1cb00ec897412180960482092c04b0249048e02581228173012405c40b5809202d205bc049016d043e01d810e823b012c08e41138076044a2d4c5890b5116b62c485ac8b93162c2e445c78b16171a2e2c58b0b89075e01e81d6873b00fc1ce439b807e0e6a1d0c03f07410e7e01f839e862f1cfc18b43198e7e0c6218dc73f06350c7639f831c8b5716242d545af8b1216ba3aac73b0ea91d4e39d87528e9f1cec3a74e33807a38ca3e6c64f249d079e02681e68f0700fc872477386b20582007c773001d09ce031878310ea1f3413952cb86760de293fd27f04cd4b2605a8095012e18fa963cf791f6e060c72452c5a08a40e63449038a5873a3c0c18faea58307842e99044a57f0f042c683890db54af631b822b04521b6c25f84c100594aee7e890830ab64212939c135006e49ca95cc44f0ace12b295bc66d0b6d4ad62268387077d4ace36186cb0e5d4ac637685f50e5d4abe02784f0a55b163c31b81d704994a8e2c285871819443613e87f09fb339c412d90348b4f1bb488685a69f671c4c27986c50e651ce67ec85931f651cde39b86bf0e713bbe47d85829bb7376c77781751fa523ee28e88fa9b5305a40ba8da8a51f050c0a08732a51b146c27a52878cfa48861fc84729e03146c2784de99e0205d46f44ecb8a82160a719c06b003a075a4fccf6f1e3e063471648878032006c0af48558cfa124435147f18cfa126c35147c78fe21ff49434441a1c22112032c03b007a4a1403241e58b0e19c4385928c80cb15344db8e33007e493c9558441254e0194472892d122a24f432486e504360792032c54d088226dc955806483cb0d349474065a54e38cc01f924f00ca24044a989f904f649e41a686752522173487a89e50fda161c381886b10aa4a32032c6e7254e38cc01c8065002a00f4039864903ca3c943e388e9121e240c13d824d069219b410c88928f8f38cc3e3834506a625823e3c06500e600540f28f251c6600e401e8eca8ac7158c2dcd221110d11064db8e33255600fc9278065002a01cc1a181e51e4a16e4472892d122a24c42c2864904360a2418081e10e1619c43f6844110d61f1c48d45b9936e4aac2dc47c78f8e215433e8261254616da2dcc06500e600540f28f25068638cc01f924f0b7224044a989e521ea09ec2c381e10e1619c43f6927910d6173442a85b68b730a1437383431c6600e401e86490b7223a413d824d23c708648a14ecb9d9609ec12682190cea1924373889323c54a360f085b6a3c7478c4aa45b980ca01cc00a81e51e4a38cc0378011016a16e2795c1e11e5516e632486e706864a34009807100ca047432486e7068600f44aa81e10e1619c42dc52ab807200f4190929984f6094a947c67511253b2e01f924f251e27e2719c03d00724aa23ecd19d04c116e67198745050a1614446888b10d621f442a87d90b7216dc16c83a30b9a164c1518eca9fe31b947d8c6490e893c962c592989c673fc47928e3306c2061c7d852a984f6089412652a78e1e3bda952c11b10fa1f6416d52a38b9a09a434f52a1a0163bb41519068a53f0b64935888aa53b05bc654529b8cfa125c23a50f5843643d2795c11b07523caa94cc5ed0e22499294bc26904c14a5675e8dbd02de3dca949c67d092e1a8a948c5ed230f19e434f4f67897214c2449c745230e224a40ac86b102936c66d18db102de3d9a6d1c16902ea368a947c6490dce2584487928d84360a1c8a1c3010fcf450c3f3528b89aa1b6a944c2970db54a1e44f91e0a50b0bcc941c33b05794a0631986a2a4ff46143f65131a2621af28cfc5450b010996338870b03c2467c132527d83e2340a693c0631a4e029a93dc67d092e1a7277bc67b0ed53b2e01d803f1d963bd42d98ef6a4f300e401e869f0c660932932c6790b8d497638985150e5d493e2c4924e90a7225c87d83009027214c43e8812a49f1bb42fa85a68a9b153401c803d24ba18ec927869b0499212e435884aa49f18bc927525f8cda16d292cc8750f06018a923d24700c51536317854d249f09ec3514d6580c6493c0e34d51909221f44454d078282020a650d2650a1d1b2693086c90e6523ee28f80828d93052c92f454da4ba496465086c90d821534399869b226e359468c86d30d92012c024804d009e329c6348d071aa213d412d84c911f549ce939810524ef20943ccc8830f3149d63e58272a4e70f4c288525180c6028c693c78b0f01209e41388751a031ecc0d4454d8a9a328625484a524a1153639685ff0a9a15ac937804b194234041688d269a030134680454da4a212442a6804d009634b465382d11a0d)) (q (ReplayFast.packedGroup 6 0x1dac58d863326e52fe6297853107ee055c52f4b1b97f220cc8ea881f111e2c6c14286e710da4fc4307934715112c6e5fc8b0716362ca408d83a909a12fe6385870d17f14ffe41c91d524662274885861922694ff60ad91270a62186430153fb83aa16a29fcc70710664754436889d0c2a44d29fbd1c103c94fd638593f383c20794918d23105b14fc62c3870b10d94fbe1468318a7db0d1c5bb53eb82b6055c52053e982ae4f9e420875c845708ac18d53e58b9a171a9dcc35127714f8e1a3828902b60c2430f9222a7c31c04391855f05ca068c51853df84d24f629eec34705120c9c18153db86521b9c3a353d9816219dc131533d82b60a2499e53d7824a46e407b8318a7ab1b7c5f553b182b20c9c9d853d38512485a9e8c1e120694f3e9a884cca79b0a1457f533da24e14c430e933ca21f1bbc88753cb8c7a093a9e4c4b917894f1e08d870d24094f161fb80b10cee111a9e1d3b9032a2d2408d854b16bd4f061448302a77f450418153bd8286048a9ddc351068e2aca9dcc3f7016214cc0cb87af10714ede1fb9222a76b4ecc599832316e94ece194832715fd4ec68a0884e944329e45108a41275f12e49d6c21b224d4eae1fc854ea75308240f553a780f201f40d753a58c4618ac44153a38d7e1b1c3b593a18c660c5a9cfc14b035e01e417d539da31214ca9cdc07709694e660aa8302a72f0a341604f53861a0582741cf53030e3a0a9cac13f02394e4e3cc8780a72307549c7c65b0b5d4e3603b852aa7170d649be53898cb20e7a3aac3370ea94e1e1128316a48f0a3436d448ba48e122a9b4c6fb26d14e161dd84f4a707225c3ba8742a70319243728742a6ff025405d537d844a4dca9bdc1cd04954d8e3889362a6f31e9c0be5377877611b29bac33322054dce1979166a6e317a4397536f870a0e6a9b6c7150cfe1da29b5c4b90e0a4da636f91a7a1d614bc3088617234e1d0a9b3c2f30e614d9627f855ea3a7474c26653638bd24d6a9b0d1d50a614d6e2e285c90c4647649ad535f8b9a13ec38f535d8f921d129add181036e16a29acc287064a4d529abc38107794d563a2922506054d4e0588e5aa6a3208443753118a6e4c429a7c1811e894d3601080ba837f06fc9a5c20b23014d264478742a68f0ca43a2534587221fec031474f8cae1bc43a7534387c20f8c3975341901621da2d3c5f90b4d4cfe32c839922254cf68ea886ea62b195c98a533b812602d299cc77510f14cde22b90c6a66b03d4999c14102394cc601483bea65f085c302532d8dc21744390532b8cbe4c1a994c3f70972214442b91cb102e208429a844b031a1342993c81f10654c963e78786a647051c0875321a62e14ca98fc34f224a20c298ec02302b94c6e04980baa63303cc08742718f0e1f3c13851ff83aa0afa86fd1ff21bd4c5e8c4874490eb080c0fa8874905f068c0ab882ea62b1bc488953138e2601f428d8737256e1cca988c65d0e9d48660499218a61f024c05b530d891e0fe4236530b8e1e1da2984c287061120be298882f0abd4c1e19f90f2a60b14ec3a753038c9a1d0a980c33322714bfe30085d121bd4bf632692e925f746243a152f981b202e297bc81510694bd632e90f2a5e71a0c8f352f181c606ba977c1830ac14bb626c8528a5d743ec87a52e989724b9e1fa852ea5cb1a0c2a48768a5c72054223474b84360c9c3a552e19f5a06047af52df81623a2296ece310312384296dc19d06ed4b663758730a5af085430252d587ee14ba90ac27924294b4e014811ca5a303d408e52cf82ae4b361fa8532a59313c427784c102394ae610a92b78dda1812956c4ff0e3d4aa610d8308a5330854304528d830e3faa937c70f24bf1a0c3b4523f81ae02e2237c63108dd485613a8082a07740ec2d990c2a3ff41dc38e90d6a3af0e041e051af801e1dfa693c0311a4d464633b9190a1d30d2c874518b80924b228a9c58925594536253926ea27b0fd489e5127868e48fa6d1c04d23ad042e0a2810a912b00e48a645a78b12169a132c58704c92226384921491071cf48ff48818c8a46ba43ec349224d21ee20b92b890eb161c95b487382ee368a438c58724bd21ae32a929890d3195495448618e264a3208fc04b023d213e1a2918a908f0d948a945958b0a1652081c033020516d62c385b4839300d40e441c7806a071a1c9c03707250e4601b8390872b00dc1ca40a38062028a052c0310149029e01880a6820f00cc08340b3808202ca0f1c04503c504260198108839700d40e54105806604121d6c04707590eae02383aa875f011c1d745b78b0e16da421c889108d202e44a884e9007218440147bd90c21ef23c7c8610f1d2006430880a8ffb21d4400479b90ea1e6a3eec7fd0fb91f563fe87d48f5f1ff43d747a98ffa1ea2410c8431041204642188108f5b210c3d647a790861e9a310c86b0c41216e4358868909321f443d47d390fa1f4a402c87d10911fee3fd8804905b1fec416481b8ff6206a406c7fb101920ee41d885a8ff320ec3fc47cf90761f3a3e0c83b0f811efe41d87be8fff220c3ff47f391061fca007c881001d1af643986bc90df21c435e478990de1af2031c78900c51e1e3c380628f031e04031477f8efe018a418c34f02b60c0c35d83050c3e1ad430c875b112e222441885348b2f16142cb45998b0a16622cdc5850b354ad602792b4a21b) (q (ReplayFast.packedGroup 6 0x1e22a3cc5a5073d51de07d86daa8eb03a408254738376075a15dc211004e03cc15d94718b46075aa37c5a50c1551b60818007014551ae077810ca8d31cb417d54678a2a0482a32c0eb02de0412a31c45309d60ef2a30c08d0159517e04c815ea8bb1efc3cf40b3810e02caa2dc08b01a602da914c6210fda226c914545990a61d6aa2bc08f01be02b2a2ac20d03ad46d68da8742a41b00fc9064c7b806600dc63d545390921c82a28c6ff09fe132aa27c60d0eb5513606180c11f75512e06780c51c4d51261eb8d5890e31c0c8f091c110e1511e36786d909e5475e1ee91d6a88b212444c54438366071aa20c34b043644fc8a28304a87f0524089543d844a0c6aa1dc14d0a4601ec0d7543986664cac11294378d8e0c72a1ac295063950ce3e48746a86304fc091542fa0fa0d94834542d81aa02e2a15c6810c7d50a6046815ea84f445c87954258cea1d6a714c18d1c51508e3e982a8a8431b7c3a3541f86320c6c36786330ed54fe63c7879ca1c7482487153e18df61d729d9c89d24394e1607e84c3004a057a871c8290a192dce07a812096830a1416d4b1b969211f45a048318c660c7a35ac21b21c50e9e37d93e88233046458d83a710622dcc5f791d5113a20e491993eb0d6a2d5a418c3a710622fbc9f5853b0a6214cc32e86b30c2e50445ab8a6f16262946191931e90630e9c29d865d28224fac41c923317de29449c28b57064620c29c2d1d5113a20e491986b5148129468ea889d107248cc35a8afe874f4e1429b93b3074e29442a293c8a7670ccc5f793b32792197ca0890f30dba4fe41428b128ec319d43b053b397de475444e854527654e162a893850aa52946298852f02ae0fd4528538586662fbc1aa8707227214ec32e941121e62f4435f86c50dba1bac5f5921d1132227442487ad0ef24f8427d8a6f17b62c4c0ab81a305ca06549968115270a2f8aa0ec1c30b2d506e340871907761712a02c3ef0c152dcea02854516e550660ab8530a82f0d5c3ae46b5869e1d7c3ae86190d6a0c229e1c32521e946361989386984f1bcc8794b718b9a165a08cc119274a2dc4a02854b16e72dcc0ad93c90a612dce5af84b9184d2dc641c923316e2056c4278ace96e320cc40f926b02324e945b8854b0a921a0c5af811b0e1a12e426684fb16e61c3c3758733262e1dac1708bfb06860b6a5b8c8390f5e20cc40f8119274a2d249e1854727d62d7c9e4811b0e1a13441d48b7124760d0c8c653c382324e9441c87af16ca2acc1a893eb1482068c9e153a586b20ccc9d193a521e5505637e886ca82703840d754118de60cf4879540f8696086c885540d8c261d22a05c34b043620e4919910aa80b4faca02540983aa0b1295ec28d257a459aa03c3f70cee112aa02c53307ee2e8a187c30f0db54ffe144834727fd2c6e58d8beca80312c429951e5a3ca18fa35ec7dd0d794fc637a91fea7d31d0c3e4875ca7bb0c9c0ac93bea1db4af418e4b1b963643b29eac51514194e863b6876f0d9e4e829e6c3f926ef1a049bb53638dda4d8a9dcc61b0a5d4dc60588e8d26363eb2876d0ed17dd4d1e2e681e4a1db046487693eb235f05847d650ed82321dde1ac876d0ede1b3c3bb4ecb8e1e1db25d9c1e1176538f6045802c96e72d9427f8b72984f4fac298486f816209920edc5a50c0904664378119184e30a45fe81db23aa227489a867515d9076e0ed8f66984f21bc58d8bee97f319d45734bb98e22500a58dc3550e0e28469f48a6e941b1c4ca01428b8dce4d1a10ec1d521da0c5a08cc53d0a8a21bc08c8c29176e4ec41fb8897239614cc0edc1571525046629e854510de04649f581db1772297c5a48327228220c20edd3eb07ee14cc41c91d5246622749d88a9527ba2dda08cc53d0a8a21bc2b485670aca0464356821d0516297c0ed815710810a2e1fb828b10de475444e93b117dd08763899403043a47541d3cba307ee0a2e299815714dd0876447889d17de44d49d8860d14be4d1c583411997f220cc8ea888f113a4dc49ea81db276204649e641dba7aa2ee41aa875c82330cbc5fc883323aa223c44e9371106a46149d88c270dbe04648b3837515de08641348b1a82332fe48ea889d27622a540ab8a0f1416284450683f7051a0cbc41c87af106a48bc40a918510660d0c57780b10cee4ee49e2844b0336067c0d083cb0746045408c81db0e3230740f083a703ca4fc413385d9051608748d741db8e7e156427a86c51d96130495e8405063a123498d815f1032008c046925903de076c8c08d7902f238f29eac7070e02309a9b8c71328064dc49e691352762185458382850dce21b29e6ca95166a0a143738329280e21b29d9d135276219d456053b18ce644d29b8c6a90e0e1c2c54a8b35183a0ca43a2864918261bb49b8486f8a7a15942a3854910de2ff45db811b0e1a12e41fb852f106649ac40f84d107460ea460d8715247619fc2e5834306b207645ba828905bd4c5e387940297f70a249e64b1b86a24f62437c86f16362fea8c6cb4916be46345594bfb97f64f549e4933d16ad2fee386870117f52c6e9e4835924762fe49be8b1a90df1c3ca0193c910dd2886326931690df2fe441c91d52466223ca0093eb14424ecc58d923b068650149d882850dce21bca03c60f0e894ec657f93b11541501635a870d06062d7aa01c6ef05e61ccaa00c3592476) (ReplayFast.packedGroup 6 0x156c63f55bd829e0f8429555bb8d364cbaadcc16901d649caadbd58b1ae9532e32194caab1716242c5958aab6b051408955b397ba173c5f255a581de0442ac5d58b2b4a56c62e985db14fd2cc62e78b30ab5f16242c7957eab5b300c60085db1809300e2e885d3180533262c98cc8992f011c0218c96ab5703341394bc38b12162c5e185d1178156a636586d50b16163427a84f308a60efaad3cd751ac61c7469555a58b12162c54485d11501568e183861f0a6956862c4858f2b3f08440eb559d88b6516a13ec27d0d45566e2c4858d073d5666037807901be03948a955978b16163426c83c0ab2b22944538082ab27358c6ad855b19ad564620f83e50739563e13b82170d3d56361688c8caafb00ecabe558b8b12162c548ca831522173c5455589828e044aac3c5890b1601b403586048f8f0d343e390f4ab0b31140ba8c82a933037ca4c5583a64a09baac0c0df0959495e36586c307da495a9a1c6cb0d864d0aabfc20f03ad327e6a58d5f0992327aabec0ef011a46f2abdc5890b1655e603f807d0c0955de6268175191155d641c9233060555c61fb8532aadb0fb434d93fb81ca12ca4d9c6670df61d6a4cec6f527f5170602185c11c211e163c28508925f0f341be83ad0a1a200441448038cb6444a3c1c381073d17060238e7b2ae217022e1c803105117062e0807f024517064978e85008e39ec0228e4922b63a3c09285c3008e39ec0148027078217043c186f5073e39d44d9899d0e3a164c72d82b91c711e0e0228e492952396c38e89b28b83011c73d80451c92170435f86ef0f061bb4ab38e752ada38e2497c0471cf60114724915b1d1e170c0a183e10242149c07686ef0f061cac3768dfd1cea396c1638e390546164c4975573a97204722e1c5c3008e39ecab8c4eb1d1955be3d887990205170e0228e49008e39ecab785c318ce31a4a5c8124aadf011472480471cf6475c73a800922b638e42d68e8f2adb164c4ce556b841207a2ab4c0ed027a0482a28c4b928a1559e0eb82c70422171a114c29304520c5aab2c5cb26961712ab1c5af0422444aab0c66104a1557e0a4914ea9c71b84a71555d8e1e545aaadc0e301ca0dd2aacc0dd01ca10d2884c6fb2212157aaabc0d52675555634c86950c7d554e25c8534aaa30d648f8554f90161d12aa6c6a506de1cdaaa5d137010617fc39b55498a8215faaa3c11d09e155161fc849126ed46968d28876aa871c6495e55418cf217b434e4b718d4a070c5b8553f8cf6545a613c651066e309a8d3c7050972469a510ca2125d154f69ae8758aa6312e4a98553b844a4482353d2410d4b1a9c31186a4aa73194c250869c9113161c444553786b23bdca9ac6cf231954ce3758750aa631d0c8c492d4aa5f15243b7552d8dfe13fca95c7432a534ce438f52ef890a0fdc33486450e862234442888f102a47e43bc844725de14caa93c7170ed954961dd941b2a3a13e42e592710416548e0139180aa430504091480b90162212a8fc077023954761dd871909dd340692c8d00aa37196c12755198bb61c7a8b1c58b22c5545e1ac876aaa2b2264424871eaa270cec15f55118f1a028a3e5c0c904de028c3c587caaa1f0a4407982c4aa1b0cfc32f8752aa171d6c30c8300aa131c84a83c84910cd54162f386790d39540e33d91e6aa03151c9b654ffa88a1d6aa7ec54926d953ee2a4926ea9f3204442654f7902a110aa7ac15b02363c5aa79c6af0d521ab436e926b103e0b6c26682e109f61ccaa78c65d2821532e33386fb0bb6532c3ad54ef8496094413c80aca9db123c90754eb84221812a74c3552209539e36782bea9b319143a451ffa9b2226a511c1d50cb6092a10ec64523fe288ca6d87490e860c8436e86df0dca538455a8ae3051a089432d821ca9cb210c4325453a8a62262a6fc5db0b2e537c39054e38bb61652a70c6df0dce2a8a511d1ff0c8a1d0c36f8a22a9bf210c43c541d909650728ffd1ff0c8a2aaca6d8a1ea9bb094c12781cd044e00b2a6dc3270e91536642d868ca3ff19143a487430dba1b943738acd153e0a3419082f323fd535e3228742a9ab1b9c1928744a21344243ac54d38c8a53463738742a99f198421854cd8b6643729fdc65b27f54af639f92bca99746cc34554c983ca07843eec8590fba0b7aa62d4c524e1531e2ff80650105531607b80f92981530e0718577035d530639387250db552fe07994aca97b0a8c0e3542b87820ef48b5942aa9770484a5cc0f901ee1b6aa5bc08b01a602d2a5ac0e9020d10ee3118631086910ce21d8629086510be217841d0c7d52ce1498229063952c63f2879ea95f0f241be8105291e0e42a56c145021952ae32d85a8a953050410482faa2c30e7c1cd865922c116762ce84210739529e315863d086d4c76013931ca94b05d4082482780c2017402c88270a11528e327860688eb0df41c8446f88de11d2a50c67f0ee1527e2ad90d68f270e443fd8792a93b01f4294549b81ca12d286cc0770a5140ee81d90d8a933109c25a549781be12caa4ac4190969524e1f183c2a4431a0c91054918c4618c421b548f8ff61e82a46c08100f212caa45c5cf072552263968608a90f03d493851b58c8a46d2a42c3cf24b1520e08d94311ea910a6314863d0495106620c84290c7d52060fd8035008604b4904547f842e0fbc396860aa8fb007c041547ba45e)))) (q (q (ReplayFast.packedGroup 6 0x2f5ab04c1352c115b5691988910e8d50ce38791fc8bef17dc99f512182b214ca70bd64f0b89220e8ea85328c1f44845ea864517a250cc5eb867b0c1e2d4411283310f130d64441460fadaa1fb470b8bcd22422f543228bd104f650cc5eb867b2c7a2f4c320869f0bce2f3c37e86df0c1e184cb6982890f120c041a196a509722efab6ad12117aa19145e8864104f650cc5eb867b0c9a2e0c42a8b9d0d4611e440a93c5159550ce8908bd528662d44b6982892daa1c1cb6656d5869a2b2ab69c32714d150ce8908bd50c8a2f4413d8e17179a183432082250662092c0ea8b0f17aa29a419486e70e0e50cc3ac51219c2e46545e64e178c82190c325864917a22e0c5ea827b067e4c1c39d941110aa2c3c5ce8a6922422f5c9d2867b16a21a8c5658159064612948c581610162385a890c64917aa1904534932b0dd62f4ca088b0f0c22184c37d912116a2056414383230a6648f418351218c820cfc308860d044a50e4890815306865b4629996cf89621d6ab66c60d0c265162b65c3ef0a55058e10981628a170fb434d8507842a182a02fc50700be142ab64c3d701a21dfab63c3eb0a4d5b161ef8453078559a61f49668ad871c642e456c183ee164c0d981c8ad7f1bb42d456bd81b2116c98756bb8b4a075aa3ec4a1095251f41cd56b982764962b5bc0d726755ad6319863d08ed5ace06f842728c15ac600f839ead5f188c319824aa267085489940998136026431f56ad81c612d222ac5bb08aa0efab55c69b2531108e06f8422ad530a3c01651eb836e47aab53c67d07f2194c31f5255827e4952926c28905be493418045c38b860e42b52c7171ded491e39f9246ad47194c94396a181ae462ab4fc6eb26215a7636286cd0e655a6e2c6858b0daa1b2c277969987be0efab4ac20f06d6092286cc07b21b153a6b4a94e8ad2f0a34197910ead2b1ebc44f9134ad2717b439b5389a71210dab48c88d1096166ab46d68d032d5a3e06a930ead1b1eb444e568b890a5a260588e7ead0f1b7ca9e409d844e0272b42c21b10f951d60949474ad0713ac0904829a41220a428743838736593c1c1846cac3b0ef4b0e83c0a8ef03f4a3b5681810e02fc052567f846618fa006c00d039159161be9644acfb1064056567b87c2020a601cc0317c559e606a962cacef011c6805277820a49dc2864423884602b2b3ac56902c20d642a855db81be576ab39c45b01b202dab38c5732cdf0534295425387de59aa124c2490c56094ab36c299020d59ae0a6845cacd3169430356678b6207a2b32c1752cc706a4a3687b0aadf55bc0d445c38b861422a34c14f28d159862df81e8acbf05bcb24565d87d20e7ab2dc3e30781596640181d6acaf036cb2ac42b0159594e0a7872d07de149a650cca10351594606d80acac9f0e041ee839aac9b0f9c291564b81961024052564981120292b23c7170a964bcab22c3cb0755590e10b8082ac8318a423b563f881252bab1ec5f50c9e1a7ab1dc3e1077958e63d881a8ac6f022c06980acac6b08448ab56338d061dbab18c3eb0aee14a2b17c08d1129581e0779606a90b011ca42562d8026006c041562b83760a5ab14c0110032020a15cc0f302190abe15c82af0db551b63c5946ca96352c4084562787d6038c256439d87060e72b12c10f22ea03cab11c7130e220f02b10c2af03ad587e10b8606ac3b1a042e34091856a4c8a047c08f012218fab0bc4dd2c2d586e1f5814309ba148aa3cc3e928f157b601995ecac3300cc09a83d72bd928fe51f8a2d064a2a1213ec65504f9585e0a18b7288bb00e406d808288a3114422e863eac2b0f241be83ab07221ffc40452f38d061dc293dc6df0e8943c62a592f286830d0487844698c9e49ea230c46108d218fab09c07d00fe16fc304546f87d251bab08c569035d583e2d182c6ac1b050c26e8120ac1701ec03c839f0056075ab04c10524ee1422b03c1490219581623383bca25b01ec896480188ce4c3a001c8012412000c1d5560387ba119c9ab513381ca44ca6c2c03707a64822439c8731b0a05b46c656018de61bc40eb53078cbe1b0c9834c3d987a05e40b68c32abff075c1254ca38992328aafec597108621428dec093237957ee65a855b196557ce31b95f2abf3156c69155f798de337c68d82a518e957d60608c5cabe70944af1824eabe331b409a8cceabb3174c5ec40a78812032c053527d854204cc0814b258b12162c5908b250ba62c8a675d5d924fa33aaaf7c13902623202af6d2090f3a0412af5c08b016930f6657816b187957a668d81791875579e01e803904a131de31b86d70b12163c361824f049655f463b47e3a4121c743f182ecabcb022405155e38b12163ca2a55e1829214aaaefc0d10186317263bc2c103ad2cc609e80ed02192cae5988b2a98df577c63b829f18dd577e15082a319c1577606c808b2bb7109c05655d983fa07dc66d4ce3806e00d46714d6583663592aebd5d702ee05b463555d798ee05a465755d5818e033c62055d3a4b21e043c6946d8f3251b2ae8c42b07412f0e5e18bc698f300cc01b8c78ab87570c61e817518ed570e0bb95c2ab9f006403380acab9b092cae5c2b72b5d572636190f2ab8f35642ad8d60ab8b45a40f455c382f230ba68ad5070d1933be6778d1503e6340a677c20103ee33baacbc3e12b2d57066698d5f9aae156c6af55bf9902) (ReplayFast.packedGroup 6 0x593e0a581aea847508c445535ba226593c9ad57d382b214c2be8c65128220cfc13d837506e2052c17d958f841e5abcac757cf83c21fac93582d8a407124490157cd8ba65f2e427926303c95f261f684acaf8f199cb6d4e3f83c202c471f57c584362172bc9c67d0d45185691c97931132185443657c38e864ee6445888510da47e49dc53278236055c90293270a6146768ce8266af83082c0f5513183c216da30dc15b2f7e14d430f861b2262442abdfc3470512056cba851bb8df6217a258cf67096246eabdec27b10a95e4e3ac88992f26225abddc58b0c0235d2bdcc08d2ca15ede14382aca8b30d3433a821b28b10a6e2cb829b0e414b8e41a847f25c55ed63288752aea7056cba9940eaf6711e49e2485d8cee0fcc42e576b87ee5daabd8c76b0eda1a0c2a757af84f60dd2bd6c633049d513ea278742af570e5c1c5551d8ce61d629afd41b26be5472bd4c655049d30062ed8c00adab0c94b6a57a78c861882bd2c34b2de91ad61a586b4af4709a421457a1a10a423438e9068af3f1c5c36d42b185621b6abcec03d00760b12bcdc3bb0e321a04ab2579987765592bcbc6cf0ee1385e33c85e71c2e444abcac1e123bd5e4e43691cb27715e4633e84910d415e3e7f08f5503023e92bc6c6670c8a4d72bc5c4b125a9542e3f588992a155b56b6a90f4af130f9c295578789e613c425f83bead475a8c42a57859d0a061c7aa57839fce3c140ba8deca8830554a2057818ca612447e54fd39cd63d040c38fd2aeff1244bbec3f908693dee04c8f7a9b3f05ec6cf577bae9a10e2bbcc67f0b895dde01f803d0b5d5dd613481c323855dce06a918aa82b161ca0a57718e8e1f563ea8890aedf01fc25743938b260e4aa33c51f28cd3d2e2e78f4aaedb0634743576b8cee1882bb4c04d009e172abb3c63d04995d96bb28900881f0fd420745b78cca174c37e85b6aecb196c2d557638c2e103abb0c0eb02055d7e2e986fd0e414f962c393e4a51300a40159288aebb1bf42da575b811a0592ad1d1f92252568abacc07f00fa182ababc6430bb61a2abaac47f0d155d4eba887eb0a6a186c43653e58e1221b268ac6430bb63454b834261a30a216c130868d03b24f920e0c28f0381171e33f87150b8d5d46419883910da48cc30e8308ae9f0f9c1cd532987524ca444441c184460702ba6c6290c7a0942a04c03d007209227e1c0251f853f2e1fc84369f8700a40b34f7ba8ee059a769c6f5281110461f984109b933b4c7bd816f1b9137567738dd502ea3f2a799c17b1f95395e7e18e571e655d2e0a3946aae9308941469747866a0c72ba2c1e1268130962e982649823309460885d1183510b62ed8c1e8837106c216863ea9bf190ca6f5743811e02b2a77d4ef011a0942a72d4e50d195d06311863108615cfe1f3839eae7b1c442e34f3b9cbe3f2c0c38f3aa38b00948e2573b80c6206c24457398292043a1dcc04f077200b2b9bc5cf18455cd62e98c0eae675594318838aae6345c493884f8ae5f009405b5563aac6182488953418dfa19942e985b726821c82b96c66f07524ca48ef51cda37612e48e6572b8de64caaa0ec5db0dc2190c8ff89b304d2226ca0e824aae5309ecb93c6550d455c9610d828903c20b641309723a30a1f6aa73c6bf29cd4dee111937aae434c6c05d809506395c7ea908123027a0b029cec6490dca165a916c3f5273a4e020e6c02d009e5b720e0c1cd03811276251849ca44b1d14912922cae3b055c8df571b8caa5c66112824aae2f5c14a5957158bb6514c4d947d983c21f64b7957138ca23bdc35f90f2ae23085c30551ff8cce190c4d985db23fd5c3e387876aa4630784918970d8ba20792b85c7452e131f2490e57078dd2176cb77568d8cea02c4b46875aa8ab1984ab09455049d5c16011802702bd4c861fa9320ae0719ac33a8beeae031d4c87796ff8c465bf635f876aadf7192c3218b88adf34cac35f865f0cf647f413d85670d4544ee33a821b069a18843f6883522760c22a84d5090d1954ee32f953aabfb190c2e795fd2de55bde1a996ef288b51144d9535da6ba1d6a936c4a724d95bd6a6a922527855bce2e781e4ade30a1c1919398abb3176caec56ef85ca1c04390549581be5252a63c5fd298d43b639f90ecadb71914b6d56ed8c8a5b62a3ec03f28f9170e1e985c2a4ef04d493b4c778c4a31da001c04700054afe02792beadd701dca3556878df65a1a497c135125d532638594c8a62701fc98951538c4a454ab6ec67f2db95ba6333875ea4ab012c92a569584265a528bdc20b22f5563e32a958ea94b04c4a5254c3828a530a23ac3cd08e952d609794b4a97b07eca5e5489842e5222996c6fd26595b9e1f38526acd30844b3456e588b64be2b5dc2112d7516761f6859c88ab0f8c22a56ab87da5aaaa38c21128e158c60a69630ac43083cb10561b8ad6586aa37c21128dd51a610b9468acc3082cb3056278aee589aa21c1f1288556663129598a9c7190ca7155f38c4a57ca444c66f11115b8e07b9270aa0b193ca82546387be518a059c0bf01655136062944ca8970344a2548758e0621d2b70c14528d5170602085c08f070f743c156df87ce566aa50c71529414e4637a9390a6af0f749ab52b587be4ad22a6c6270a9945f61ee917cadbb1c54ab24e57830e395ab6dd3830ebd5aa614896a8adb34d743af56d78e0e)) (q (ReplayFast.packedGroup 6 0x2ad25b8c27b16e261aa3aec75f0eba1864913576b84365daac37c815278961b630386a4b0d71954b5786a2a45319cc1f99228b0cf22148708524b0af054cba45225b0ce1bbc5d2985f30ae4edc37786c7244a591c5e384b9270222148fc853102a6056cc298b58a44b1bbc9db86490dba0d645ac8ad1043648941938a70b0cf619c3778b5930a2615ac34c5cf04c9619ec3386ef15a1619e9db985f30cb1924c31c58530c3086c144976b0fda503a9e7c28902361c349e751478236451ac2fc6ef0de62fc2994c7092651617607284aeb0b70cec12458578dde2fcac18c68b071a11e4c18584d876e55929dbc6ef0dea4edc5ee57ff8e0e5ffa9dbd84d0dea4edc5f08acd23d2225c8e5971d14d54edec2886f5159a2d4c10d93b717b6613432286dd30ae48929dbc6bf0dea2b3438086dd1dee0d0c1ac8b530512503cba987ef097247545e090f1276e2e7ac2cd1f9225243a2c2bc32714d54d7e36e86c526bd61561f182110c1516e62dc8746aa4b1a04a925853865e0c62c28c359065e4e8ac27c4dd09ed54ae37e86450ba654aa405c6450b6e202c3a1584d8dea1bcc5ef56cfad9e3d9aa29c6fb28a646eac25cbdb17d617445f155b3abb256cac24cbed17e2176c5ef5847af7e14d2c22c5d30b9e3052c21c07f00fa181439b584187c64cc22d3c6ed0cf61c3c2d3583f8d0611b29a4c46d246b0f841e051bf84f65ea2420c6e725dd169e32785f52c7a4ac42d3869d246a1cc2306c841237e4f9c3af91d50d5218349a4583d82363d6ab21c3ed2c8560ee0b0982eafd30584bf451cd87ea4732c1cc5f5306f09ec35258358df61d62c19c6eb265560c629e8430b05f055c7d6582d876211bac15c70f0ee1359640a844a83e307c46b258298246047438994b8b04f05148a75825852a0c7ac11c79d020d60861fc84910861607e0108077021d5d8ebb1868ab03b12e496a581ba73a35449c058118ca66042c00c3f50c41563e13b958eaf771624bdd439387aa0e4a799c1751e655dfe3829800ac43194cbbf553b867254eaa44c3ef291150463289410837706ecb10580f85de603ac0cc6530d3d605e2e88c129bd337a47f157cf85125f3c35a45e78a8e479a1d9c64f0bce0ecac0ac6bf23f90ece38c867928361a7c34e85c505020ecc256581387d612b2b7ec76d0ede1afc31190f2a623194c33d84a122ee4c44351835f2df95de638a9778aa73128421b843329220fecb2e9538a28b068c0aa884f228a44fac08c4a10d451876419883910da48cc30e830686130d0c184580f84220af2c06c11b1e89602e0de81ecb01319ecb945807841a0de2591c5d30ba22c8ac01c34706115f8e144834703020c2232bc6572eed288e13d833b2722075451196af10d6089c2119728afa3179c2d556c9864e0d1cbf1400f801e5b229c6c07b2719541e32185db146a541cbab578b82c205547d4539985120d1c9cc57578cd2121434556ef867e45dab68c345154d5b0e32b9410a33b07848ce970cad0b4e04405970ca62b0e342e69314aa07151ca81551984360c02a85c669090a5d5aa27c71930054fa61119180a783046c5e4523989fe2f2288ec67d08e1078e333868a8367078c0d983490e020a2488e815b2d09447688e8a2483c7513c9e081e3064e1b7c1a4870105fa4f9c9f493eb2472192444d8a6b245e26742e685e7143e0794536544f83c60c941938a2a90ef21e443b877521c2513a8f2c67d23c94f0636f83492f8d4cb636f97c6a4cb02c408d8e048f832f9cb868ad28c2b1284b94452d84f6195494942a98c6210e20d9c2a903664994534852d222e28aa296c3491366225c87d8899109249ac44d88150cce1c0414482e50dc65bbcbaf82d90e46173453681d909fe299ca0d96c30f82185452b83a30a5a1214221526586921c049e041b383660d2438082892a1629bc3288751282244e435f86dd247228ac535889905ca49ac42482d92dde4cb40ec85cd24ca29b2a85c34927830a2488ec159223a1f02966c53b2f690aa60d9913905525cac1a489b31132212432f92cd14565c1c53552cd82b20d244d9889721f6199c0d9887d27820864191941d16210aa60d99177259a4ffc15452cd8eae1c6c17e835b2fa144860d184870ac128d63709518913f5e2cc0047c18612186430f96d08f7f1b84325859685b70fdc89041c98caa0722154c2fd17120a9e9f592cc839309ec12496af0496515cb9441b38642078c19f834903661efc91c41b386420d2414487012a16212493587d328b20b9437196ef05520a9c16d82d903ee06cc3cf9475113e5bc20d9c1b303911efe44b90fb27820cec0ac8a3483c71c0436f97fe83931f043df81e3265a0722c02c6b70a695d46ba88534913f48cc44f9238b0070eec27c52038cfa480ac00c6730eb55ffe14483492fb95ff6bfb814f0af95fee1918aa4aff301e403b82faafef15f4b63857eafeb08b411d863eafe705cc6de57f186b60dc2b64c68d0d165b2438f57efa2f20de2bf6c4a10d495a1633a9684aa370894a8d57eb8e3213caa03c0b1280d2d061728b40a22f0cf43799411222e43babf4c1571f515f9ea5981ecafcb086c8a157e382aa4d52bf0c22528395f7e3e49380afbb5b349ae861922855f6e33e96a2af331c64bcc535385ca4d4a30dc2890c355f6607b8124afaf195434f56ed8cce5bb2beac0b10891) (q (ReplayFast.packedGroup 6 0xb6c32481b5244a161436e838f30c202c45a784b90236087c203c1571475087e10f8534871f2aac564815b0dfe12e4c23437f8d7e003c97293b705b6192491286f50dde1b741bf8acf157e176c1c785472a622b221bfc37f0d7e003c97281b516860b6c0ad833b1686058452b83271f1d0dfe16d9225036a0dfc5ab93b70bb6003c32486f50dde1b741c785472a622d3a1c7d36d246d0dfe9db986505b71bcc0da8b5b05122b4c1a292250e02086c16d800f276e1b7435f92e5174e19dc058919d17ce4db42a38bc905d312e4ba942db8de6003c16d86bf05d2497c5d342e98de606d45ad8ad317aa451453942db8de62f540da8b5b136a26e40079225276e161436e8ad3034a2e9c2a5837f179106961a5815b07ee0ba40d287ed106a0b6a0d2c1a5016219dc1a5821b0b0a461440a976b27b2099c9e2864303e6120cad5437f897213fc9e742e982b60fdc89f87ab239643ec16dc5350d764aa210fc8390f5e066a0dad851001f133c56a9225276e133c3798bf505b606d45c78a75001e087c7f8888d10964e740e18885225248bc36186b52e1a2d745f4832f0cf210a210fc321064e2d7413d821f2e35003e26786f317ea4edc007822196e22192007c4cf14ea1bcc5fa800f064e2d7456a9703044a06d45c7866106422fbc9db864905b61a34134824b043f070cc0d400f899e4edc16d86f317ea3fc4446884b273a070c32486dd0b2a2214894888b1092216c5f78a75036a2e3c4e089bd244a161436187010e4241340078b5d065e2b54b81838f2f461a32007c8490e021c84174815905120c1c43686190442087c25e837f001d0e3e5f797030d6a1a345ae833b230646c20dac4cf0de62fd436e81b52f3221e20dac4cf081e22148fc81b525d22f2a0dad3b7099e1bcc5fa9225036a2fa4b428ad4836b06d41c784cf080e0b6c91286dd0f821c0439082e108f62b52240c2892d9111ee2678ba9138626fc16d86f50dde1b1c058835108f60d6c19797211cfe3a3c25384a90a1617bc1bc81ab010511ee84a92f91ce1101e1c7840505b6133c91286f30dba11e42038ba90f822fa437e871f09f61514c384407899e13141c78559138226f416d92250dba11ec24084070e024892207c4cf0de62fd436e9302880f1c7c390813b05ce1e121c7d3b7099e1bcc5fa864905b61b74981888d109616541c78407081d140637f92ac881f4c0c44291f9244648b4c2b8b5c871f4edc36e84cf0de62fd4981888d101e192420786f305b606d4202838f0a86417c86e869b219d0e3e04f922505b64edc36e84cf0de62fd4981888d10961efc0e1826930b506d69db84cf0de62fd432482db244a1b745f781b517ae4c0c243888d1096203c42d87bf0d225d8c0e18269013e616a0dad3b7099e1bcc5fa8bef270222344458849036a5c0c56a41b5899e4edc91286f317ea192442d96eb17520b6c36e884b0b2a0e3c3df922f138226f42c282990d1a1a2c06881f9080e18840da87b70f72201c3c08501179659143e0975d17d1140637f85010e3d5bae33496eaaf331dd498147c1a44a1c043e057558cf25592a8bc3e3077d511637e86710b6906d60fc81b5038d1d2e29e90da8b8b0fdc33b874a85b7133c9db92252a2e0b6c2e29445245a133c0a997490d432d740ac8a748b8b17445f442dbaf32194c9db92250ba2173426786f50d7e2fa433c85c50f060b6c25086a12fbe2ea41fc9754afbf0fdc9db84cf2a2e4e0444291f90a66055c53a42db85b65e669db92250bb6133c5f7442984f610a48d842dba76e545c91285d10b9a133c35f8be917ae19e42e283a32702222c442881f23f251445e5941b17520fdc29981532e922d7416d8a74a33346148cc57558d861b0431f822f0869545e26786f317e949ee99c927aa88b133c1848b8e97331bfc25c82892ea50c26a8b8b99276e2cec9c0815b110a47e489485312446511435d861f0611545e3798b8c97331bccbaa86bf099e2e6433f951717315d56baa84cf171d5d569db86c706b24e0444291f9288a054cc2954458a6214cc25c83f71702591c5bf536583464d9251ac6fb288a28d2b84c1b316a15bae2ed9754a6bf19f4236504d8bc207ec9ce47c18a8a4d7a267d22503664894b7593b70f8241342678b56a09b5f7c8dd4b718eea4e02267c7c12dd6133c5a8904d064248949db86490df61b7432a827b30d64a4c0d68b432a3a2aac05c889b0162212c746856f16e1413682693b6add71bcc91287c103662d6a3e0d7090de6489437d8ad3282e226c91793b706ae1f0444b91cb10b6212c33a832f2e920894b7586792f315bae91286fb276e1bd437786f30dba2fb4c2486430d1a5c542cb826905c2070c12482bd2dd658babccc6c32e9219540a9916507e214cab85c6670cea2b3a267d2252e121bec3798ad306ae5c2c0a984cf30ea5a32267c6bf0de6489437d970915a647a444c881f113648bc9db87c1174e133cb82970a899f1a04ab297990746133ab85d7492e1561d60d18a72899f2f249e084ff099d617e84d818b1d0d5c2e912921d112e1dd40d993b70de64e045ad5225b0be4894b84d3b72e124e02826c6490dba5c2a182c34b060940ae8268e5f04b640aac39c16128c20894127586b8dea1bbc36286c30d821afc32a827b28120de415782ef05e261acb57926d094e1a7cbb48606b0e315042bc52278692) (ReplayFast.packedGroup 6 0x77e4c495872e46085cabd920d2a860bccad08ce30b12162c997934307da0f1c56e85590e5a1c6c2c781e90b9a18dc36b86250d860d8c1b78369062e43cc4ec81df19fe33f467c8cdb19ea330467980470272033c16981f115ea0d145be42d3ada22c020f8c32506522dbc0e28d0083bf1b0c31290f30b12162c1698c0f18322c9c0ef86450dce07c2169c6c30c4a43cc16986e90dca2cda169c6430d86189487982d303be07c2169c6d70c6e0c5c2c58c23165e2d541928d2f068a2baa0f8c0450d86189487985590cca07843858af505a616d46a28d4719ca332c4288139019e1dd4680828b03e10b4e0f086d70c6e0c5c1698ab9064a2a9a169c0451a5e0b4c69949d98d86189487985890b1630745078c13166a2fec6148b770dd20c943248cf31a62077c6994989aa861cb431286c3298e2d9c4c482f905025dec60349898d9618b431a86d50b16012c024804f140a11c427a8989243e2762a63d5430bfa2b74396858b0b1e085c0f4862d0c4a1a8c94996eb298e162c0258a05122256a40f089d919fe323c2648cf8a98f550c2fe8add0c5a189435184a9137e44da5b3c5890b160fb4add4addaa861cb42c5858f042e07a42c4975d05e60be456e97a707da4cbc5b39599298e34faaccc90f2b31531e2c4858b07da4cbc34d8d1784b2345a603d0f3298d2d9e2c5858f042e07a46824add8dae162c6038add03c233d41a2918d16cd5d76aa186370c4a0bcc1b1835d2b42092a364c2170d9616242c586c3265e1b24bae57a7aa860bccad0872d0c6e1894ac9836b06de092aaccc9112b32552aaa1c58b0b12180410b95430c5a5ca267bccf72f4705d40b58c6aaf330854429577b8c5a18941b486a2a48b18b43129244aec718dc312827b04955d7631686250d4549ee93d87209917096c0cc4c539916314c0c38ca8a53b082c0f44cf7a53a31b266ec1fb03fe3372664c6cb0d861cca270c58b0b1a13841e04cbf99b6164c67b4277999232fa0f3c27703cd5cdeb9b8c189a6b16242c58d34aeaf00d40fd8d00a7cb19ac3328aea9a6b2c9c2e78b2e9a6734cc69a8559198e033c09c87451052222c26393e4ae6b33b469582a319115cc610581e6ae4716242c5970380f601e430256eb8b161634a8b56c98b165b242ed85cf18415b262c4858b2e6a305ab46c6891a2d529600394a4ad0b162c2c486010d961b0c1bc967b8e660fbc96b51bd81ea46f2b22c6cb0b12162c361860104161cccb20c3ef0c09402615082a3201158d69c695ab87d612caaa1c3ed10a554f631586330d3d4af6007979d257954ae2a3876ca9db0fac936852aa4870fac92154459fce43542ad90ce87070fa41c15423a8461d12a1ac5fd0bfe020a9f8cfe702ea05ac782946b1f514f8e3119640a7a71b7ca9550c7a1a2431c21f8e8ca42319f4027804907f248429dcc67330694ede2e78b54a76719fc38a9768a5874b0c7f652f787c20fac23647c186521f02974c32927b61f5415652b7807a58d2956c02907794936025804f09f148de95b8736a45b1b3cb98522b83ca2d52912c66129d9477e1ab968ca2e702b432a808e889b0f7c8b984af089a18fa8dbc04f2cf546761469852a327109431f5183a42e5c8c13351478512451a8a5c153223d44960ab9570a09b03ec0af47dd8fba477a354c6750d513b4e19c87529ba70d1c9e94b9987ee607497b844a96e305d46e9422b816a4cec1154abf830639b24e0c3df078126e614386e72285224e08d924c8ddf1c24377486d8e165f3a209c5852f4d0c1610d8304881b104c308840c90a7162c2c486068d53224c35486af10a51aa63ad86a9112520de1a496e88f8319143a247bf8c9646da3dbc6452de91eae10b82fa8f13003c8f5918104120afa37acf3d030e3992379d1f921c214cc29886170d661d6a377c66f23251a46381953c8b8b0444ad294348b2b19ec3c445018c9a0a2a267c66122c512f68ea93b289070cd4ba4828d1da65d2c9f84407811a00b216dc6bb0d660d3489292a88597003c146979d2a85088611283352295087e72d8f35030e3f120dac04503e1003e0078221276e0b6c0da838f16ad003e10f93b705b619240da800f244a161436e86bf1dee47f41a1870105962d44565828930c25d4c5ce84b921e22efa165d381110a47e489482cb0906152c25e83f70a66056c20344bda7c62d0a165c88b1092207c38084ff0972481439182cb2771120e9f18b4e88f70c9c8a144298ba222221c7d381110a44a48fc93e28613056c91586bb0a61088616d9225043e4edc32481b50b0a1bcc36e822106122d445ce8acb043619ac1c78b8327020fd441b438f87f219ac2ed864927022234425885b0cc260c4a7143098dba4edc91281b505b6087c11085db0c92003c1848b432a5a43c45a743098dba4edc91281b505b6087c11085db0c92003c2149381111a222c442884b245e216c42491f929c614041c7868b090e2aec1848b872c2a5112214c6dd0de64edc91281b505b6087c11085db0c921614330853d27022234442884b10b647e4a71838d071e1a2c23c843107e20fe4310821b157d0e3e30b92228443176c324838f04425d5a207c6612ef50e3e324858516a22b2c2e28a6886ff12e40ad8534843f06d400792250dba1afc972837f1dee540c1a1821f16862afc5cc8b9a843f0fdc00786bf06fe3bdc1a19503276e))))) (q (q (q (ReplayFast.packedGroup 6 0x357c3c18d469abf080c6578175018e350c02385890b1a0e84693c4051a4d34866578d431ad630a4ae38ce72b7e05d46af8559018e00c468e8ce3007e156c690871d040656b4adc8d45008e1e040318799105a18b431a94750a1a3264262804b237a11c42a755b99a36350aad6ccaf02ea350c6b58c29018e57ecad68d1b1a8956b604480310b121634a42878d29ca0292673ccaf018e00c468e8d431ad630a42c4858d2b360e843c1807f080a51acafd808902d602943c68ce7290a351c2ad8d4499cf339c10195f8ab331294b914c5f842e4832270c0a52d02022462f84e1196930de61b95cb1875339e10181fd1a42572c673559194ce29b41d48a56ab1b32dc0b48c82ab0f32dc0b68d36aa87011c1e68d00aa3304e40958c9a99f3011c0228cf89a3b04e409b8d229947033cafa4b2b9ac2328c6a64ae599e22b9468e4b298b12163c9d381d6964b162c5928b2b0fce176c59454e5880a0e82a63c5691ae15126b468d74a76f59a41264b2b8b162cac5924c2198422f4a96bc69d2b6d496e3128637049d1f2e0f9825b0f954916afb88aca43f2c9c4e54c938ade324a71ec5890b1638f27d8c3cd2d7138f634d92d69a9735742648c9c9a6716242c695d09a63569c5f58d2f9aea5a346ad4d1b8b121e0a68bc62d0b1218942c586012f321a8a657ccaf1ae1342e6ab843f1a952dce09f8b7299eb012c07a8406998b038c660c14d035d32be6a18cd72b3601ec03f96111ad5325606d81ae992705149784c7781de566c03f810c98df1b2c36a8c598096013c27a4c51809238f2611c4270a852d865aa8b6107522d2a610c5890b1656b25b7c427260e14fa270c04909c127062c5858d1381101e2c7858d0072101a57ac33b2b412bbe36b86c3046e0b04af141e78c5a18940f397310d3d2bae36586c32c8a1cc23f3c5d10b9e2faa0efc7e70302060c628413d83be34ac09e82cd19e92b9616a8c9295bb08441254a278d9616242c586c32cf61cc2502c58b0b1e081c0f44911984633123f3cc8d031a3152270c03b0b1e163404980ef005911ee0ad93be827b4c1c09e832108f616245728af50dca192419d8331154e2ae451387e72de104f623d8aeb122204f436b8637063a077c68d84e105ca1b2c2c5858f0d8607b4579873319e6521c56e44e183be2a9c36b8d1b0b161b0c15f82c100122dba09ec1df0dae1b0c2708c95027a2cc4160413d827a2a9a270c1df1a36162c2c782d109c104f62c5858f027a13860f68cf2827b077c68d82e5053216242c782d1192a138408e807d027a075c63744e18532077c68d86cb0b12163c36180ed01ea31bc65795a103ae34e404085b31a62138439a815b16f52446488847b140a2bba5becc2106520c8c5be4c2195360c945234aef95ea2a9c1948a26922311ec48886c303be1b5c15f81c30c6e4c1c0e88aef18ee0c7457a8ab9064e289a577d3070b12162c134827b15ca2bd45778d330c924f946104c23ab1a3302610d4e527392bae2c5847b15d52dbe5988d1695bb0b4464a4a058c4a572223dc58b0b1e07b46828add08f60784198858b140a077c31b86d70c4a1b0c8798379063a308caab8a8f16de342c12d8c5896df077c36b858b0d860ca459782bf03a231da56ec47b03be1b2c31b86d70b161b0c67a8a0503c22dbc1af8367063a2a3c6978add18421cc413d96849a5f346c66281772bd255f463a4add8b162a3c36b8637063a077c36182d105ca2cbc9cb8b312afa32546468179186111ee23d858b0b1e07b456e8d049a2f32541688cf296df1b5c8c6447b96de0a242c5858908f60c84a8c87ed246648bc44881e5181e4c1c697447b83be0bf423d97f099cb1b94672447b8d861b2c0ef847b0e621ccc1f7858b0b1209ec96b447b8b1633d4610858903c2303c370821b051218943618d1721e6308c324847b151d345e2c58cf51842078414483212a3248cc4488d169a5f3fc46114d178642162c2c48c0f0dc24c1c7d88c2299eb162c2c781ed1a093396324847a96df1b2c36181df0b9a1cc46978ce495bb2d540f08ab883bf077c6ba8d1703be18b431b862515ba2dba60ec2f32b5e092a56eccf515ba345c17086370dae162c1348363062e09ec60e8b771a6b1c2c33883452e4933d656e8d1719ea053c0ef862d0dae18943618d350426487c179979d19ca1a7414083eb1222020a90fc21319ea053c17d8aef0d86189468b90f319ea077c316869d050201941f58911226d34d63128d1703be18b431b8b6f8b12163c34f8ce505ee0bccaff4addad920bcc69a858f0b120bdc0eb86c30c4a345c8798add0c6e1b5c2c581f106c60c5c90f8325276e2dba90fcd3b1a2f077c6ba8b6706ba0da40ef92451a66341468b8d3e9a6716242c58aeb15de173c5724cf583be1b2c361872f1a6633d2610cc2103c22bca699c1df1a5f1894316925a99eb33946ba4c199832332a672d6c90b12162c5f598171839338e67183db07b2354a671d4491ac130a62c4858d2b21306666085b319a92c9e5938d74980f1924372969127012d9e2c5858f2ad52c9e68285b31a9d281650281e112212b762c4858b2e6d283e15a9588931335d46a1859319d9077e10b81df06ba550c396898915ba0dac17995872e4655ec90686d7231a044c2ac871b02c2358c6a18cd713b33224adc8cba83bf077caa182f32b4207c631b86250495) (ReplayFast.packedGroup 6 0x4e3a5fbc03b007a4a1239cc7391fc92f0e6c68eb102d63a82594c1371db92c364a9839312bd195e49d82e514290e4e3788656801b164c006839295cb096c1374a77a87e003c15c49c191322124172872292230a8c77540a185ca514a02dd0ad087e429a02bcc2d00b630dc61680bd19822444050805b0d961b0c61489c11a92352c02b83a10e6a2f0c6b44057985a015c05080bd0c4a18dc12586d70d86274c1608b2880af016c61489c11222015c11e8d131a92030c6a58c612c6e10140009615087a516a488d30700b6308c02b40a1985a016c61b80bd2c9d016e616805701422b9453b89110daa18dc36b805b01fe0d941b5831702c12b96000838d0c6a189421896371aaa03146304a7794ee4c1c2a04a77814230b402b86cb0c5a1b5436b86c314ee08e41618ae50a6e15cc2b4873309e61da409e836d2bee2c3458a936b162d2b9653b8c2d0a7a1894361836d21e529de02b80bd2bd609da050cc2d0dae1b0c05095b52a26015c61680a114ee02f401093070c4a18d4000838d015a10c4365862d0b12162c36182390a7a15cc2b498110e661804ad38beb2892355a53bc1450dae1b0c02d810f04ee08e41b682be814330b402b80a100b624461b78277abbe315c0628d0e8143572c6168057017a18dc010836b06de225202dc0390b1e16346284057989a032402b8c3100b630a44e082771a1a32440648d1109920eac66180bd13a6032405f8c57017a00046398a6702de02846559615087a4c3a13bc05b186230a44e08c4d017e0eac05e8001071a16242c583a1122228141b78c8d18aa333c66a8c19199613245fb82772676572c67b8a7692230eac502891115ca32941688d0495cb28141b38ae498531b2c36a8c2909e9016e02d8c4c9863015c05e8cc1185b0eac66b4057989a0eac02b805b0aee15c4668405b8196356a02bcc4d01961b2c36a805709ea13cc2a284e11ab5015e62683ab185a30c402d8057191a15d464e405b999e15d46ae40578ab203241d5805700b6000461b8cc319960e84502837d099230641d688071046142261bc5751ad530c662680cb075633346aa85691aad30b662680bf0196162c2c689c1078a31742338d5698530f7cad449d3828a06ba3d9c1452c210eae1d580c7018230b4aea96e518910eae06083ab18cd13862c5858d2d310eae04580bd01690e861f68e3c82130df41d540019a865b7c000405982121e64b1c40019a8616242c6965d09c2000402c8d6103ee2d9c67f4059800213844e9805880bb33bc11c8cea80b300041d081f70f6613846a18d6b185232bc02e8cfd0ab6016202ecb6709c1016602e805916ce31c461c8ceb2b5e0a64b3243a18f66000402e805909c2350c6b58c29195e571c64383a12b5e0a641598d3902ee30c4b318c4a9863138400089d3874208e45b38cee8f67000427095cb07432d9c675400189c232bc00083a1028e51ac65a81811662326a1d0c0012b72351c4e98caf1a8635ac6148d53019e35842c4858d2bde320401994850f660e842158c651885274e6a18d6b185232bc0ce95928003350c6b58c29195e30c4657800109c2350c6b58c2919c656e461d81390b1216344e980330f021e2c3cc83a11a8635ac6148caf0ab610142158c4102ea529405249d3995e00042ad84e11a8635ac6148ce32b7230ec09c82e10b121634adf95d1028e0e846918c37188210143c0878b187d00066a185890b1a53946a18d6b185232bc6188d6b1a8630a467184e113a656e40008c3b195e04e41708c7518ee30dc626878100c61e2c40d8c3f189e31f4ba58cb0989f30a4627814728d632ea627c43d18fe31ac246843f0d12313c90c8c7298ef34cc6a14c759ad6350c6148ce309c256e461d8caf027216242c6803324b21ecc63295d11899319665781750351000661d8caf02720b846a18c29007e16242c6959b074201b403f842b2baa30dc3c080630f16206c2448d45188230fc6918cb302ea0294b40800118ba13248de8c98987f05acb244c37806600d40188c37185d30ee5b38cf8986302f465195d5011659524e9cd430b121e0c6578d431ad630a46ac80cf2b8e04e467185890b1a353402389d3189600c463a878100c61e2c40d959b074201ec20280a52d0212240428c65087a02da4e9cd431a6635aa270cd431ad616242c68c7709c2274cae88c4a93a7350c6b58c7709c21b2c3618735195e34746148ce30b1216341d08783085630fc6218c411876011c38e855b019e274c5988c2f0066492a4e9cc3f008e310c36586d509ea30c426489d3105131de31b86250b16163c63b8201040607f40fb8d0919be33c411b95c498ef07bc2c5858f1a5207d40f48d0289c3339c6578d1d1a8635ac6148ce309c231d465780c70062350c2c487832cee353263accaf1a8605d40b58c8718ee32e2270ccaf1a86138468d817502d631d463b8cac9a37350c6b58c2909c2339c65780c7006234746718d1b2cee347a270cce7195e031c0188d1d1a8635ac6148ce30b1216346908d5f1902566c1d0878300fe10146a3946b290a32d43c6816b09c1357e65780c70062350c2c4871d0f06492c0238c97166231f2691cc7f28d632ca690cce7195e031c01886cb0d861cd468e8d431ad630a467181751a36348438e88d51a0134866af8d4699cf32bc68e8d431ad630a467185892b8e339cadf8d211a46)) (q (ReplayFast.packedGroup 6 0x2fac4648a09120e059c21e88e500e201bc008801500e602d48c082fb050a0b94380891f06b2256419293c32f9e1fac9528c9a923f394c12d902090cf233c1a8890687e31a0c1f883432e1d0fc6341970f119e2324504891f11c9059e47288cf02ce0fc41a18867123f0d644ac8bfb064a11ea433c16711ca1b9c1f8861b0c8a195e1a196f50dce0d64878894b050a1c3425c97c28c370d0c1ac90f111d223e438684b90c35185e9aa81552b290fc6341952f007a00fc1f886bf0e1e01d446780730e2a18242d6964702ce31044c988e50dce233c3a1888523f2185c5f589cf13d6219ca96461791ca1b9c30b95b32369185e30b866b241623e21f8c683002201bc05a964702ce26340388013024201cc00a918111ca1b9c25c83f1119e247c48343f1802e01d432294d7111a221442d91f90a5e0fc430b91b50d1e173423c961d08e1059e34188c902ce246cb8786569237232448688e506860d6432b895f050a1c3c10d90f113ae12e4885870d02365d4ca7987ea82cf23244678a091192243403880131236152c4eb812102ce247e1a8980c82cf2324009801106b2257c0b394f492372324486866b0d061dbc1a1835912be24549b68a02922b1c2cb9248e5926e2494498891f11ca019449e891b0d061dac1ac84b9275a245248dc01100de02d449488cf126a239403a891a926f24c449488cf126a2394032893d00de004403a90f1016a246e259968b123524c648f88e500ca24f40378011002a01cc97280b712360e4c0f4893101620784724491f919e24d44728065127a005403980750e2a1c3c0f48931126e182496048d38e1e4b9403a801707260efc03880130a8e1454aa34393802a005c03a8392919f233c65a833111a523ce27f907091a7234c48f8cb5064223cc485895b13e21ad49318cac91e70a141728701007a00fc4cd894711e6193c65885ab068a268c2e693f291a7247c3748591196a0c844648065007200f40398075050a234c487890d11d2192432a827b24f20934303821924760d0c8a1491180ca243c2e685d10b8e240a469c91f196a0c844648065122228644698a1492232324032891114362584496c6492f49244638082e51192005433d88d312be1ad41a297cf0fda280c40a87152aca4db4b9483a308f2114c4c386772fa9234e324867b0dd2164401c8015007a01cc03a86552e5209ec23c9279049a181c10c8715247655949b6834308a61d144dc888d30de250a467ccb311930cfc88388c9067e00ec01e88cf057a247a467d72b00e201cc17d48c9867e01c401e8073053260cc46488cf20160a8c17d9068919f60cc14c8c98919360cc14c833f00e200ec039893b1dd922964338c4a80b7016c73948678bb617444fe43938cfe1c549b68547077a5592130c9bf00cb32bcc198867197224dc19f865f2bce08944ad80650646234a032c8f3195e60cc433833f0cbe579c112895b069a0e4c4f8806517d6190c3198219281209a465c89370cea21a487a86f90e061fb41308a0090cf32bc43383330cbe332a433ccaf1972229443382691361229637d806511e6256449a88690646233a433ccaf07261bec65c88f3114a0cfc4338b0d125a21a419188c890cf01cc0328075195e0e4c38d860b0df623cc33a803b0dc2190c2ed91ff0d1a54241a68867122a2014488859699735cac657c8a5136d32760079114993301c4039893b99320bec49d4c99807600f414f82a11d8d24ee01d803d200a0a947704869850e5162032c039007a21ac452833f0caa21a40328a1490d3229401c803d127621a44af493b8df60c8447988a528b20a1c19d893a93630cfca044911853e244245ec3250d51229645e88a5007200f411283312ac122964d88353117a328c48f86e72f8e22924d8c9b1114922f64798947114a1914354832711791aa61a686a8936323b438391c892cf0cc412448a5935232e401c803d114a0c8443548a5993226c433a88a512ce1934b6c4c998dce247a4d8c8a512ce239437386550c9a00e401e886904f64aac474824d050e478a452c65512ce193401c803d13620d34472832529aa09ec442824d23f244a410c913d114926c601c803d06a621a44744967993226a44b389b1007200f4479834d10d2251a4d8c655007a00fc4d8864911e6266c2d58c9d0b9a268c9fb91e0936300e401f96211362473c48d49b18dce26c49c18cae93631d0437d89b099970894af349b18caa01944d84cb9867632d2354c21b0d5132d601c803d10d532ce32a80649963193c64e4caf807200fca12875b11da19ccb1088ee995b00f401f864f0b5632742e681e51401328e01d803d001e0cbc88a4c9d807a00fcbe84c9b802a260c4e7979b13f932665fb800f007600e401e8c9903660cec88a886b12b1326601c803d17d60cec4354c9190be32063e494d698ff14f42194c7d8cce0d54b6d4c7780764a0a635c6ed18d531d689490e1069e1d72638c00f26cd31ae01e803f0cb216ba633c6670d19306601e803f183131960b581691b31317687093b898af12dc9b44c55807200fc6f890b90812434a628c6b310bd313e44290e12375312e2e989e498931b7c15282a324f5310e2c292689883190432486452eee27aa61fceb71b6e05bc7b64309a446187c1844c398c9a4c8261bc18d1e4130c62b28768985b3da47148f18984755d42984c198dda) (q (ReplayFast.packedGroup 6 0x5884aac95ea8c3700449018855042a124433e83f9250e11b4b5180d707c6455c36186d50d96214c28d928f09e5185e07a951f2675118e23584630c7d17be0b8927c8587003c16145ad89ba4ef22d5c141023a048c27694b88b2748fc23596a08a6b17bc8c34445802244da221c0112c8510e68fa8528872b0df41e4839487e300c405f877e877f0ea4a28439380f601e430442838b6a204c2214261829229da12ac25d04b640c20b3ce4d1c8a096473541639dda05d46ec4075801e0cd415f4073826a033c2ad81772add01c60078291058901be243847f168901963f7923323aa224429a86110e91016e32f803d8492093c01dc1b903ad00e6008808302c60854398402f8022039489981630e61005e32785f52d7d004e008804b1a0d004600880130506003c19d979c8027016c00b803b0dca19240328013121e0d1410d9143064e2382009c01300de0c84008800f2f3a1b3c01c803d005e0d8c3b580158c4618cc128401380b600ec00b8ff1110a44a4009888b109201bc1708073002a460437286b50e022444390401380261ad4485405b80b6251a037c011007a31da01fcb552a9e079201dc05b002200fc01d939112a500ee008806500e201bc01d8039002a00f401f807300ea059c9c889fb067600bc8c082bd10d609a41a282e105e65c444f585c70cd624544f24167802200fc9c8890080b7328c0084017802e00be0178010802f0044464803f2722005c13d8a08802f004400b8269005f0ceca044017919227d4343807300ea004c30588c9121a19ac0328a1b002200540398ca312be460410d83450b8e1f64501401397ee004602d826111ca232401d803d04aa004c91d839302ce005c008890d11da240c322802f12161bf47848c492029059e01e803f0b5a5bfc2d54011872600540398261002648ec0f4816700210e4e13080132476233c0398075088a18120b3d0a304be411200bc261002648ec12a805b119e229400b802f1402173c4f8402f802609840b388cf0871005e4b685cf12d50046009801100de059c05b8e6f002a01cc1308013247607a4008806f02ce02dc472803b007a391c71b8dfb04b20a941518e4f1cc60da472c4013919226dc009807300e2098400b82fb06b200440378167016e2394017894326a6256a017c2550c8a004cbd288e4802701cc0388261002e0bec4728285002604741ac834304aa00440378167016e2324486890b29c223a432282e5064a4d5472d818d1e69005e472828504c201c4009811d06b20d0c12a801100de059c05b88cf119201d400b84b3005e243447788fd11d21b9c3228485064a3d449aa818d1cfd00be130835904aa016c47288c9005e25cc4338940805f059c00b88e5050a09841ac834304aa23240178c6b072622844c389e312be06944fa439382ce239437386450726250c977894e87271b9c1f8401784c201c4009811d06b209540b3839311a6164c0b38075002e0efc02d88cf00e623bc476890311f231ac1d4811b120218147a5459382ce01d400b83bf134600440378167016e23242c9898713ae02c41d4811b1c0d164e4728867128d10e60378039007e01d4765970f0c4618c421d84390ace12ca1f8c3252fc9095646789a880b7059c02d88cf13060954243897904c20e4c1f88167119e09841c98445807a00fc03980751832196c30485aa87e3059c02d897f119e260c0378075080a12bc039860512fa173c62a42559192059c02d89870c9a239437388cf11de01bc03a8405095e098400880b7002a01cc12a826928120c841988943050e086c8a1834304ba096491d83f084ab016c0b388c9130e239412a88650eea095a12ac05b02ce23bc46789830cd623244c3864d0d1d016e467805b120e11fc33488c9121a19341f9806f00ea059c20284af04c2239400a803d00e6111412b888d102a216c221868b0746173412a977903d2240c2d98ff2888b00fc85842578c9a534212ac03d007e17342c9976480b7098447288cf1192095450486e704ae11f44ef8445068602c402d854725fa273a02dc06f00ea233c0b38405095e098400880b70072005c01f94a1077e016c2048d80888b095446782571192282432688e52dea25640588261002201bc0b380b706b200e401f8e67081235f212bc8cf00de01d40b38405095e004405b968884ab01bc03a88cf02ce10142578011016e00f423f825504ae02c471a425780763bf447282a320de23941529083119200e41b588db1bce05d47ee42558c8e2394373874308fe191c33b83f300de01d44678167080a12bc1308011016e0054039888d110a205442d868f0d16173412b844518b60e8c42e977904aa0fc60f48e4284af11fc323801500e6095c12d885d230233ea174c63d0869059e130816711ca232448682e912161b9c341861b2e1d059e17483f102ce09a434188e5119201c403780390026004401e86170cae257c50a94fb2e1e09244f1891b11b605740ad81af06ba068c7b246578c8a23cc34186572e1d23ce32286172f4a256a174c2e902ce09a430bc039007a259a174c8e50dc6232430b890d12be0a1c1a590f113ae1bfc174461787e2191447286e30e3601c4037807300ea0bec14288f311d20c941a3861691e7191417280150dc61c6c03880752e8a5e944aa87152f364b944a5852911e6253a433c6452f490fc643388cf07e2) (ReplayFast.packedGroup 6 0x107c206417f806200cc0bf87a30f5244a4448940d21cd078e1908031006a00cc46c895d12720a1c0ac817f0f4a1f4c5fd82ac802f0cecc19864f03c614fc00b43b58dce31220f1c9e1124e25343ea88c4802f2684c19864f002e0c841da859b03c616642448a06876b268401b8001006200cc376865b1022104488985a90012090c6e28c471b2a37ac2d989411bc658948eb83b1076a588a208c035082120464d08031006a1034208c41104864042208c031006a00dc6df85a51bc1103632d86ed222616a48be80090486378c6e285b31bd5005e19089a1006209ec32a840d0b361f3400b85f52c7a0024121867d1b8a37ac8be85b31bc5103601880370c96166442688051022222c20684111fe211e4bc989848b37231c40c89508b331664325859b127120664f9892b0fab1b9c28087d51891193e01a803312e222cc48b8bf7127d078e0f194f9006200dc60c45f78e2614549584599806a00dc3248ae4891335447f842ab8e1e1cca0f1c6430b31015608d91d32269014662089b5135e301c028805503c626f44d08037000200cc39e94fb0e1e2664376872f0e62147428a82f327520f0c32782ab11ee0d440f0881906b23b22155c03312ea23c41d481e11d99078e02a89a10b9a078c4fb94fb12f60aac47f93d512a624ac1ac886712a1078e4de85f90dda19144d08037000253ec0f183c30bee25d438786ed0b9a228c98b873305c222044ac83510911228e2e6872d0ada228c1ac833106e5228e2c3888112b261844a4488192b223da2fbc70f29f61cf437685cd0c8a17dc440898b075225d2440c0370002098401a803700663b0c2d28ef49033248c43389488c9f03ccb9c45f79d960d641a1870f29f64c5c39982e106ca160497c864f0bee11a448c464f8066238c47386e7050a0c94a1145f7816212241d48e768913248c234c28527e9078e38794fb0e7a17da02ac9a1006e000402a873d29f61c3c0f185cd08d21bb42fc85f5091217de28a85472f0e4a3cc144489a9f626044d08959139911a64bd89e92a060aae4ac89c683c7266438794fb13421bb439787310a3e147428a93bd05ee4ea41e181e30f9a193c33d88fd0d39078e4c089051e56273202ac9f711462d145054051855601444ba40538dda17d4bf685f713ae147c5864051935e268460382ab133211a4381805109f614544d3885f1132207c9e3898a80a311a438189a710be226c44b885b23961dd444086450ab201440298055006a00dc45d85cd03c6122440c92670a2242d42d2900e91771cdc179891d0dce22ea234c5f508d10aae6038999134226bc15586ef11e11f4617087368ddf0d4c37742ab9316145438993d525621bb439982e10556486c64086e712390aae01a803312661b9c14282ab23a21f42603cc07188226d24a2c70903c25cb245dc74511760c9c1458945123a5d249ea81531ece262a182c3270609301e01a8037180d312e2509836989300d401983252f6d3106c1989ae8b3300d401b85cf0b313066243840c8b3700d401b86e90b352fee35786ad006200cc0ac817f2b461e8a5fbc6e7050e4ba2208c031006e10425a2c27b002e17d40e986a513be2824586c2f90e6d2b96372859a8023004492146c980221b2253bc01129d9286e0089434943300448db45a78022169a353c0110d4d285600891e4877300441dc449d802212720e6c01103992826008926c9407004492a4a0180225aa24fec011226527ee008954a93eb0044a6e49f1802243b24f5c01122a52796008921493c7004477748fb802223ea4efc0112299275e0089240939f00448e349bf8022455a016c0110059020e008808293731cfc0b049b78cea259a4d1c00f06c20d9c1b289a3221e253c15e86cf0522500c398814d042217f432a89b72c5205724dbc01100ce036c7e194dc934703bc4d1815e8ddf078437749b183e607fc71d49a9806209ca4d1c36706c2023432a80ef28be093a4cdc353244d264e04d8402931b1cf4bcf46ef8dde4704bbf498783d64ea4105873693075804879497fa5ba064c0c58f2292fb0d1c8a3497982ee414221cc14d087100360fe800c92e7011c7d8496d851a4af24b5c6d9245906d601a81b492cf1c14b6749318e1a24c24b0c6d304c1257e09f81ae92b704fcb0847c18dce1f0216dc67505b52566337932890171b7c405486d868a21b2480c6e11201040e09481028bdf03ac2f741098792042203ac28d00e9255606b80b492a71c5ca95494f801e4e5a4a5c00f248d0afe00782be858b003c16242c1801e0b0237bc00f0ded251e0218f5e9287003ca384941828e052439b493d84f60cc4b8d493b86965d4a49bc09902bd24d63299538926312e4993492980565cca492c6e32ded247e38592309237003cb8f4915898a520a488d59b22c1243e38c9524921b0d5c8f7490b8dce5b52483c64f1c2d240e37094de92031becb8a48fd894e51f247cc00f2a1d23ce00883ef042a4982081c0e9020523be077921291db003cb0748e99fd642840c58e8c91cb1dd487d828729aa184c18048e1864e4e62182c1550609236e7ad8e89030e3f9a469cf5b031a3a22467c1831c1923260c08f5a888346ec22094e2914b062c0c98f1a914307cc9928ae490bb1afc36284f49027062c0c48e0e8fb33a349468f5e8caf480c42a84910ca60fe433e858d0b160004b2d838d08e2)))) (q (q (ReplayFast.packedGroup 6 0x16349444de19f7a1a247f24dbf808636fa6eec68308e611bc1ff83c09abb033c1ec8d008f2b00dc0678794985b03346ae49f3985a27cc70981931e15351e6a38d5c9baf06040c48f989a8f03446a34dcb813200b26e2c58f0db5352e0fd82031ff51e561e88d0087e30a846a540b387e21e540594dbf808a01047014db78cd646626d9ce511efe06347974db19f7e39440c38f2e9b5f3efc0c08f2e9b1f25fc7388fd7030e3d123f1c2030fc52ca65728b28980330045e94d8d8eda1dac31185929b0f1e743c7965e989327cc624818b031237fa6c0c76b0aa135fe6bf90d3079e42fa6bfc3d9079643226bdcd7b018e033c6e54d7b9b5e032c7dd4d579aae389c05f8dae9aef35ec6bf80cb018a35da6bfcdb5017e38aa6bdc0c7019e03046bf4d699ee638c40c68f229acb39fc0c38f509abf012406980829abb5134a258e4a9803174c6004059826201626abc0c7018235ea6a8c12d1d3135367d08fdd03023d420e6c73d0cfe02640e64d11826234426a5c13329620bb26a3c0c31c55350e1e590c087bb013c1ee80829a670bf41954d23830e3c3a690c0411c0d347e06180c91aed34767b081871d1d346e0c38f5c9a2b061c74b4d11826a04a478e4d0f825604e474947e387b61f8a686c25904ba37ca683c4eb024933f6329982099f7196c376911299df00dc9a24ce78992272a671c14d2c991da6177876899971cf42a8479387a20df43c94cb98c4a18d421a4cb5996a32e410081f3204932e665a901703ee412265ac1f5040607fc80d4cb3a04e07cc8254cb1836e45e2657c2a1054a3ffa656c2a106550e56a478394994704dcbab4c9b82862862212c567084a22ea64cc7f906550156382805492d70a544b54873978605e44394c778e3213d2635d4013069316e17281e105b131560b881731b0d2f0e6d88bc298933c347b481871c3127ce4f98191030a063c70049f3985a060c0c08e048017002c4f981811c1d002e7b889f31c5d001e939800700161e4a623d0cf1bda102485b4c419ca210fc82c4c3783f607fc7fe4c2383662a5250eca5d03ca28723edc1e107521f6a60cc1e11015301e30083e322fa558a5fdc2f306e5277e2a4963291e312e499e480f91e2129c25489df088a09fc1bb468b8a2a467a205c64710b6203c20593150d152fe64e791b097ef052c071844296e3162432d863e8563003c1584b3da7ee47a258dc0ef28511f6e0588677242e460c3ed861f1ac900460248010961b04b407482a1020d2b9609a813902763aba53ec62f0c7211c252dc6350c5a11c2526c0332ba528f606a960508ce5cba2d2c42b28c10e760db924f009a0fa42d297f5139e0e72505c4c901d249da503c14d0a451d56007875493f747ac105888093ef0b945f549f3830630da4f4c9311789278608a89f90302061c70f49cd82d23c1a4dac9b51f59271e2ad8efc937b15442a786832e1d26d60ad8157147926be7e290710ab641ba4d0c0d501ae0dda4ccd0fd2dd1262e026820b0105220e78381691fd5166e0ac83231106166a4c2c28918452606375942721dd25ee06b837492eb05ec0bc8eba92e30a540af44938932124c04148fd9bba3bc2462c8c51b663f1c0bd8eb2918b23f40bb88c492db527c868447d890e11f452f495d82e637ba4abca7d149a11fc52d495185e6539c15e8261280525361a98a1e9293375c77481751f9901be0378b1b16c901be0378b3d090a2ce24a0cf7f1f4224fe3448fae92730ea45cc493386aa2ae216cc70705b124ae38792a706ba1cca493d6292c5a0592491c08100fa148a48ec28515ed246629783f50a62055c51b4917850a2c0232bc6112355186e30d86572fb5244e37383252ffd23fe803906505463b8a47ecb711dc518361a7815b0c1923de0d681ab11ee286c28e85770d4d23de0d681ab13f6286c253954c91e312a425384450e6e1a6c1bb45b583c219c41a8821b051249fc88544c3a9ee20d2015c02b004e130a263c6ff23362124a0a85b5098e1c7a473c333259923963389794827b5cac9d2813d1631201637088051092165c39081c305c20afa09ec333227204f2463c1570346448c29948c59d6605e46c7413db06604f2331d1810412082c398413da74a2f8409e93a517e504f69d288c5038624f45f7813d0d8e4dd209ed1c304d2197c199822504a24e9409e873b063a53bc3a9842f0cc63452462c70105ca240c9d288c5127a2fba462c225274a0ccc5f787512f6a09eca1c911b2d665c5c4a186a4917701fc9cd48b38cda199c5fc438587d20e141cf42d385a60d24457c3531539228e109820f0491220615f828f23012136074927c8467037c1198819811e59f2400c0d51001204618e94b30dae0a5450a47d5864a23923c9d64b08121e4a3e9c5890dda1b6a3d4c78308751e969b085988f470cbc4b6476986e2083415f464f8dda1cc22cdc159113a1fbc87b4489aa6619442444599913a4402244c7110bda4a441b492d888230ccc8bb440d8c461da21dac6510d450e2e1f684b4855b0fec1c541e3806200d401b80331d8a36242158ec082ff0d64953401780a20cc4c198321006a00cc00b833b03c605fc45789130dce0ed4145888b0fa60a1415643b5934200c4324864512a210344ab417fb0660cec0f1832102fe22a43739771076905fec19833b03c60c840ac817e881b5ef4c1c87cd0bea) (q (ReplayFast.packedGroup 6 0x36527b2c5730aee524279cd08b1dd705e40bb8d989d3715c42554e8bb0661502257c3fd1d961dcc2574db9826204ac74c44af87fa49bc34384af0dd63a2c74d8db90a3a6174aa44e67826204dc7704db99d160ff425786eb24de1a1c255853918aa36e423e93bd1ccd3a6e74584af07fa1c9c375926f1d364ef42a0857f1d434be44674e9b8d0e12ac74d4e8b87fa12bc3938ecb06ce0ff493796271dd636962b98e78895f60cc257400b80163eb2257c5411b4a14741fe930b0c66188c93786871d423a2c2bf84af01ca093a745c3fd2616369428f862d24de1c3c39e942d1d153a861fe930b1b4a147c28e862d24de1c3c39e86871d4215fc25780d92976233a750c3fd06c23b2a745d4bb11a536d67d48f0502de37b26d2c3fd2616188c937912d1b4a43cc2a18ea09b4b3a4c7454d919b223a8c6d28f6a9b2336d46d2816b1b2136d66da8eb49d170ff49378ecb277a3a2a750d3bd28763a82745c68709560d8474590cc9cbb120ca7580749a8b39740c38f388deb1bd47e849378cc224da68ecd1d1fd90ff66a2816107f9229623e88a49a8b35142b683590a920ff4b0b8f5da636363a73ecf2f03124152452d091114a39f26a2cd4509ed3d3e7398d1d1b621a246b24f1d8fa65cfa6a2c3fd2c2e3c742b685491a8a4c6c3b38d8e9a8b3d3c1fe4795800234043ca83c91a893d460a785229e9f55740b04f4b8182031c6c14f498d8655ec3984f3385a23d32798c65b1c793c0e78183729e5705d46e64f1f852600b278ec3fd0e1e1dccbd847db86a21f6a6b2cd651fb93bbe7e28f2305a23eda73bc01f11f510ceb738432924718b413043fda77a248c2b683fd0a92516c6b443fda77a248c73b856b0aca10cc1f385490ada0ff474bc0bb1ad1248e49183eb0d0e44b4ad5845b09ee281cb0d98330a7a233a491c4f730661c3c491965318a60d8cbd84d9f82d205dc7c74923a87639dc9d58d9f09ee1cf43438923144e198411e822f1dde0dca491d43b1b3e248c73b873d1d2e0ddc1bc87670a9e0fe478dc661046a18fa78cc12902663cd26cfc4f7306639dc2a7853d07f2383a629c53d1cf117ce73989410be605a46cf41df83be314a68fc0cd1a3d3c3e0b781711bb13c36330824e9e1705d46d64f03847a0dda77ec12b026e3cd277acf611e5e1a247a84d478d12428a154c623055130b66168d469c370b54168906a9c133d1479682cd1e6936be17982be9a4736bc70481831a45382670d81811c113bc6150906a9dd7281cc1983ef1d3714e473c4e779d3615942a48eeb1cee392c9de8ea18172233a73bce9b0aca15ac8678eeb1d3615242b28e77247e3a8273bc73d1cee232274dc4f71d263a6a777c7670c7d3a6e74d8eeb8ada50ea774ce7f1f4206347a84ee5897224ea771d5cf13c9234e4698fa89dbb3f9c844816d1f5100e606e80389d9b009491a4ec39ce625040c08d4d13f21a247b04ec182da05a47754eb99d663dcc791818f1fad37c66e68df10d12379a759ceb31f36062478b4eb3830a4d3a294c06d00d214a2757ceaf1dad3ac645d85289d5f3c243448efc9d4f060c7384e79a19e417c34490dc9cef417c3448d6b298a43726b4cd691cee39e2750d3bd119d3a6e9de88c89d2f1a1c2c585892c8234ba749d8330a853a2e23e8c5528b6233a6dccfdb1ede3ae46dc816f08f939e671181871e2d39de0c181811c2138ae06b8038919323247f34daf9e3638ac0c68f6a9b3f3b5c3448f0893f336bc7bf48c991923ea24f0ce771f7d233e6cf89e1119e27e262acc551fcd346e7828fe702d23ea22f9c9411ce605a477e42558be6020a0b3c25502ce346c8294e779dae05a47bf4e73a2aa3efa6cdcddb1b3638b272fce5f02da387a737d18b016a18a401293489b37376c0c48d9a9c5b3c7c0c98e2c9ccf3e740c08f4e9cc710cca5383f907ce24441c0846c85d318ac1744e59adbe389a1fec433004a0ff49c44e5382ee3e32727cc33178539360218f489b4b05a40ba8da49c4f189431a84309abb389c7e74d1b84be4062500ca0105812bf657b848715f9302e6ae8d011a36302a700c68325ee3802690c0431a4136a60408da89c9701ec03b85269bc30fbc3048da980fa149a6cfc9e11e253656ad5843499ef37847ed4c559b523a9c0b58d949787053c17d487390e62f0c62a8d9f1d3530ce040949c8ac710b460086450ac61d22617ccf7186a5e8c61781691865366e6cd81751d29290e54b8a43064a28ca723cc3d19a1095612a81669c8b565c52d4e43826e45fa71ec02303ad38ee11782410c7d38dea6780ac9c6b3b940b48f869c533f9484381771e05389e7dc86891f91375631493ca9523188cbd649579522255c75c4a919baa05e40bb8d9492af3ccc6dc43e18d0e0f8223ec68712ae11f42428a4887c356c454843c387c20f0a70bc1a3180136d60b78db49c270a8c0da4e0f8cc210da703c0970175303e2c28587181d3816798906505aa407a606c2452cfd2c8e314976696431a1c59185db164110b6c22842d181937fe0238045008239026e2d65928e637126bdcd7b1bfd34860238d209c07346c7454e01878260fa6bdc0cd1af537fe6bd80d1019236d26c4c033006a00c46c44dfb9f5606047ae4ddd88de0f846ee4df3829e083c17d4deb87c24bb2624c4d90b95302e1e58e788bbb17742f185d5181527ce62489f29bc7) (ReplayFast.packedGroup 6 0x31fe22b836906da0d7c63f89a10e9613749878f398a7a23224e6c9cd25293a1e78381751bdd31fe27c8e8707ce115c11e8c7e886f18c4311823d0a7a10da743c45706be0db47438d8e9dcf19149004e8788ae050c02589e49b0f3f8c7ab81871d0d13e627c8d87066605826c3cee708ae1a1c1af836d0a7a436c6c38d8e9dcf115c0a1804b07d6279227cc4f908ae0d7c1b686871246361c4f944f99dce13e2799c5890b161a1c1f097ba9e573f6412c825d1c913c767798ddf02de3e6a78bcf1d1e2e063c0c88e109e2f388c0c98f169e3b39c47a2818d1f35189e313863908693c2e5328a61036628e222bc4571dcf0cfc29e49cd939a3eb2158c2b12c553b7e0ba8dd09d9b3cac76b4ec5997a060465345638ac63fb21d6c0470f02018c3ff880d075932d60fe8203196a0b1c7fc43ad86fa522c1d64eb1b06614f222bcd6b08ad35b626c8d4e88af115c6b68eb107de59ba761c4d92db93b0619881609d63436c6b684572d96053c1bb8f5309ba2322737cb312f05361e22d8d869adb39e422b83eb0a5605340a7837702861a1cb1a8f531246116c4674c5381ea50a222bcc5308ae1c9c28d8d6d3051394e84f8f5b03263a22629c7131ca6115c39683770a3606bc06a88d30e4e37ec26990da88af115cc198c529ca70d84c1984570a361c4c62987271ada55cc7a988c89c8b1b2c7a44b2982622ca248bc289122d005e38d80169b731c24b9644739c8a11ca6a5c1ff1a95343e0a28c9492c304c468743fb87f65eaa450c6cd12c11cae02288a0805f0fac01742838cde0a0a22bcd6b08ae13e626e90da88af36e4389851b25e21cac22d845709f21304737472b8a364bc438988cf1ca605843958e77861a0dda729c8cf02c237ec18684d31ca539be909877296db2d542e78b6c9cc73edc79681871c9126661a789989b870d5c1a789329b731a1c6dc8d870e2639347318dc30ed9398e26e88da9b870d646e14e53b0be3f8a6a3cd47212939362a990da9c2705ac6224dfb861e05826e1c1611b8526664cc83029bc3011c72644778c5e18e423b45fb8dda17ec3984dc39f523f9c0c18e889b730fac6d2c0e3096536665e9970917ad361e06c95aa88e718d43168472861f1cfc1874d579f9652443138e629a43096c6e14c479eb6427c0c78fa89517032c6c3499b93362a2c1a28b7a9517266c5794401a35246cc63343fd9dce3b7c14f8ec481f3008c0de889480a30ff49b68051029203e493786831c965b1c2938ddd25ee100405a4923a5c23faa45bc0d926751dce9708fe687873f9c6f6816b1f5103e61fe80512ad20f0c07c96070ee503e61e180f9247e0144b7084f70ae655a446943c381f201440a496c70d0e0ff49b68de10786581cab48ec2878703e402881490d0e0ff49b68de12d8e0f0a206d0ef0ea61afc2064165811a03bc0b2483185e60de207cc3fd26161cf4028870f124501469de80f907fa0144a5b8eb08ee748fc005449987de4a6221ccfed1d82394c75544318dd643ca028c05107fa0d9c76580f908720db41b393a10ae60584a5b88d280a31a1c02883fd26da3784b1883c39b4a10e2028c83107fa4c2c31886230d0e03e493787731d960d8406d814d035e15cc21880512d5e51e4108801f04a50146418814d01f2036c0d783fd0d0e49bc3b9930b0c6215cc765870f06ca188c218936d0e36014420283c3296e1262418c0f907fa4c2c76583610d0e49bc3b980db029a573c0d788fb2d5e15cc1088e788933348428e85591d5e1cc46bf8f1921a21bb424c839f03de39da3b9c3eb0aee525a24cd0c72e7610ce06280d11ca103e69de849901f20ff49b684f71c9610cc05c80b50d063b349864433886603e427b857307fa3ac22eac6bf0ed910ce1fe849901f213dc219883126da15fc24783c31a425fdc09397fd0ab21a1c6f097830ee6380c10f8feb0baa080c7a58d0088670534b188432906315fc24792f88ee700cc0188d9889334ef424c45d58bc61754545449987fa4db407c8831116e1a1c6dc8c471aae12643b9933b11911dce07c83fd10624db445b87732c6536e61fe936d01f220c4605d25f0d961a0c39e8ddd1c9639ba45bc6832c62377406a80b5004a10049a4483181f2384c41884f70ab21a1c6fd83fd247e4db41e18de11aee43448638d211b1e380c7f5836306be36e472b8f39040622dc6054eb19b1e1dce3b9800a9063384c0a680e110623a5e2b981ae90630ff4709836726da0db49d0814d0d0e37ec91f83c301f2149c1f381611061384e1fe936d01f21a1c27b8e4b1bc202e47098e97188e3d3a74bd7f72ede15fa709c3fd01f213dc343936d1bc258c46d24e039c063fa26fdc3eb30b936566fd8fe89aaf0fac7584ce38192032c82d46058c0a1db20b1c1631fa1319683c868920dd311e1f585711d61292694a8c651e163aaa418cc47218e36d4524464fa0ea4044782903f0266384a302c76f0d9e20c2257c3ef03aa1812154c1fb03ea3fda090cf33206d03e61fe926f05523b2c91f83590d0e4c2c257812101f2338c0b0800a85530ff49858a9107fa1a1c937930b095e048407c8ce31d960d741ac930b0c66188c937870f049a0aa40128fc31d2d0aa6b9f94790c9d04863188623055210d42b881209a3f347c6ab4121a25a56aa07cc70f0e7a050c090802901f203dc78e4ce38c62188c7b2912d19c6))) (q (ReplayFast.packedGroup 6 0x87230ec4b902b21874c0e429b90921b8c32185db0536310a263c329064e2be2164d75f0592131a7e9c661181a10d27e7c6812e793f2e36787328ac709a42b1461d850e1b8c30e4c818dbe32048dd4fc7864e5362607cc0f0d453ef6ac68cd09c2733447098cb69f77575c6634f339dda3f440b48f8e9b7714f468d4975a4662244a6c488391063eb24a4c9751291365e799908892eb25d46dd81771b2d02ce02080b29f730a249ee4f818c5218c434e4ed9911e027c9bc4dd7801e0b046e7c6cf0e61352e6e78ed902de3e0265ac3eb140d300e6a58cb5200607e48244c0197a630046014d479a8e415212cc2591b9121ae4358dd71fa91f2e04387ca9f6325846888eb69f4f00cc9c985ee9f2f07d40ff901c9e833d2c05f8e30837306e44a14f3f84f65f5a4c5c3e32c26262a65ac201196932e6000838d19713c4691c8bf09cd33e9c5c04e1f80fe01dc2594e0d96b213fc5a749c1938239ac7a0818d1f2d27064e08e1f031e383270ec94f1f862802705ce1d1c163cfc0c68e689c17063c0c88e0a92db25b47f54e1d9c3a3e540c98f1090d7375c4354f439cda3e640c68f429f3b2a44b1e803a9afb03240618d7c9cc3413c730825b20592afe7ce8185157d3e767cc818b1c41375e7ce8dd71e290e2e072869b07153e9e27f8b8a9f433dcc71881911fad3e760c281811e853e3685081891ebd345668a8df89f0f08948df4f779cda3d0c0c38fd49c5b60cc6cc49ad935a38b47e94f6f8dce31f27b2c4ff14cd3c862a890da90d73dc40c78f20807709ec32a886b049e228c01d4f4f80fe0bea7a4d0891e733f9c0bc8dec9e673f9c0bb8f049e270d4450f4edf86462d3259bcb7d16020c9c59b4a31a76a28c4549832514813b2606f94609d4315749f64e87879e42ea499c34712651f8e09d87e29c57500c367910e9c3308249f44d6d948a35b454b4e15869e38521d3c6df074d38561ab8ab68e431bec8d287209c1f2894bfd8ab6893f129424f80829beb088c0164de389225a9cbc08633045e5c9a24cc5fd0931372e71781931e41366e31486310d45195e33e84910cae2152611cc2317d5189e313843b1ef5308e6118a409af33eb46f7816f1e0d35b60d98a9a8abb0d3c2ae42599ada0962690c20103f207cc7fa42599a42096412e8d789a4334846be4d6d9a1a05bc695cd2b04b2097470a4d2b9c32096c7bb4d0d9a1a3b2412d8df499f737f412d8ed0981f19e4490986c97cf18b43128d170d392f7e33d972696273d5cbb68fa693cf3d347b085b31e5927060c881931e2526ee98e8fc301ea372a4d6c9ad0312061c73549ad9e82062c706499f87960f44852492187de0fac352486d8df61b8c4e0921c8f9b0b9443647c78dc62c5a280c6530a010076c19801d0d2314f46b54657ad4211c2326c88713e517ee86294cd207d00762fd827b003917ee00e851b0a320eb44d689e48bbb1d2432b87468b731b9c5874417882e1a8a2b1c6532f21140621d86a288af4384888439b8bd233ea00ec71330660e6c878801d08ae19ec8fe8ef709ba0d847a985391d425ca214bc0b10b6900761cd873d0a361c4c28c85010cf647f4a9f86533032134c35185ff2982129450d962d003a0cec14b45018736115e87883ad06422f445678ba314de068ca20833116ad0e6e198833b08ae0e6c38985630a9a098419085b90a321c4c2808655252260cc2a185dd13ce17ea2eed8330a8617343968f0520ea1a443268a9f0bba2b32326c34d0d52242c3268b028d232bec5a985dd8546606a2dcc5190e26140432a92913066150c28d8b8d16b629cc4dd8bdf2546279c50d864b221a2b4c5d3834d043648a2280c54d0dda1f349b78de32e9d115e2b1839b0676146c3898519064213ec28085b90d4a11e425285dd0d22115c39884450692248448588f488af1b7422b469189f62bec37384568bf728ac51d8a6d0f8e287a2eecb0f16a22b2c30788bc8b73194c94888550bea17744bb899f134a19cc32486e50d211406329929130662c5c5ad8be7050e1c0ca2c8ad287370cc419d85b930661c4c2b1854d04c2146c28c8655252229d42fd8543073617d46078b5d13862c645c78a1b0c9a1404886888517525f1456a439b8caa1a94a9e869f25e219f4c0995810735279e32a85190d4a54f434f867d30265604b13839b80f231541268fc307361f3498e81d68bf7146428d85630b721c4c5ae89c31632177435284a515aa111404185fb125a2f822eec6550bea286c25280ab2e5210ec319960b049916e6c198bf48ac70cc419d8563075a0c842dc8b1316ae1b9cbff45b9875a60cc5f64563875a2fba2aec357156512662fa96b11435115e2dc855c886f2c9c4f343ad88ae10dc11b85890b161a1c190836906da289cbdd85dd075a12646b543ad800200dc2c4858b0d0e13146768d2b19ae5eec6ad81fd026e0eac6008487075a35b46b844998d0e162c513849909f611e41f594992bc24c1c2c4858b1e6655dc2b14d579dbe3b8263fce871fd510de19f8436914b012471544f9859e3b8221bc45706be0db421b85431fce427c29084dd03123d6a21bc8a509f20fe421b853d296e383a21bc8a507f2115c27c853d18fe136421b847098ff08f46ab48a588ae0db4452874b24323ce2452c45718fe08f41af836d09f223a426d84dd0aa6150c39e82611b36229279cc4dd1e71) (q (ReplayFast.packedGroup 6 0x386e7478941031a3bd24d0d7f913413866a598e079522381a70ad1dd0aa1381e1248dd50fd2075a6ddc63f08c6381a6d6c3592a6934ae1cf8d210855331e33e863f089e1a8a348d5c3186a331c0bd8c6c8137026c0af439f9a560e7c36b863701fe0c5c19986909b3f56146684d2b873e03fc18695f2873f03fc1cf953b0a7a34aa1cfcdad23ea34ac8e280ff0e7e0d64189855311ce14f4980839f0a7619741fc84350872464a473cd9f11cd36b669095a51dd5367e39f83590626352eb53855291cf239c29f4d4381c64562695cd211e6e3d24690c33101fd285601180190042089c50a4d118caa19ecba180df04f9343681a8e1b1e8931ee7998d9f1d5a3af2623d7290d4a19e4b0f4c2d80fe020417d4c038d8e200c0dd493f9a5605a468642d3966e0b4c54e48af884e12aa3d4c0bb303e02e2313c6a529461a8a282d38d198110e622c8da485a70d3470a8329115d05061ec83d71a8503fe0b080ff05a60dbc1b4842b01fe0b4c109836306de10e40a082fa88730584a5b89f285a7189c07f80e112be0b4c2828439180633041b6893f1e9644e4995865f0d7e1b14123876b2f6213d48ac87a885a7058449f80ff0c4e0db46018c7b0a0a0b4c78e4c038c4e03fc070895f0a0a52dc0b08f16875b0eb4028493f81fe189c07089d28c4f03fc282837303c708f419f81e28a0b03fc1af836702c210ac07f835f06ce0d6c3b38f31048234443a9443984f603fa219c36706be21ca0d3d62107f2475c32b40ff8866069c07f8161273e2922219d589034d10ae6d68fe4855b19ec33e8552848f14ec3a941a781fe069c19f8f4f274e0de20d3c1a701fe058429e8db4834f069c03b8112834f03fc0d3833f13a6078e0b08ea2834f56d41bc40ffa02e311c39e8161048e52dc19f932b260e543432f91390d8a1b1c29d842b084e107405580a917be10ccb2783751c6a30b43b38ebf1e3218fc0f18fd30be610e41118e1917d60f645e880ff2a420504c2784eb05f64aec6ff81ef0c4e09cc0d385051d7a05c47b640ff9c6a10e41ec85f3185a03fc6df802d055a56f44b092bb1a42189a219cc47048e543429d842717be02ac20e842b067e44e432f9307296e405c39e837906e24e9c8fa967112be06bc3b3860b024e18fc0f18fd318064fa46df83d502c23ba480284331b66560c1398cfb02e224fa123cea5048e0dac80b81611b75091e752824701b60d844af94b71a95091e7529017188e1cf40b083770ece091c29f8d1a848f08d4123824302c2346c213842f0d463d8a80cc0db2c9d3a967529017a96e05846878fb1a1ca35a2623cfb101b6593c623833f2fe1311e7d880db12be058480b83610a7a311a80bcfb11a1e3a960b08ea49f633ec40b0833f1b763ec419f90e5296e14f446d5015804204427d8c35b06e93cc60b08fb0995757cc12480b51e62462a639cc73198605a46554d219a4209ca6a5c1611a95404607c91809a9714f44e04c7b98f6352a807c3bb18ed40163529051210642347c7868927d53ffeb4a82fa8e471beca7f87229fdf4c1c32f96af011d143e1eb92490a1d3d3e89c805a9e33085c7a7860a9aa33c646a84ef9806600dc77c4fc18e261bac218801d0e653b8616a90269b5b36b4bf98f729b5b05b40bc8dac9aaf3b846ab823d20d13cdec138c109aaf355c7e24ee19f8a05dc7704e05ad663baa63ccc791c0a3cdc16890289f6314f476e4f63af765cd45924d9f9b3e05c47b94eeb9dd6058a7a5c53d18213bae7758dbd02f63af2794c53d1b2d3b7e7a58f411b793ade11e8a489d5b05b47554ea58a7a364e7828fa902e2422261fcd93187d3a8e29e83c284c719d41314e9f9e56415480e825f1ca13a7613d83769d231c4cb4e84f49b4f386c81a4501b022128433c85011b4318ac94045018d4a19549db85009b170f341e990a89a231cec983899b81ba266a63dcc7b02e605ec74f4c7b9b1605c46d04c799c0a0b3c1668f28933720fcba1481981be20624c5c4f316521b644f842d393360b94169497983f207fc0f98fee8c4f3a8c4bc816d1d39078e63c81e318f63032187ccb9061e189a4b0c9611315131e2638edf200913be36284ee96531afc36284f289bf137c945498b9a223ec40978e9087ab2ca47ff90cb07aa42aa1c9c98b0b7e0e4a6c9cda71b2605ac7524da782ea05a46d34ea39d5a3d8a71acea31c692ca61eb900e95cb2ca45728fc1026604dc75b500f87a20f648594fff87a60f6c8574fc98a36146404142558be2095271ace351f913b6e61e8cc69d7f01ac03482fa995f32bc75f829f1db53ab60b88eac9ed706ec18e40f9836e03e275ad3071ffd3a8e75a816d02ee3a8a75acf6b02e23ad256fc5d30bb62b7a803c3d70f09143e1eb850ea00b131c584500387a61cae061872a9fff089432f8a911baa18fa41fc22f085d20f60a29318807b198401e4457890a158441f883d2396115a707c07b015931ae1fb8c6a992315643a547a58df61b8c64842db85b61e9254ece0f06520c9c54e4ffb866224f4b8b81d69ff348f47b34ff58dda17e499f4ff38a7a42226edcc55061a376a7f6c6df29ad3fa619897ae87130e24b1d461d86461bfc30e4fe59fa237640b58f8e9fc72cc45244c119bda42240bd8f04885b10b46084fdd8cf217b479f4fdb8df650927ecc2692fad310e193864523521aa410ec8970eea) (ReplayFast.packedGroup 6 0x32245058ca480f701ec0ef814d028e504c0a3807b03be079c92d830f829a32520f3c07b03be051c00e8cb50c5a077c312836d0d46077c03d81470d9616242c586c3274e0dacb20873083bf01ec0f384e1087e13840f381df00f6051c5b79607061d13860f3807b0292077c1f5814708e7007429141e783be079c348893f2d6634dc66881771905079e03d814703be0fac00e88e71ea2367c1218f631a2600042c5858d246a35241e485230286325c02b8127000200dc722868703ce1384139443fac0e296a218c2f3287d077e21886cb0d86077c39882f30d9110c66b8807b028e189421f801d08623ca221fc1470d9618b423986910aaa30ba0efcd7103be01ec396814700020e3431a8625125610d44c78fc1003a150c21f8e46931f01ec0ef814907de051c291492b80f605241f7872d028e1b2c31686d70b1218942c586c30d923e5c2918039003a1a8c15f82112c811b26a1f807a83bf01ec0a386cb0c5a077c3488c2f003a15567a98d8083bf01ecacb872d028e1b54312847309ba3f0443081df0a7a3962239c07b028e153ca5b847283bf01ec1f786cb0c5a189436195cf2c6e00e4351972328c202b4010960d03bd138661e84e480f701ec664430fab0e334203dc07b04fb0bccac4407b8d961b0c399827d061e01ec03380e30d924aca187c1470d961b0cb27873284fb09f46b398330b121b2c361872f0b161ccc1879257265e085c1d0827d028e150c42a959909c10c3e187814700020e3431a8625086a3a4a187c55504fa051c36586d50b1616345b78cf509e60c3cb2d92b2861f1b543658cf509e65704316863508da327ca2d830f175515560a38eb11f7909f613e88e71b3e3ef467a8c291d92495c6cb8001071a162436586c30e5e162c399932f19fa24ac0a3855484fb239c6cf8fbd00020e3404686351c6e1b2c31686c30e5e09f4b9148e7b066051c29e44e599ba3422270d69b09c2004c64f86c30d961ccc4c78444801b1ee43ff800c861f342c6314147828e35c213bcccf025e3232122c0450086323a0a3c24504ee051c2b284e51c25051e36586c30e660c3c0a389eb2806453a187c6cb0d8609dc1228001071a1b5431286911b3e30bc2b3830f1d1509de13b88e715ea50fcb03974895eb239c21f89ea91cf239c2b28d6a91cf239c4f5c63704ee1b5c18e86c30d961ccc1ae831e91cf1b0c365873304ee18dc36b88e7062e0d8c1228c3511ce0234aed86cb0d861cbc36b89eb221e5682473c33104ef1b0c6b586cb0aca1ccc473827693d718b431b86250d465c8c44a42778d8635ac36585650e660584122893f06d205841228277127f3eecaeb8ca902e231b213bc6c31ad61b2c2b287330b121cbc2c5862d0ace1894351932f268630ec1e3824502c231cc4f58b6715ea0d74a5b8277187a335c00080372bde24fcac14c3d83f207cc66d4c358d9618b42c4858b0d861cbc2c1873307da0e847649811265d27ae12281611c26159452d8c2f0d961b0c3978733042e0ad41b489ea94b730f476d8c3502e632a2473d4032b1113966cf843f8d961b0cb03841bae961cca122c001071a1b2c36185690ada15bc95987331c4e085c0a5841b048a036cbdc9637137e296c65b8d551a92318421f8159168509162b686c30d961ccc20d856902c2091417995b4883718dc36b836b06ca0c5a122ccb7188a05bc641407184f601c45ef84e480e3139439e867b11ce34840388f6d1db901c61238d210cf601c420d980880e319ec39e81652eb601c411c9727048a08ca272c4e51a42091c00787510a793e5e00d806902193db606f842722e513966908edd11ce058458d873f296e091c146800f1eda5acc2a885530a76139420e911c9edb34846cb49dd82c2517c8b348e784f634842158d2111ce0dd24edcbd313b617444ee48e791ce34847a448e791ce05827b1c23d1b3d214e036806b10a5308666b97bb03463082313c67b0c4d3d3ea5a948f08e93d2e7cd8fd702d6377a6ddc67b0ca63cdc9bf8dba9e6f19f422d96a10d453cce21d84709e6342542ad90989e33116c2554ed3825a04dc79144178ca6105c31f4ead8b560dda751c0ef2f05348619d8247848e34849838e170b12162c69d97bb164a0ca42164e178c5a5d8c13d95a12fad091e07f824728720e7e29e839e99673e5c6594d4b9cb6193e12d9026830b3e840c581851c450e7e1238d21073e364c6878edc88371cfc76482250831091e1cf808d01fe1cfc12393a701b65ee411286610662106c9808ed3285210bcb8282950c9e465a20dc53d0835193e0eb83671129106e07f839f0662023420d8359209a4e1a20dc0ff0e7e0e7c12391f52f7208946a58ea30662198464a814d20324e9cc1394b71c2e170420d9089219e3a2483a8f0521aa0f5c062803305421f8c86e860928de16f43274ea3887210626a5c0ff073e091c19882252f721cfc2ca8d4a9c2f483c2a94c019636365a123c39f01fe52dc7518ead26020ccc9d2813d26ea543432f86bf0d8a50a408c97050aa6154412380f50a4a5e6c8ed889d0c0211943bc8d1d09ea300470b912a9d5b0e7ca5b8ead1e073c0c99a8d8e9d5b0e7c07f830d16363ca2752ce99030e37f2751c0ff1fd203fc1cf830d11ce24f413d8ea3225e0de2751c0ff061a365a695c02702210e7e1cf80ff223e0e7c07f8d2b1c6b4e9c1b083671c31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32b2000c0011ad5001e24b855680030004034800d00ce3a5c003400da60e0004006802f00b9001e0008c6f000e214c027804d0096162c6b18ca5164e339c6a7405d800e214c027804b0d961b542c4858b249a14a464f89d51392272c2e88d6e805f01740008019005e576c039405d8002001c2c4858b11be235c46588cd00ba1b7c9c086fd0ba213eca944073801a00040038d21110e296a02ecc6f000e214c027804b0b12162c46188d7119623342e88b2a805f0034003800110a601b40f38d2100e6578402e802e80e7001c429804f009616242c58c6f2b2627144ed8b2a801b001c0008853009e013402586cb0daa162c006924d00e615c464f921e80e7000400686d50d964934034806d000e149c2c0400d800e0004429804f009a01b42b2856717ce01cc697807b075635d469d8239001a562a03dc567000e0004429856500da2f9c0398d2f009e013411b83aa80e731bc0038853009e012c2c4858b13a227bc4ff87e71655017600386d7048e1a4411c82c480034c1c000402f800e18b4312869f184200ba02bd61f06f100be003862d0c4a1a7cadb40018a7a00042b38d7080030e8498394c70001003666b8179189900060ef805d1662017401784e10ab2001c00080370d9618b436b86d10b1218942c586c300ae09dc039823901ba01ec15f8a05048a051c34e95a703e21e04089811100fe008405681c5080a131495f8b2b085a562c592800d065233820a3c0071a2e01fc089407b805e0174abe80070c5a189403d869d2b6e335c69d816d197501ee017805d00e6562414c85890b1e08e413b80570c6e1384003858b0c02368c0da40738c6e1894ae6807a80bb00bc03986d719ea24fc02e8239058a051c0f3c0070c5a189496b41478b12001c2c58e170c0101ce0178283080e039c02b843f09c2001c31686370dae18942c5858f00e608e416281e70d3a0accafb95c52b4e2c940a38a3319aa05dc64342b38dae0d8c8c6816083cf1b5c1628057087e138400386370b12162c2c7860103ce368cafb81b480e7001c31685890c4a162c351807b0c0234bc15995af053201cc00385890b16612a039c0070b16162431686250d46180469c8d6119aa35640398c868567023400386370dae0b14bfc8894850700bc49f80070c5a1b5c312805d04720b1414192d703cf001c68b807f03cd0a0e36b82c52bee28aa0f3c215000e0bea017c02f03bf32e42a0405d800e18b42c486250b161a8c30084e4805f0174017407b800e18b42c486250b161a8c3008d3080bb001c31685890c4a162c11e86a30c0234bc5f58a0f2b4d00be2a0823d080a10fc2708559000e00041c6862d0b1218942c586a30c0234bc5f595a705662d9c02e802f008a27b465f8d02805f001c2c585890c5a189435186011a5e0a0c000803700c6206c2468d5a800f077c003802f003652b403d86d70b12079c8878e33248900be21b8007086205340f380e307d6020c0ef86250d9618dc361802f15ba1cc221bcd6b0862001c36586c3086e11cc479873088e710c40038573086e0534365862d0c4a1b0c39886a32e4606ba21bc00706de1cb431686250d3a01ec000838d0b1234bc54082f32b5e2622218c6c30d961ccc0f3c00706de077c31b86251839077e36586c303ce077c39841e783ce0fbc6b5801d000e05342b9852283e307c410181f719e107c669481f51a05001e23981f1000e1b5c21882bf047218dc8df8a26886307c40038a2708e6578cbb143ab80020e342c4858b131210da003c007086235ac0f8858f08e61b5c2c682c50472162cab586250d86001c109872d029e01ec000838d0d9618d41d59559086a00bc50c86c8875711cc361862521e60eac2a146c98b162c9c466458d800e1cb4312847303e2578c36190f300f600041c686d70b120d8c8c68d3b131228fa2aac3eb0ae2526a0f8c47306f20bcc23995af03e113966978a6e88e735ac003801d0d961b0c2398149141e0eac272401d8a2a0072272c52307de1cc2239c00708e660cc2b8853c88e7155436586c30e62001c2aa83ef08e61394c198001071a18d4312823d086a14fa272ca27000e01ec28f88c113ad11ce003855508e618b42c486250b162bbc10886a32c8111ce1f7862d0c4a1a8c27282832af611cc2aa8aeb000e01ec2c5858d0ab214542b2923519f2000401b8cd31a4a321409987948aab0eac2c5858d000e007491a872d056601ec000838d0b122d9c593898914fd0eae00383a18aca35c2159c001071a1b2c36a86d10b121b0c10782b31b89001e6b59833000e14f2141c3ab199a03446614007800e33220e2c001006e33ac3c088290f7233a467f96c11ac1001e00382f908f201ec36585890c4a162c361872f24ae17341d08217265e4a4c2508a09119a31bc46188b9116a1c241d483f30505001e36186cb0e6609f400341b599da06d4682414799c206d467940078ab2001c959862d0b1218942c5855519ea071411c86a3028e4cba0e2c1e70ab21b5c16281c48aab1c6c2ac8cd7000227646b144e589ca33740fc8cde84ef546413b44e180020f441e98d52887f57bcaf840078002358c1e9807b0e3600046b18d5b1912001c62641c580f61c6c00080370b12358c66b8ced19120f4c09a8a2b117e29ac1d581c52495079e36586c30e66077e03d835d1e2634fa0a3d343078e01ec38d8d631a9e) (ReplayFast.packedGroup 6 0x1ee600089508467000411945ab800216aa2c9c0010b25118e00084628f5f0004bfa47a9800226323cac001114109860008260889b00042264729800260a2382c0011ef51b6e00091da8133000404c46d780025a9a364c0011295023e000808e88a300042284657800251da15cc001057111860008460855f0004157463f8002555231bc0012971149e00088f889cb0004a5f44bd800250aa239c001292910be000842e88d30004a6042bb80020aea20cc00108310c16000918a81e70004079410b8002042a16cc00122d90a0e000916483b7000431f41bf80021b6a0b5c02b0a82159cc1d84271fd631fc6f7816b02f23eb4845832f2b49014e17782f1141100ae029802b037e16042a3854906b248ec0ed8a1e837f014c2c085470a9200ac52b8a671476287c0ad81be83b7295c536866f14ae299cac880b11731014e0158a7303b600ac029827d94ea10e4538405383b600ac2a0858114ea28ec13e8a6f0a9a014c5358a1f0c920d3431b93d5048909f60ad8ee683b700ac53985410056076a122c0010ca6155c12283f92d4e19f442a86572a0a20fc3c182e8848b00043298557034e19f441f885483b729d42c081db14e21bec9b58a670a8a295c12286732a3a473c44d86130c92287c8c28a6b06ae02c4a82826703c229b20edca7506aa1c1c2c08a1f282e226c44c8815245e49ac0ed8a0d0a8a1c4c5158a570dce0a14198940718fa0b64b8b83a314de5d5453641db8002225c3ba8899103e29d438385810e7e299c2ab84b902360fe426883a303b6194c32b41db8b0204640ed8282837f02c410d897c833f0d4417284688057067c2c0802b0a92151c5d381570c5a2b4c41c87af01620d449e0819a8057067c2c0854108e609f4c0481610a8e15240ab802b001e12f2015c157060a1394ab888350a4e2054a0383a32dba00ac0df44e582ae2e6c5d28b4309723d9c38686df2f7d0c160ab84e52ae220d441c8815245e48cc2939407060a2d845aa83a922622d7a293c8392466238455544e597462e6c5d282c9174109f62c0854706b215240ab827d0a4e3dcc7cd8eb3023e061213ec27d233911ce0cf854102ae16042a493170a8e11cc0b084bd80021cf42948a4918f61074a5b8f1b030a1d9c7cd447382ae0d64272827d14923e6ca5b818484fb46e47ae419f88e6055c0cf827d0b02151425e42d983ca07842e687d105b112f625e862daae22e9a0cfc19f08e609f42c085450c5a06860ab81a123aa227438393b1282e2b0a0d0d5711749067e239827d0a8213149ea86c902c21c6c20285590dae1a1c1ad840702ae3da47ca8f93033e068428746d782ae3b9c518914111c22d5a364c58127aa055c77381190bee1a42346c1e11cc511ce2398bf4891b194caa0447384fa16042a2847309191a2e5de8bb5158e5c345118bb0891b055c2468ba92ae220d48ea922f111e1a2ca6b8bee8d175ca413d8ad50cf21a949a38be888e709f49ea868b08e617dc346447397de1914239469184f60cc47fd82f706f11a36239864917c111ce0ab8ba9163255c48c4828a84fb150413e858108e61a345e481570e0a3d9c8ea889d282e2b4a346c557080218b4bde8bea8c6b2b445e38357136d11ce5fa858108e6155cbde811888e7191424692fb08e5123636f8bf284fb00042a085810aae09f4329854d10aa19f4aa0883f034d11ce0ab8f67179509f613e858102322fd45e48667071b055c25841db83b618d213ec38d08e5076e3488bb928060cbc179827d1062539c1f4821503b511ce346848d276a11cc9e493fd16ad11ce5bb815708e512365dc8ea1091a2fba346c68d0d92100459b815708e62d8a364c645097210040ab853123aa223c14586c88d1b2ee417987370b9a10045e584b90802055c2988835245e1a34193834713091a365aa81e515710e362c0838d023118d61fc869117720cbc418827d2e924714b5b8b1b2cb63cca1c6c38d17961006322868c871b12e41c68865239650621c6c6450e1a10045dc838d0c69100632284010d1b199c0ab877c880312e4200888523f25062200d4d316310e361a18691065e20c413e82690b9a10049f2868c848b091408c87590f920e32368c0010cfa18ac31e86d08dab000439e8d10837f1c5433f91510b9606fcbbc45f3800217ca368cf3708e11b2e11b831e8d93245c580834727b91b0e19d8e2a8d3b0cbc4a74691865e38aa31bca2b2dea287a31ac32f17f518b637d86df21d65c72312c157187117162e28c7a8be73ab44f9402f8caa0894017458fa372363a2c6c93d04f60cc41128f6b06f1162e89488e0888f060c22342c98dbe535c44588490cca174c164880a8b1311fc9e2454396f22ffc9d78af08a532cc43d48d688a4f46e46c789a1261d1396ab484e48a475f4c48c44e59b1e23bc75c44e182ae3d9a246cfb916be2d540ab866d12cd11ce8a088e0887f345475d4439836628ea21bce831fbd10c691f8d2284fb09f439b44078eae370a1d5d23f1ad10e862f98eb718f50e36a6b86df14e10ace1598abf1ee2064471742b3957e3f52141d4d3145509de1a38a46848b199c3398a5e846f1b1c7e541f180021ca42d541858686061202ec28500b9079e47b880e83bf5f6448d41c58ade10e20dac2e11aa105b604f8f40828f0a24c01407b86623e1a039c6df0f8d01761a98c5a805f1cfc408400d82ee)) (q (ReplayFast.packedGroup 6 0x2f4a07fc60f01fe60cc5ea8acb2dea0d2c56540ff868e2f4c565828705ca03fc5e785d327e903fe14c82fd26da03fc5344893873e2f4c36f8683177e4bf436d8b82873f0d644cb87170f464e945ea8a69161e2f4c36f8741073e4ce43e0439f97a62c3c1cf82e529425d7c5e748218d6e24ea3eac6df0df65e3229ac03b0af50ce61928c750faa221444b90fe85b730c401d405b8cf2016a14bc29711260b6c0288a6e85b70b6c29a936d052e4e9419c950c85b70b6c4104893a74a28ec29a936d0a8e0b6e16d8a688a6b29b450f882105120a5cc1983450a6a2fac19f932b2e5644e436e8a3307c22a0c0f293f52bfa214414f92ea8a6b0d140f0821b0ce20a2429a97cd0b6e174c41cc85929921dec0c682668a6b0a5c53743398ad20ce214bc2970cf629b402dd32b0de25044328873b067e543413d97270a6a22e402d4821a74a28ea14bd3a514760a5c534950314ce194450f834710420c84b7c87529043086c38481e111250a5e9d28a3b306629c4a088a2b0dc6161c14b8a5721e23d9453384b9279d0a5e14b8a1e85b70b6c50f4599a3aa1de44108f670abe060490242db85b6086c53384b9224d0b6e19f98330b320d2c0ad883905b62a6241cd83311aa2344878913914c206945414599867e086c2cc90f12e5644e4479883924660d2c0ad9309115222ac51481a5145923ce0ad957114ad166653a834d27c216648ea8897110343ec874487f83063a1243cd1eb110121de179891690233cac82a46a786de363a292c6a70fce2b9c2ed8ae8843b087429246a795c62b7c570468b801e1c4c17994030e62146c50d465f844e37d2210cebb1bf2060c7544415884210540ed462f8a26145c4eb41a1807615c432385170a261a9c2e689d70aca13ec2e187410a822154c08862f0cf2197c0d086df0e021c7c43f8879245e1dd43a3832106ea0de41a1946910ee003c146868b09be204486341a194e206845f94811a96e140232fc16106b60ddc43582b3269a4cca325c5650075191e2e1803b0aca392c9de85e88c4f5adc1bc46218d4a594c2134603817202d401280971c0117a648c89228b8b248431345c3807614542e185c500a213ec53a89311795171601d85150b8613ec2e2840114cd17163338c7d0d5a01522e1c55d0076145427d89e914dd09de4a682768b370d444994589a70a20422aec03b0a3e14742b889d70d4e1cb41bc8331007615942b8851d0a3e275c353872d06ee50cc1ad44ef944230e40ad8b4e89771bb42f4865b26b511361dd9377259211bc314807706090e3696483df2d324b4cbc342a78e022d02052c5ab0e6500ee052803b054e5be419cc5370672292c19c8a6f1476191c99586bf0de24b945358a5730c6287a19cd72b071a058429b815716760ce4581438d8a6e05840ab932b067e1afc36e86f125ca0e3422686470c962f6a226d2e5306612ec380933d0d6e12e427785470b02113421544ef959261845cd44bb95a22f74c318ba4871b0fd45ab8aab168619ac05892e32ae1028625d85c28077029405085372e561944c19932b04f60cfc3788379039200ecac789830046576c7078c4686730c8c19f8f8e854f029429b821986725c5c32f8225287253bc4c18079041a61ca050c0a50a6e08642b380a102c20e3415388f3146d0a9e1538a74889b1cec06f94570cbe4cac22684ee871b058419f842b18f6576cb9590148143086429b972b26020e342ae8a4b2e560284537455d8666148e7028c7a871b5694a1c42198a6e160410c838d14ea292c153c523054e4ffc520452387ea148c8dd88971476472c9114523b06629c21c6c5372e564c0408c8a4b014304f4c19838d25ce29c45358a2b0d5a176c050438d827a199c30142198b0214dc10c8581071a16242ae8b892376225c8e585230b8a12e42a28b808abb1bec31086750b3615743ad889723960a9a310cacf0b3746ec44b91cb259d16265c78bef15aa055c1fa8533106a20e4919866b0c8e2d7410d940f0d7260021c6d83317d62fcc5c59833071a60cc32383f502ae14cc8ea889d282e1ac489d8b58871b2ad41a783f50b365cac55142198a6e0e342a2813d3066162437d89370cea08641aa875b112e472c2e2d12516fd086609e83332e56046433a91bb0c8e226c44b91cb25ce0fd435b86210a6608640a985c4926f04648dd889723964b3c55d458986aa2fac5688b8b0e0e199c3ad889b102a16245d2438da6020ccc09e972b306624dc31a838d06ae04645e0865f2fc10e3649b8675071918d60ab8634926f1c1c5688119127e24dc564493f8686447c9eb83752d6e25fa49bd1a9113249ac08d8b41153d24ae8e289928c0b0d64302491baff2109a48cd33b0fb1245e13d92ca91f34cd421344a381ea4b449999312884f39dc1bc40a582d600ac2b385590a82101424784a3084e3fac86b8def0272031c0d487b10f160294b408085016e3a32479c15b1f59239e19783748003000479b48c38002285245cc0011ed90e7e000839e9033000440c44178002105a0d3c001034d22d60008dba91430004bb94071800201c2445c001198d137e00084de90cb00044cd483d800220f2429c001263120fe0008de29053000471d481b800226ea408c0011bf50ac600082b0901f0004ba1480b800224da3e8c0011b191f260008c0c839b00040e647c780022fe21cec0010739) (q (ReplayFast.packedGroup 6 0x39020e6c21f1a3a1c7481d4121a2b2087c7318d1d0b660482047c36706b20d7c1b1936d0cfe1c541d2808f2ef2171cbf780271a0e0732047c21506ce0d6438a867f26da0e9413c808f0cb65d644df96dd004e04740e6d31d1ad1023e13c821506ce0d641af836305be01c40e687150cfe4db41d2873d051e0cdc1c983e3137e141c0e7822f04a220a4047845f070e100a128d36d04a2088c11382bb1662341c07a887314750aee9b682bb075a152432383bd1f86233a1d6c6f5043e398c6b282d11e4e0a7c1d642bba6da43c42a384d9077201bc0a880ef086108be1f1873d0f5e168c8af845f0e0a151c275806f1a45073e10a8279137e0f8c38a867f26da0e9416f836306b20d9c39e822f081e1ebc0e7916b139e13ac26c82bb02a1103e1af821504f226fc38a867f26da0b7c1b1835906ce1cf4ba68251086a16841c087050cbe03cc31b848902a2290426c8050845f1cf4414822f085e45ac0b084eb119d0cde38a867f2dba172c8f5835f0446094439e827906b2203c013880b0222122451d428f8cfe1cf41f6850b04ca5b740e7822310320942132c2790cfe4db439e845322b261742a3864722d64d5c41487af081d073638a867f26da0e9439e800f040e171c2e583e30a0e099415e8527057e2cc4147865b0b5e0e040e64265840e171c38a867f0b960f8c0ea8506839b07346b44207840e21e2038c27b06b201c438a8b55000a1d941b1835f06ce0d0c19b82652272180421687e70b622da2216cd950c4e380a132c26916f22adc5ba868d0ba602bc132433780e21d8c38b86bf06be0d641b3873d166246e4881856280e30b7c1af835906ce09a41a1833700e2110492f936d16aa10b489c8b79156e2dd45a680b1184910b61ac844126da2d5492f834306ce0d7c16f833700e22cc4134842d081a16e496881230b2a13ec219860f0bae0282219c35f22ee144c14b8ee30865183e55a8b6b17d62d2c05898688baf1c2c5a98b572a0e2d0a2cac03b071a16522dcc1430076387c2cac96d014110b65aa8ab7169a10b44374441866e165422045b18ba6173c5b545958ece2cc41ac873d052e0584244c35f06ce1222220c3370ece0d0c1b3835906be0b7c0388b310e7a11042b1ca4509133b74219824184822192220cb75156e1cf413491b921e22d3440d84890162196c5aa8b6d04c901c68fe85ad088201c4a81803b23723b74522407180e22912244d1b9263a13acb6e4441a3fa19ecbda82db00e20a5a1d6cafd15fd0cde1b38359066e2d549b6867f074a05846b443a5a47e035c05a84670046559219bc35f06b20d9c2d88337156e2ad489c8ab10ba209ec55986011a3a5adc91f90f125ca2ab40288aaf09fe5e3a19bc1e10b6200141b3826906861a3405796b7247e099492f85cd08ce3edc4f381811ef10b7e1ac83670096012402693b305be2d5434688ea85bf0d8c1af836706864ecc4d288f504360a2438581e10ce20cdc3e287c324d643ec16f92a9009a0124bf1818d1c490e7e1d285d710e10d268bb821882d715a42b2816a86830cc4b8c433786e60de41a1929685d7012c957429b8e26154207fc637024902860508bd701fe2d449d281c181fe2d440e0918d0d9e1b1c1988229223e02845eb8acb06a20a6caae923b0cc61a0c5e78b9d263638fa14dcacb01fe2d441a881c1223e0cc414d8bd117aa02845eb8893073e2e7498d8bbf27ae499214dc0ff16a208940508bd7066216520e0c0a117ae03fc1ac8b50814329a4565835701fe2d443078157014207045e8829b161e0bac5ea828b0de62212175c3332f690a6e0e08bd10142055c07f8b51053619443aa429b959619d4307877d17a907060508acb06ae19d40e0875f112e472cb8e834117a907065878acb06ae19d407f8b51132226543af889b1132225c42591cb2e3a2f54c19930117a62f3437d8901053647fca658a3505d607fc25c826d200d02860ab8acb06ae19d407f8b510a7a14ec4db86f3080a211419b8b0f03822f44c1993010ebe2f4c5e688990df6240414d8441146a0bac05041c18a7614f40ab81c1112e472cab88b9d01fe2d4439f82250dad0cde565835702ae26dc5df853b0a7a19d407f8b51066e5c5c3af889b112e48bc8e594192ae214cc25b86b3173a187c364979b0e262f3c5e981e1167a44c43b085cd0ac62f420e0cacb06ae505c8f086fb179e12245e940ff81fe2f5c2dc8bd105fa3664c198bd506921c1c6218a6881ff07045e98701051203fc587800f26562f5436f8acb075a3b945df43ad959607045e980ff161e003c9958bd50dbe1c04144860f21e22e74410986083831c3c1a382890b722f4407f8b0f001e4c5c1798051075a2b2c398821b0b9a27ec45483010fda48bc0f28bcf03823b0c9b648a9b0665b4c5ea45b991522f5c2dc88ab0c1e120453448ab932e1b7c3728bd30b4e2f32454c75705fa366407f8b0f001e22a45e785ed0e224d9a454c5b914d20c9c3368703263d16e65ea80ff28222c3a07fc5b917aa03fc17e8e2c8b7322a407f8bd7069e0a1c14c85b9064a5f72454d6d701ff183c4548bcf0b0e03fc8788acb30c22e7207fcbbf068e22a45e780ff17a20a1c08d867b1e7e1734a648aca915303fc5e88acb043648ec1a182870c1e056c88587ed0fd61fbc93591d511522efc8788b9d2ed60fdcc0248a98236374c15381d91e4a) (ReplayFast.packedGroup 6 0xa8cc11438782be058407d9386870b271c77f42eb833a35942ad978485bf60543a842458d0247740ed91d927d1079e0d681ab0105018e467830d1e7500e628a8713007249743628c590e6e018c35284a709521112031c1e70a2a00e439b82130e2649743628c5905f200ec504806283cf145401c873706de145401c86a50ade0e1a01cd83303ce17dc01c88f727aa1a420f3c5150072540c47b802b06b6079a01cc01f0a2a0baca8189c300961c4c02784f5096e15142f6803912c625bc3818355113d00e628a95031386012c389804f09ea12dc2f6803906864b9c8ea889d23c2269201cc0390096012432640398a2a0bac025804f1d2215a4024804b06ca221c4e0401f85be007c62584a10a9a00e4389872505b609142ab8580848b091447b42db87f219f44148854848b007c62582df00721c4c39294b70bea128432992112e5209ec31994310aae3e5c361888701b600641d54039803e1534a5b824500720b7c62585f509425a7c1c285810056160c025804f110e107442e82db0b1a0d6c2f94385848a007c62584a1091a036c1d685690a8a0e14ba08614870b17d48be8499070a04fc43043ad848a00e41c3c2eb11ed091601c82df094215341c382450b020eb444388f6875b00e4250838705be15341228581003e10746258653035650c406d854d296e17f42ff85f508ba58a416d94031b420eae719889506820d842cd8f42870f153441f84a1007215e416f855685b71a4c4144039803e312c2ff85fd0a3e357c393854d04ca145416f84a105b659ac01c88550aae002c310816085b70b7c00f8c4b0bfe17f428f8d5f0a2a1284908855712ee013c863428f809635a200fd69f0e360b6c16f828f003e23da17ac351158d007e62585f50942007cb2e843b2e510a3e250802b0b023e5c46084a1009235dc02589612422101434385590aae221c262828e85bf1c3c33d8ef700de604216dcc4b0bea24d42a685150e4a1c9c2b982610aca0b6c4a4858913990b6e460855c851f30fc2878d90805700ac2c140638e6e0dbc2c1403789ae135425f84c109a61b4c28c87130a36229400e8515098a10f423686290c7a0fe487989110a72433c82f90c5216e3d6c6f0899f01a2042401b8809101a1e2c14781ef00c604a40968f0520ea0bd4b9c428f8a3614640248d5f1f9237b406a93f1014d08be29c90ce839f39241688e1080df073c03782df068608ba128c5150a8e15f2117c27b306608bc569815b05124efc1928a9f04a22b3a117c15b0512086ca0787ef23aa449c356828f1ece18b48788bc8839f02cc0e783ab0e2e0b7c1ac83670e7a151c090851702c2098421941cf85b60d0c03780b315a609a487882890436503c3f6918527b22e9a059c22f070e0b6c03782df06ce2f24386811b097202cc0e780a11e22133440e8ad3239622020e7c54929fa00ec2b88c0a816708bc1c382db05be0d9c1d680b3039e2fb21d6c22f05b6028427b8f1121a908be1b3835f05be0e1c11783ab86b201bc0b08297222e05541d2c2471f5908be2a49177039a53f4090840d1c9615541174387870e4ef41ac836702c20eaa1c3c2df06ce0e942a7803b2a1a0d640b0836705b601bc1af82690686056c2a183ad070e2b1456c8a1f0c3a2a921c3c28904360e1c95443ad83be0eaa1d2c36706b20e9491f83670fb246e416f812106b226d21d2d23f0ab2153c0b0800b02464ef403f896d04f64fea1c3c7ed0fd6461493593d9175a2eec584811b054d0cde9ee8a1e85b701bc144834327ba287c15dc2890436449c356828f82b6616495488850fde1d0c8ea86112445099631b927084a34c5c13c82751f920142117c6031bb9073633d81cc839f43c42a48051024107363a897b50d7e0b6a059c4970a9215fa047c51500a101be047827b00de60cc38782df06c60d7c1ac836704f209d405988fb00761ccc39b89e30dda27f41f6957916b604840e6826502a234acb6e40b384ea09e4c19870f039e3f2487887330e6e55b436e86ed0b9a02cc5ba8b6515fe2da44d792bb053e606a0e7d8330e1e2d5c02887330e6e1b74059c5cd04d22d6c555866b2369023e13d806f0e1e0b7c1b18359001e4c5c398821504f23f240288b5680e34db433f8c4880df09ec038835904d2023c0028b5500de02ca090c03b0af902ce82181e1156a2acc36f85d30cca46d2037c76706b2023c5aa800506ce0d7c1b182df00e202cc03785470a92191c2c18051045d01be1b3835906be0d8c16f80710686023c00287670eca02cc13c8b550e7a01bc09096b7247e02d42c984670042196c09286011dde279c08d8181155a07847bc412196aa073c2d681232372049403f802925325874090903a839f398c0f08ab515660b24556406f96aa1cf4878923f00de398c0f08ab5155e2acc55486df25dd01be91f8b5504d216b4275806f0c024a6432d807f10360474963863703c21b745578ab325de2aa2037d03b0242206c330865b00de183c869871d20dd048696392c30b660784836871d156902ce13c8b550e7a5aacb728121166216b457281cd22b202cc8788e1f25a231ec51d40b38b5a40ec09191b91176387c96392c3275610f40fb85b303c20f6c4148e7b016637920e6c5470c8e46e476e8a3a82432d5409085470a9215acb6281cd039d08be5598b49128a2d7a0e7cb55156a2d845a581e10162)))) (q (q (ReplayFast.packedGroup 6 0x6bc0a1401982ba01342b4801b00320124025815f11a5013600c801b02be013221ac56f0aea436a219c56d0ae6436a1a2c34505750e0e3249860851f38542a9420b8ce631aa026c049009601347af818d1f590576443814380920a3a06bc0fb1e3e057201bc6fb2a2a26ca008c7190d024774a0d976904160fbc00885170706124c041929b08da035c6cd4011806e513c0a1941b2d961a04a0d91dd041600dca2781430e4e10cc0088477020510ce23686390e5100dea0d83ef23ba082c38c86812ed210ccb658083003a00dc072801101be4f8cb5a824e8867135c3628681086a11b49e68629086510d678086c528360914aa2869708674c1429042458da61b14a0d975911760fe432c8244806f1b1401b846e8707506c8ee820b0e321a04bb48515261a145ca02849308da0e0c314890f23d61b142d74091851234d404893f4886319c4216442f87f210ba111c6610446076a217c66103b5108633084bc844f003c11384210cbd10b638581e10fb910860798a00883b10f405d890c881b1e0c36844038ad2192a1cac7ed11361d7216bc8351136314429742d59f320d847b842b59e623f5a14ecfd71d4e3e6a132c09508c5075606a89d282f3002c598842082eb3dc47c5817702f23aa46d58b31296e002a0b6d3a5048e05844da412ba72a50c438b86368207099427193bc812317347ec406d865e0a346d7406b827e2cc408e82910581013e1ca8104809b013c0358e65009a38c40bb8f971bf901362018e5b009a39240258e1106ca0752035c04f0806396c1b5806b1c61013e2018e5b009e39941b5816d1c61013e03484031cb6013c73d804d1c92012c708801b00da043c4568dfd054a0a7471c8e331d7e4d8c16a88cd0b664fd450f406d8256100c72d804d1c92012c708801b05320b5473883651f2e37f4081879f1ad21fe4699975a80d7100c72d804b1c22006c0488dfd00d201b40358067031205a47388e23061a249a095c2b51c62360c2018e5b009a39240258e1100d2006c095810f1bfa05d4456816d1cca0a9471c8e332272237c19288b12a360d8c0eac2d51ce105b62018e5b009638441ae81891ce104ae15a84031cb6012c095835d1b1d04ae2018e5b05e60a640258e11056a38c40958d8302da01347248e6502f2235c16a82d71ce20d8c05381f30492070c0ea82b7119637f4481946d24e90ad66c184031cb6006c2068dfd26460adc15a836f049110362018e5b009a0dac1b783651cca029c0bd8f2b114d100e026804b039d0ae61eb813b0f0d06fe7c0935e825b52dc21540a7814e3efc15c8f2f037e100c6d98f7f031e41541b2904b025a418406a804306c2274c66094b72dca414476b905d1b9a416c67182a100661f8c1eb90631f4e32cc61b81b72695100e830905f0806029c7df82b9037e058429e853b06664e94c1992f50aa2141442e4403814e3efc15c8f2f100239440c981bf274e5c148a4904b23020b4480e43b9803a4ef21d6c1b72cc10ae60df82b920b6038c4af42b9837e257c15c836120aa0ac47bf80d50322394215cc2b11efe2cc476b813f033a06fc82883ad108e412c09985ef0f2e201c08e9431004e131483084eb09ba416482e8047079a4e9c0d791f5017a035415c8fa7075e599c65943ada0a20ac47bf813f023a03dc18c905505fe2cc476b817114750ae621e8c4120c25a0c27592ac856303d49ca41bf837e029c7df41fd810207bc1de837b19dd06fe830856920bd04c600782b8816f114c9ab40a7833a02dc4fc8db1014e52dc4778ecc814f417c0ce80b71b620eb405b8f2f033a27e46d8906108065af482d81bf01260ee40218131014e418c0fe8d010ab2349c29d40a7816e06744fc8db111de3b5c053819d016e36c44fc8f2f20c25af482d8093077204c407494750f321ec40d485590ab641740a7872d1bd65e2482c963f20ad07f60fe81f71ffa47ac80e40a7816e06746d884030562412c0ce80b713f236c42018f2f20c25af482d81bf01260ee402480431cfa04c42ad94b720ba3734b038f531dae3874828884d0f3a1e3ca4092091ffa32cc10181b720c65aec0539056880700c41d6d4b71b990ac605b8f2f20c206746d889f901260ee4098904b2d7a416c0df804319463ff468091eb196506fe1eb83cb07a2417482c905701db119c26c9356816f41840ce80b701da2cc44f094291d9903b6201905d016e06741d68f7f01da156c82d96bd1ca2062c82a93331ea60de2076c40320ba03b426284eb20b22cc476b803305620f340238131037e1e12158c0cf018e030482d8dcd2b3a39420dfc40301da139c27683ad1efe02dc68c81ef081a412c6598203186e06dc83188ed023a06fc399917b25b60c449f48705056218a42cf97590f925ea2206c0b726650eb620180ed09d6416427680b7266610741d681831ca24174206855b0859103682e8131081a10b6b72905a883b412c0f78cb3040630dc0db81e920c616f4ab2440d819e00ccaa140ed824a02de201905d033a008407680f513c23dfc0c18e51016e116c82d855b081a048c207c0770169103682e83d701da3b5c073840c816f03d47bf81831ca2067407689e11dae039c010840320ba02dc03b80d920b6156c1eb8123081b1314b0444038b5a41821dcc0bd019e02dc22d905a826304ac0988f2f075b2cc476b43ab8caa230a151c0e92902) (ReplayFast.packedGroup 6 0x43c45bf80b12a0216d45c341a1957602445c780bd170243c45bf805d03420d6459d81a106860aea0d0c74121e21a1c4a981a0817b02f45c68abb06a2115c0488b8f00ba2aec26281bf014202f45c681a516fe1a0c1ac923b170e5c3c1648b8a834b1a1c21e80b1090a12ac0d241bf837e02445c78abb00ba53ec4ef94fd17160d0c1ac8b871676174c08d8289299106fe0488b8f017a2e3402e84c500a22aec5bf80b1037e08bca168a4b1d1a05ac744422f89c6160a0dfcb7f157602c497c8e8d0ace3a220d2ce7f285a047c98d8d4c834302842558485045d02f655d8091027a4ebc59d4091957601740d08b8d01222c0c3738353034a5bb2048c091037e2e2c02e81a1171a191405e85cd05022cec1c786a88503003c38882f30e6a1cfc146806d0d9247ac7e785c909be0e220dfc05d017a17342ed8b85133a01740d08b8d16060d4c0d287d4834302f402e866730662e2c37d85db170a068498084471675068605e805d30662e2c2ed96c3170902f605e8b3b069a017438381b3171660cc5c68c43149502f605e809100ba1a1c197828d0e0e47a444c8483170a5bec4028b8b306601b45c681c30e2247a444d884b273a12ec5c240bd80ba2c0c49291e91716225cc198775171a1f045254091970e2cf40488b8d017a2c0c0d081a58652292a0d0c091171a02f458186e7170e017432287030cce0d4c9ae40bd970e01742e78b85017a120c59d40bd80ba02445c68645170e22f458180bd0b9a173c14040bd967a2e1a048cb8700ba60cc5c585d31679017602e983317162e24a088b03034a2e1c05e8b8f027a19ec59d834705ca024455d40bd80ba60cc5c58b8928222c0c0d28b8703660d5414282e516764c045c2891f157501760d28b8707062e2c37e8abb037e2e3c05e941706ae226493581b303c2017459d90351606602c9b940bd87062e2c5c681bf171e0d0c0d28b87085a2dfc1cf8abb1fb62264424889b245e20548c2867117120ecc4b289690162125c5c097b30dbe1bf42ac81a1014e1a942e687210e3e21d409d8785017a034405c8e7e83430d9c27381a10b05125e058867107522224224844b0b9a11e430f93df0d4910b61d9852d171106fe0d28b87157619c45c483b32a062e040f08351023613641ac8b3b05121f6c21694c916fe0e8c2e68549092e06fa26ccb892a062e040d28b8713be36e45bf438397120ecc5c681a5170e12f426c8383167605fc5c7866d226a226c9178abb171200e45c081a5170e079437785cd16fe125c13f438387662e340d28b870b0e2e2427b8b8f091253ec5c28abb07062dfa27bc1a5170e0d3c8f0889721f62e344708a4a87672e241d98b8d034a2e1c27b817f171e1c0c1aa921d1136225c91791cb0eea2aec59e88e50b9a0e8c29c93e70bba17ec0a983212fcd13de5c68b3b0a7218340ad8b8f1f5213dc8dc983d17010ece0d28b87171a0ecc27b8b8f2436225c8e5971d149513de5c496a506860d6455d845785762cea1d9c0a1170213dc734811b122a3d547f08125024646e401080771f4a02d443f4281933a2e120d2cb8905022aec0d28b8f1606016c8f488970eea141c5c641a588ae1c644b289692a060284a9f90f107662cec55d8b7f034a2e12283d3db1495115e22b8b8f0e2a2e045818fdd17163bdca9f834316762aec08d82a70fae43ec9e196f1052e2e3222bcfdd1716016c5c68b8116061b8c8d3428197120a04a088b8c871f0c9c525428188ae2cec00782810e32241c1c78b8488af0a0438c8fdd1716115ca9f8b8e88af1c6462b86c885032e047ee8b8b0dbe003c22b8b8f0e2a241c5c28649050254c45bf4457a6d62e2a140c7411fba1c5497280a109ee14e473490d484ff12f43528583050209fc0ae44479496294458141cd8cce0fdc22b8485088e55c2047c08f262d02cec19867b2a060b7cb898651039a02cc8b744919b42135ca9e440d85e60cc4146910f09065d24b70960728d62ee443b9842860b141ca3f8378806f145427d8a71006e29d42a3950314de0a5c539936d27a629b201bc51514e20c1453986df06aa1bec28b851309f6069c01b8a6f0caa4a4c52b86730eb6226444b88490eea1c7c2e686a509424c0c52540378dbe199c51a80370e4629ac2e6899d05ca28aa182c3550a2a29c428b851309f64cac19f81a72a1a1bc42b8857314d60de451a8c4714dd00461dd801085d30f5c1ed90bc85b718cc31580d981b20c1206bc6d709220b6c20682e88033006406b42278032089a201c0190805146600c864a82430064090402b803200aa0f3c01903cd143e00c87a28a17006429a416b803205aa0e6c0190399068600c81a089db006434540538032014a273c0190c5d138e00c86468077006401d44d98032170a017c019005d135e00c8bf684ab006412a44d58032262a24fc019093d133600c881a897f00643e344bd803223da253c0191689127600c8c5e89330064b3544438032110a249c01914ed123600c8a1a8597006416544898032169a23bc0190939118e00c8a0888bb006422e42538032094a22fc01913f9111600c89f4888300649064223803227c20d3c01913c9057600c88fa805b006401640838032020a0a1c019088901a632b89dc80cf425c2ad9092809b0b6c0d3404b80320fe48b18223309a197a024c55309e1006e2918d968033221c03480670032)) (q (ReplayFast.packedGroup 6 0x101429d439d873a422c01483b3081614642c196bd0de9102e1d995a5001e0fd684483f3a84e14f21d9cf8f1fa20e7e01481811e790e767e880291e7a581c1c7c1811f1d0e268458d3d09b609821bec0c7073a3762075c5b3205d00a6014908a808f15cc84440298b5a00a40238dd9017e032c0648e652106414422d923e805300a46ec8047808e0e3c844402986fa41a4842813b07e60e7c7c78047027e03ac84084eb07665a0cab4802901ce3bb4a3190830706102483f8389019e57b2075c3f31f1e00c41be9069210a0e7c07589730f1a5792075c3f31f1e02241cf837d20d2011c09f81ff0406033c828908d01d6117c84143f38562011a1cfc04716623bb47c78d931e1e0e3e06d895a87170824a91933286fb0df4732804706ca41f40c882b11f1d0df602380d512b64222075c79320fd011e02391b91fa203ac2d692bb1f1e060cb728e6481d716b41f983f4819f41a40fd838a808f3f4406783f3098a13742759085210204e402383cd16623bb4019840b01d637641be88270f090e2e1c7900a86fb42141e680471fa204e42ac92bb21120e7cb72838b1cca101420f968120fe1e343fe837c873f4aecb72839e871741a47768033210a0e2c84697a10406438a075cb3109ba13ac8408fd107e603ac95d959d21123994b5981831f1d03ae7769085079a1314b0480e701d650a47c7440b89ba3f4420592bb266a3e3c0c193331cca0084b39440b87e613741fad089007629a2067c0cf018e03048418dd92b3a39921f9cb3118f6314c77543eb8e360a6412343b387ae0e04a319082873f39947e8906903061bd48458f8f01ea58348428fd1014e021c01881ff019a341c84089732a210e7606780c12112420caee8e64871f41a469e81f503fe080c8179051211a0e7401494788713011c2e0960321010e061e683d321020e0483f43839516519215fc2ef300e0afa1bec37d07920e42109c3eb0aee281a0dec38108aa1674b3085bf037a4ad40ed40e584260f94072801286af085422043538ae6330216bc53d2135095e9d391f5027e59e49ca408f81ae2f82015c08f080a150452b802b219e287c97c92de811f0a5cc198a570056023c54c83f30cd20b5c205825708262a0a047c02b080a1a1c1a9950d011e100c868435394ae0fcc334802b06a6102c41a889b277204f4350853286a729a452b8a6b2a1629d462e886284af205442d9191143d023e2558e9b039900ae202847908fa11fc1ab874104ae2994047854700a200ac2b4847908fa01440158a59286260f2047c47f04ae299404787771471023e23f825714ca287c9b68a5d06ae101423e8867145230640478a6084af0d5c23f825714c21b7c981847f04ae313c530425788fe0d5c1a9986704ae28a21a9c47f06a6296420293d508f90d5e23f8a6306ae60cc530435788fe298c1ab87570e360464785435788fe0a5c53243538cce47321a4c24108b222ba199cd9d1b06061c6de428b81ae2a1a113c7310e66084428f81e7034e0de210cd2a706860a2423d420b8806427a0f4c34b07ee056cc3086b70d561ac435c975083bb18ec11341cd8aea00ea0cbc247235d0656a1f95b50055035e0ca85911632065c5ae81cd14ea2fd4191816101ae2fbc9cc87eb109260ccb838bf281af0c8c0ac873b2dde0cfc06b8f8a839b065c5ae8b190c9229d4145858b1109065e08c8bf50c921cfc58c81950cc2089453a828b111a22140ab922f23f255c45d486d722c62b545f796f317d1065602e8b1914ea055c0ca8bf502322d740b08323067e3e2429d84031f1506563748a750652189208cc333069204640cb8643027a1c1c42f889b1096216c0ca86e10bb6165cbba8c66832b04f4c1980a102321c1c42f889d0f5a1de444b91cb113648bc40a819714e218d41aa8ad10346055c0ca81cd28325bcc2af8115174a12dc5f284fb201d065e08c813d032e60cc05093010cce2f7453598351136225c44e8815245e472c3bc87ad0346055c0e6941926ca44245cf84b70d5a13ec0ee819506ae2b320eecbc1022a403caec8bd928a60b442db4197827a04643338333306645dc980805d17ba1bec3ac889723964b3c535411986660864208865d01421d4c1a98219066604f4c19838317d6082cb8b815717d61becb858759112e472c56789ab134e10f420284b10a622f1425b86ad0712506c5f186fb0eb222743d68779034604641ab8195221215840cb812f0a06031424581ef0bb207740f4904087132fac37d970b0eb222743d687791132212444d922f159e26ac4d3843d0b9a1c8438f813b0a06068c08c83570ac2065c48780c5091621d45f1420b9746055c105438388220cccc19873b282244e4123861b048e5c5c1c195b52b4a14a21c1d08b1e0e05dc7f593a703ae24f21a9c21914de104419987510d8e287c89c93a50e76035c30d9721240e295a06bc0d70aa50d36a1f95b50075091638b91fd2822091a008c67f0e7a1c642a583bb0022243c964824508990b2654e8a1e850350a44624235846a1062117c1711f9906fe054844482232cc41308113022213d403f93308123024451541a596422c520d0c53307ea017205ecb2908a62172048d0f51475017602e868701222e3c55d80bd170243c45bf80b103422e340d280a10956121473f94b7247e4dfc88d41a5812206845c6813d16762aec5c780bd1702) (q (ReplayFast.packedGroup 6 0xdb41b382a305b650c41589171063206f216dc27b054600140708215035626fc2ba836d06ce180416d873f045208ac88f918d044a11bc14a8685097e24ac5b842db86de0d9c2cd8d0c820f041c7a242a3800a03840d583570aea0434089836d06de0d9c4ef895327425bf48f8876d0ede50c430086bf271e08e421d8c79005728c40158a9d06a223f2015c02b00b9090683590990e3a428a0fec1ef162907e618c8295272907ce0b08d9283df32bc47f416fadfa100cb80413180520b4c6ef817b1de504360d5836d06de05bc0988367233a04340dec59b214104c61b3836f06da01ac0984163880603a2086c367037a0db41b7806b035603840b1810d004202d478b4163837a058c1b684031b2506f60b1836d08060dbc0d5946b057a08e4608416386de0db403581ab02c605bea35894f02c1058e1b381631e26287c0ce8a750e0e505c78b889d015e50b43d685450332046c533416386ce04c64ef923f1e2d042670483511b4d041e1689034820b0db4014404b8cc2012a076c11d0246130407b87a881d352dc07483c281d70b6c22840e99b6a035405b94ac819f1c4c00e87328197007450640bf81aa05148ce810f016f008405a404f82de5d82014c029008e0df47e84047805234f40238e65018a02fc06190831bb24144845856f2112090434a8348808f52dc0148dd90196420cb72908a8053011c84280b7211615640148f3d02623bb40748129019e1314264908101d604140838299048e013c83484410e6d013e05b8047009e4aec2ac80291e7a04c477680e9025203ac08281070532422c12380cf098a0d944de40eb808e42140148f3d019e1324840804f21060f5c0988eed025200cc021879d241203ac83482a303ea080c07640eb80523cf402181311dda00cc0948047210a013c84183d70f3a482406784c92102131405b92bb06de029c10081f30821033e0239085016e013c841908b07ae4aec0678e650ab200a479e81311dda03a4094804303f203ac3d0882d0a1a064c173942e81d700a479e804302623bb409480e9008e421405b8559009e420c1eb908b03f24aec0678e65020e064c171942e809f422c06780290dea02dc2ac8109009e42041ef8047210a00a479e81311dda03a409480431a7a038c6a184ad0ca6101407584c509fa4d5c1de96c522be41fc1bd867903fa33bc1c881db01061fec0a587a120d2041c0ff92a1045a4142075c04f21020f7c08480b70ab2038c2568405019e39940148f3d02623bb4074812901d604140c6879d1f1e1e3cb40841281d702dc2ac804f2102350c0718047210a00a479e81311dda03a40948043037a07e4b27906903fe080c828869b2119013e08480cf016e1564023908500523cf40988eed01d204a402183cd0992422c0fc839d01c603ac83f804f02c6101423a8f4f0ffe0a6441282470e3614320b1c0e323ea12b2027c047210a00a479e84c9079a04c477680e9025249dca57804f080a1784be4908c8213033c0148047210a3cf40b19081099210f40988eed03de1bd4071908b016e15640748129008607e4075907f0212202440387991046041408383eb0a1907e601990e30e3610b20f7c047210a0f34840816388a6422a067c0cf211503ae1f281ee819f011c84280cf07ae5b9484140cf816e011c0fc90812dca420c95d955701aa011c84280291e7a13240988eed025200cc0218f8f285a10f4a5b8dd902c60e0404083e9211a02d401180cf0efe201c8c080eb075d033e1d680ce8703058c0988eed00523cf40f780e90252010c0b795ec83df07bc067814b010507e605b804700523cf40fc8fd125765af41c741f988ce50b20b1c0291e7a04c4776812920fe10241c140b7816e00a40fc81630de907e6844908b0ad2107a0dec047210a04c41eb83d307b60f34841907f211a420400d84d720d200a479e8d3d05a206f481740b7816e011c84280291e7a04c477680e91a7a58241eb83d307b60f341c0908320fe4234840859d08aa06f481782d120d2036426b86f4816f011c84280291e7a04c477680e90252010c262908b09924204082879d03f258646c280b7210507e60148f3d02623bb40748129020a1e844168047210a1324840908b098a018428881f91fa20e7c83497a103ea102a1cfc39f211a0eb6100836f20a10e7e0148f3d07c628f4732818d03263e3c83e9675211107e60ce8047210a00a479e84c92102422c37a818108ce4c6c7c740eda05e42341d6900a808f0e7c0238fd106fa15640148f3d02623bb4094803300861bd40c081631f1e5adc05381f91a02011c7e880291e7a06047c783f52106422c37a83cb07a24204076907e83f307cc0fc902f23d6402a023c047073d1106168840a82c704c4a5b8162885b00ccaf69209048e1e74b36439f80523cf42168fd103023e3c37a839f296e422429e83f3227214ec4c091c50e9a4e34b9f977d261d10b628298331fe5107e1f9853d001e1bac123439f873e33147e8439f883e0e7c7c7441f998a0fd2209cdd92d6642221fad08b2d7a0e7601486f4826304c47c783f5073a03547328029031a3cf2208d08d0817456c81743f5a1120e743d9908a826342241ce80ef304e04c4845967513b90e262ba92f08263422c1ce840b07124204274839d028a34f40988112871300a41c483a310ba0fd2205c569211102de05b907e8767) (ReplayFast.packedGroup 6 0x5fa206fc56f048d027e6c590b50792430a048c2f304f60cec1bc8107134612f400b835b0d3a0a340a2831d25e2368201fc64f014d00f613d832f1061005e01e8405002e00fc25e92a706c20d9413d865517be072436a824f01c606e466082aa807b00f401fc67b04f66064048403d82fe60cc01e8b5b1556005c9538361091217342f6803f16aa214442b88590ce207844218775102e1dec04f8b3f273a070c0e4409f81be05fcc19803d16b62aac00b84bd254e1c3c1a1867b091209ec42a86530d4611e40718cc1280604145a3809f1fe10416058918e81bf00f40bf8a3a813f0ca426397bd15ed00f600b84bd254e067438783430cf6122413d9833007a027c42a865330321a8c94885cd01c63304a0180df020a055442787ef0f5a44fc5d040df8512086c06f410594fe2a344968a2e813f0a2401e821b254e0d0c2449833012217342f6809f149e037e33881e103ca20e4be5409f8512086c0aa97cb172633945c84091802e12f4953836504f61a9439b89212c4e43c4503403da54e0d0cc198289007a0cdc55e403d8512005c25e92a706c2067438783430cf605fc244827b3066194cc0c86a30bfe038c6608a1f2806055454e83030fde1e9c0be809f0079005e088817f3066037c5ad801704f602441bc8aab020a1b943df888d245e00fc39b801d09dd00fe2e685ed2455005e00b80df022205fcc198b5b09122cfc32486e5155619ec13d86552fae4a442e6803e81234a9c1ae8090820b12245a940df84f6041406f411184f60416190837901230be433d827b0121037e10c801702b6037c35a87ef23aa068206fd83315a502465ef97d7020a037c221401784f619ec32986a3094a60642fe814306f20c8438785ff093e049c23c92912f82173400f854d23fa22d442a92a7068605fcc1986871ea614f42a7851b09da005cb4e8111046a31540a88d1f143e28ec275821b1bfe07f43f6809083fb287c8c28815245e287433b80b127b211244d88e81079a09ca0fcc6c71b9d07be1b186a6839f007c28041cd9bb6255a082c2f3020906f60748e5e81ef01bc07b41b3aa060912038c71700e104ae39e812a834b1cfc75a415d880614f2099c4030a7d04c61e682e8821315c40e6410786e200ac1b9410584f63e7207bc73d0fa103860e78e5a808f25747d6402b808e05140159412808f0db41b7836701ee011c11480e122f23432070c2b103f1011e07b804700560db4070836f06ce041489c9833035e330409f932b001e09ecbac824102122c547788c78820b03dc1b7836720d60db4014810501ee011c1b6836f06ce04c40d282a1020e2c0491d800527a22d52083c2a1033a487444e87ad026640d408382d103c250c40cc8b5523ba02c457c4133a3d645e4806802703624e54a5e8f4528ba2c32098c0470542041407b80e106ce0a2409881bd026607648f59179201a009c0d893951e8a05743ce87bd297904ce1508133206a041c0fa81e1056250c49ca8f9b004217bc05a879f1ce21f9417681b3165e47740588b0a837b48ec002903503c20aec596415d854209a42f7884d25520c9c3f6827b1b6e2cca098c0f706da0dbc1b381a4820b03dc1b6836f06ce04c40ae810505920696103806b020d05761b68029008e0a84995800f153d04c607b836f06ce41aa07bc36d01c20dbc1b3813102ba00a40d282b1272a008407b80b50632409c7c28e5b05fe097c55541a586ce0dbc1b6813102ba3b8479a415da2f20014114923b0b3504c6023813105420412098c2cd059e0db41b78367021a1a74114835522f20d44553941f05623cb2086c34706a22aaa023c047005603844af404786ce011c7794109a27260cc16381fc808f3a641b784f880570d9c070836d0056011c1158403223e0ac472940478056100c086836d06ce04140848f13008e0b4c4ef8953247e50c40b089c0821300ac2018367213d011e0b7859a805703841b7836700563b2c13a815d046e46340de402ba1b60d9c2b98215054600ac02391f10261011e01582a3042a15cc1b3804729561754098404780560a8c10a85730aea06ac086811306da0dbc1b381090dee04c439e89df12a648ec095923f008e28c40d28f13098e431c1e28fc31e2d06960f781a5214504c60d5810d02260db41b783670b3607bc1208b14821315cc0d5811302de166c0f790df162900ae11d820d03ce0a8c2ba81ab021a044c1b680e106ce00ac4a98109272a009c0108983016a08e4c168131143e29d420e8f0a821308340f382a3042a15cc08681ab01c213c459483dd0762596491f931d05c500ae8f5820d054606ac086811306da03841b78367286200aca5b942d016a277c01189830262042450f402b854600ac98e943105c70d9c78b402b841a0a8c0d5810d02260db41b3898304f608e401586bf0dba1db40988c2314ea31f46b6402b821a08e413d820d03ae079c15182150aea06ac089836d01c20d9cb2c933f07ba11bc015802885b702341c342a386ce447c1b3836d042a08a415182950d8e06ac0868315023215040af808d034e4cfca2a42a386ce463210ac57303560db40708367042a26fc15186d90d9a4b2416d938506310a8e10a81e701c206ac4df8357021a0db41b382a30bd60b6c114911f231a46040eb86cf052a172c00a8929011a00b216dc2a306ce48ec0de42a381c208540d589bf0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c8f891fd0c0e0d8406c86bf00fa30cc076843683830cfc05940d7852e5044c199311048e0cfc16f404b8096504406b404b971e2fbc06b833d0c8606d42ed85850e7629d40ac870115aa213cbe587ed0fd62fa4bb5880517520a4434086cf009506d608c81b530662d620dac235306629c4191972b1629052e84f825d1d1104a619d8028807b04a401e8c27042a052ca2281c0829700f4094827b1b420854613873f014225b40da8538826b3a540c38df6825309ec146803d1b420c743528d9b001e1cfcb0382c12ca60b6426f935f266a4c6c3ec40f18f2a106a024c2f105de020a01ec03d009203c400783f31e4100f602480f1000e00f407cc17b0241001e003855081e3012414683592aa2041c3b4955b05e2014c04184950a9d01260fe80490952126c2528c270aa61482024c28d044a0c7402482ef057e5b844a7404981e20a34112831d25a200f4231808307be125402440f185e21a740a29252807b0a3401e910f051a00f4160814f058a083c249403d829200f4249828d29860afa01ed4c3007902a6a5b8d68809f3c4c1b5802906ca06b4015804f015228ac0788ef3054a4034107823301f102a6114828d143e08ac3c48e9e809f052c015836b035a0d9410482ef03ce0f1c1798299014e156411980a91bbe092461180c9056e3bcc094946d104a04d484c82131e8a4b447cd95e527f2013a109c11b0a1104d628983ef0426351a094c135025242647a28513277908cea5b8a1f20223a7a104cd41046652dc50f8e9f04124042119c2491522228c50f91eb19563a7a113ce9f143d04b60968d68840b12343524185830a0a720e8cb311a35027e0a5809e839300ac053414381ae304a04fc36506d6027c16d8142836b0ab420b417b805601320b8ceaf1be205ec0144143836a027c1b58365005603e40b041058ade4bc207cc2291c0d027e0a194b7028606d422e836b06ca00ac082809f2d5e089a04fc02b06ca03e40e8911f040a027a07cc14301b605c40da845d06d600ac07c82fb0be255aa082c14301b605c424e836503920b1c0db81051e2d07260e8836b06ca447c01581c9005208161698811153907261b2814301b605c424e84d7036a117480c81c91d965c3c2fc84030c62075c0118e36839306d417d417183a2050c0e481b506d64064015820506d60d9488f817083a306d41b5913903a105c6014958902e1089eb878c2c82e328c475781711281081606d838908ee02b4010810f1b2507260a1901906d600ac10286a52fda118c10781c8840b050c80c84bd0f5507460a1901901b60dac8bb82051c7a02b20a1c1b505f60dac0a183650056562404f8a91287a5c3c1698f1c836b06d403c820f274e0744102c36b00561cec0a191771fde02b20dac36b005208249d3820f00f20dac1b288a300565ee4b1794b722ee08940da41d185ee08241b5836500563ffc88f94b7005206d674f8a9c82870dacc1988a305f502a61b58a912fae135cb94409f86d600a2045d00920020a9483340819daa3b3c12d8df6809b0694112808b009a020406d962f2f72027c114937d020e55fc7fa8142813f0694112808b009a020406d962f06ca1cdc10883111636443c8f594b7238a5c5ca3c894303ae17e422e81e7024e0fcc173408186360c741b28236809b0694026822501020c7414a9395023252dc2a088d2809b022c1128081063a1b3c14a939509aa5d2439f86c7107a1b6418d83652966069433080a9097e0d0401691eb013e075c1cb83fb10060f8c2dd8609009a524a04fc07d042252dc46983892cae0ba2040c1a501b60894b178227059e020403e8211040a074464a9827034a52dcbdc808d0562022c06d8225238a006418b8359034a02340af80fd238a5fb433082252c5e1cfc05382ff091e108c0708ef904661a14bf58421013e06d217fc5790b4a0ba61ea82e8859f069406d82252c5e089cbdc8661296e0ac48f58b1b0d3a0b3c013898303ae324405081e7078e0e64174c0a71df203840dad077208606d439542e7814e3be481f90b721aa400c74442cfa8520692113c14b06ca083c9be82fa8117069406d8225044e022c1b2943d26fa37ccb17408b834a036c11282cf112a58bc045831d2dc60d4c46942cf829a069406d82250e7e0b3cba4831d296e47ac1a986c70d9e214c6c98a2b143e00a40538cfb054241da167c1a501b60d4c8f582b1059d089e0d280db044a089c18b831d06ca0ac4b17835323d60b3e7ab903d05a241ca113c1a501b60894113872d02860d941f3943d180658ba113c2950d9e1b1c0d280db044a0b3c173851d28ce089ca5b962f16250b9e18781a485c7059c50f42cfb06615cc29e42cd80f2381a0d2c2251e1a06942a090da85931f2c72d42a3854641e2155c32900510a8e01482a11e1109fe5488359045f5e5c9c340f1a2ba4c8c078831882eb5adc474416982ea05e40b4822e80cf019c7ea4273929e097e1508a2a849f15b486d424588065432120d0db02320d340b08f071f5a05c411ac33f0051086625e803905f20bdc10c84632ca6085210cc2f908c609fa00fd833003e150210ac03b0b05081e06880c91bcd07f638b953e83cb223c37f84ff0b3106e60ad94210343450444291f9061105fe01b857c82fb09ac1369208809b194c026415183c2287a088c65525262f7c2ab4105a9520e6c94e40e38232) (ReplayFast.packedGroup 6 0x20d44198815103e112c26584d1015e031409781152b0607246c742d193be254c91d80510cee02c4168834b02b639c498d8f9a85a32aac5aa80d9169224e45af42cf86ee1cdc39983ed257108d69be809e80a3254c02882cf13be08d41b791b91ca50a764a9829c859f277c11a895308061db414ec36f1b5a058211ac235285a00ea0a0d335304a4cca098c141053a04c486542bf85a20b141678945057d0dc62c7818486df06141a9d4311e2d09461ba95571d3d08261048184849f0d648c6420b841642820ecd4b71fc5053e0a781ad225906367d68f5f031a3a320c5c2f3020d053e1a9824f198103ce69090da819b03cc4a94061813e013a02cc06105420fc4281805881070fbc0a78082811f2cc4467405f8e261cbc00790e521aa131438d808f00be011409c90dd1e0a029c1ed81f700660334871408f8e6e0e2c81f405f8e6e1c4c397800f06c6439486a871b03b2023c02f818b213d023e262944521b603942758f05218a17ec49790b680bf1c4c39786ed001e4354262871b0142017c2be82511056208c275883b011e0d5439b8363213a423c0fb81d9100e43541ed87370e261cbc262871b074616cc42e85c90bca0ebc1b18687087a0da4251923f037a3c4c735404b80961d2a0cac04b03290db60258d6c82d7012c0b54367809628c2039c04b00e50576025815c86af012c5214133809604ca1a6c04b16f90d260258a248683012c51f433f8096284a19ec04b142d0cde02588d8865f012c54b43238096305218dc04b17290c660258bba862b012c5bc430f80963022184c04b14f50c1e0258a72860b012c54643038096298a17fc04b14a50bee0258a9285e3012c46e42ef80962b4a174c04b163d0b9e0258a9a85bf012c60f42db80962bc216bc04b18550b4e0258ac485a3012c5fe42cf80962eda162c04b15d90afe0258c1a8577012c54242b780962fc2156c04b17d90a9e0258ba6854b012c29f40c981924942151c29500590a761ec83db1d0d0a5e159897b00960acca5b886b166221cc78980b5004249c409082d6850f516c91f8a9083e7051468794132f5103ce02581f30bce188c2a3936d21e2540c38b873d00560d640d5836106ca4b241c680f330e20a5c1438b29288e5e1c60382c1267e09040148a31053a0f8415142878096151c878936d03e60d9438b81ab25920a5c8be85e7071a61c421d83a3035a0d841ac802b0c66540c1a18115272a03b403580210dee22542d1828700520a7602581611462055c4a042878482151c9b68a3b143e29b41438430852f3ecc39b9841272907ce1b085730aee1c5c39e8359006e03cc0f9429183da5c147a14245823e4c6c435424180962bec58b834705762a7a045c08b07f9018e03189ac807b0cbc01e4235a5f250b42c14233a1f65bc2109c04b0a8a05ac0e082130466314c5988c108467084c104968f2e0a05847ad8e53062608ccbdc83650cc241d4168903f22d24602119d6e11821084e10482b11ea65a3c729420983fa00a47a982091cde5e0c4778d8e8413516c78141fd8642300479c40f380960654a56800f01e5070602581c102d6079e07488d28383012c0b581d11f5203a47448b310322364c1b0909e80af023418681a48097012c02b40eb81d64be20dac3ab0dae1fc405641b386b6041a0cbc15b30b22214a6b86ad0d5e502c298416f9b1e4c6c75c416d89721bfc2c39351077d046612381a31f99012e08c804b02c2055c1228fac81f30cc407c4159a63603a20a1cf8d1fd504f61589487024101963a387490d5a1abc3098065060d043606d8c1081c72b0457383f70752130caa940d7966203d4a1481cc81671064764405b8a7a015e025811902c25cacc198196809706d402581190871012e02b804b14e9015e02b86870166038ca86803b021204f4c19833f2e5644e41a6816107420fbc18240578166038ca86803b00960424c19833f2e5644e40a1827b0d4a248402d80568167543407185692e560902025c0e32e560a5ca86840326da04f402581b5067e44e406b404b80960cfc0b7404b81660a5ca86840326da0d3409e816100de16440da98330366479c084860100960e840b6404b8c46012ca868403080a15cc1b090f316524e540109651152102ce14b950d08064db409e8161306601bc2c881b5021a00ec04f83610166180486f410da6da16442b880511b521714b20816c81c7012c1d9950c81af2d4c5888bd902b22b32025c13d0096035cb95810d052e070429b80e283830a5cc198161032f055c1d2415986461f32086c297021a465459f410dae560cfc89c8b05064600a206bcb8f0096043409e80d70a6e1d3c0f38a8681af012c0868be12d8660cc09e8a7502b2065a025c13d0096035c086c13d16b9035eb9580d7021a06d43708585123a1c040e089532476277c5c08b55167212e4a3d842883832bdc1728701123a1b842c283431556247c5aa95011702046c25c86bd054d043614b80d715ee06d4c198247123a4db408682e516aa247c55540d78b2206d4c1994f101ae0a5cb77824726da4bfc5aa40d981622d22025c13d00960a5c06c805d0382079e29b978a83830a5ca788591036a60cc123936d0c0205840b685db02aa3eba0b6d36d02ae2f8c2e88faa81b30a5c2c881b530661ceca0886510cf609ec0d9869f076a0fb406b8b81038205b412384ff26da)) (q (ReplayFast.packedGroup 6 0x9340b381f10846017c39c8acc80873b2c26e870f2476261c02181610e7a014402d80a10ed61a0c0839403266616ac17b81f1004e008437681d70176033c015809f05c5033e083944500523b741ba805f0682039439c40439d96010c26e870f0ed618cc953923b09460504365404386621c3c3b586830c6648ec02893a3283e0c5c98d91c50db2033c02d8107008626b2067c72f2a2e13d200ec01d06d647d49d39237019d08ce1a882c501421214169422780b636d20cacb311245011e02381d50aea0cec0ca4047805223bca5b8046843736b497941e3852e0766b5b8374830b035405b939482a71b040678cca80230cc402581531a42004411f8a4704f60cec54a82e704ee287c3db8a2a82a700ac1af83691d3a004411f8153030a2a5417380710c8a28acbd28a1e830b00ac0f14153948e058475c81d9030900461af802b00220cc451d823d080e05847a540118096089c38d8d210df60bf40a986870021054e190826906be00ac1a78fd704364f8444b87751a8208cc357834921f21d140a986410b26061210dc34f072a461410d91190306098a119d3e1112e43ec37d83212d9a0c0430c968704f60bea113c04b04ce089c1a7836906be00ac7eb82671d3a08cc0d182fb05120c841a7839510b609a441b86671332225c0a990fb1d720c04309868f08f20ee415a423380560d7c1b48e9d04ce0d3c18796e90676225c534823305d1099e1a7833904ce0cec58a426786420d3c87c815506720bf40388a2a80230cec0088a1e847f0d7c11f871704ce1daa11fc73d00960d7c0158371047e164a133c04b0e7a0d7c01586230b263b040c242279a420cba100c14f08660074282418f831e3d7a040d02b01020a8472a902304b6411a0a5c2a11d5e27da08bc02b044d034645991348093428474681931ebd010e02181ad06ca014403080490a26053a021ccc5029e052c179800f06d60534a09826706ca09c41a8814d2826029c6a090952146351c08180d107b208047a280432826029c08b8c951352377a13fd4b71e2d09c6053800f0d4a09fc14e8d41212a428c6a3810301a20f64100890512123d1408b8270853b003c2cd873f27de459c14682d909be555cb5a90c706aa0bd213fc00f029a1cf491d952721e21c5c3b580ed09a650b431182af0b5214948518f6103263a3a0a5c09f029a504c1b28cc101aa287c053805b0295099e1f7814d0e5a14aa130cc990f21085e6bd96bd1a3d073e179809e8107085c0e784a10156020c2c14221820e01841ba421da2f252cc1ad420b84922a44a8d956680bb1d7c8d6805c8413234ca1688c883ef0c3401441e5a3961dd48f692d4837f253c515419b9d0a156c73f4147828e299a038c14714ce066c389809105e61cf498b801d18e227ec13087b900e2603c25741b38c8a190c15d419b85e60cec0d941999476287c0cb82e682b319849bd81bf00590546083804f06e9004651d8a2b10d20d9c0088356823f047c197414794760a241a38a1f0436056c7fc910a825f287c1a28a3a802f0c1c00b8a3b143e09dc0488129921628aa008c307064a04a45aa80110f4a0d32008c011147204bca80884114d104be51c86e314ce1914a9840118e2a1c6c34392e5002229a453381e529a504a617286e302a24d0208fc3050ba62cf450f40c5a47e516c124405594e2047c02a8331025e047c094833100aa03141348147042605ac5e381df3079051e19881a5009a52dc1bc9749266a1f62062c64517a6068c200833100520ca458a8483182e1b949c0888d111e212c3bc85610906305c1348689090e165c5cb81c30441015609480c506a2047c112873f05ae5ba4383889b113a48bc3bc81472e92120c0a983232de60b7c02a8bd30346477c8908319099e0c6a02ac11f028e5d240a98299018a0d4409482d72dd222743d68899103e49ac3838331067a0cfc136826b0cd609a40ac81f7042606645e386bb023653a4268805503360f3412d8e4305b907deba48331034a52dc0e4c13d0fb1051e062835102520b5cb74889d0f5a2264935811f066209a458a8285028e05640cc81bd834a52dc0b48c530fb1035e0b480d71b0d06661a8821302d62f1c08d921704b6066c0cc815303790566198804d0356084c0b58123307a2f1a0a3cbd3048e01348fb4129818a0d4408f8269066204549c5835917a6091c02681a31fa9047e062811f0252055410d866b028e21f491982d711223f1a094c31508022dea08fc0c5023e04a45ac412f85562c52094c32710ce04a458a411f818a19ac18a821b069605540a387ef0f5a04bc5e981a3228a0c64882811e825f086c0a387eb24d60a241a5812f04b602c490b811f063104be10d81470fda46141a5826703c20b7ca80897d178d047e8788bc6818b0b6c134811f0662031408a938b06b22f4c1238b15223e09fc0d193db0652054c76c411f85b62aac1938975273104561ac805081c70d8c05340c595e6087416d40af801e040a028c95313be014477b829d023e4c6ca168eb880a3014491d895313be02bc6d6876d080604bc062811514bd031605880e3018a2a22097ca1f022b055c0ac8e531f522dcc10440e38162251453c80c582b23a22057c9df00a202bc5608b490696082a057c9df12a648ec02883f705a22aac573890515ae24240ad866f12b21c2425c80e3075236e41bf83d903ee) (q (ReplayFast.packedGroup 6 0x245f59421110a47e41ac81151b5a055c8928531096e1b24123821b174501960328b5680cf019c5f7406582b6001415681a100c900161568005064e29ba002ca6f16ae0ab4194832100ce01fc59a8115001236b41ac8247163a4bcc0028b0707ee231a03fc06727162fba033c70706aa28441564035876e172a013c03506f10096001804c80130d64021400580a211e4002821b2776002491082a521350026b23868329420144a5b8009005603546ea80b508da00948fa83c080134bcc387964700a20a5c99d90d900ce0282002c00906a20014a16931b052d00260288adb00fe2b02002c05129420014004903300fe2ecc5604009975e2b6c71f8c04800b001400481ed03d60924013822900fa52dc9dd811d052101fe24294a100fe60ac3b8822f0e2e2fac21e93bb057e1b7c04380b11cda50b4122408797d62b9c5558ad7051205b203fc485087a18cc143807f22ce021c83d8e6d01620b145508329143d021e242807f0c66459c21e805106a208cc5508ecb143e0ca40bd811880ff10f4143807f155603649dd8e6c80ff10f414393bb20f639b405882c500df0c9c50f405982360c22022d5372d4a051a01ac003020d005634e835a801b395c150843e8007003400a806f06be000cb5b8955247e008404a835b024a1cfc18e823b04ca11844b54003802a00341af806f0056011402c800306b6040ca43822d286d000e015835f0052033c072800d00de0d8c0018b3106b609cc75e400386be00a4067800302020a84072806f06be0d8c0df835a8007003401a800316623bfa01ac0cf001a005465881f516623b42001c04503060304067813700560d7c072800d0b8201640378363006a3aac78380f501da253c96891b91a0e131477d83cd00fe06a46808ca10f6a000c17280b111c501fe03b807f062615641c28f0510f6154c31f8459084a0a0a02cccd9030626e465e4045819e00ac71881370b82003400a820d01ca0d7c014827904723b7c6c191eb1c9207d40228e7b19363a145988dfd054201645264045819e00548f58e4903ea08e46c1802b1dbe09ec718813701ca0d7c01480351bfa0a84a3687df0b82293417683cf07921c6c747946f1ce900d6598800d802a0d8c0158279047600342f48035030e011463496b71d8901162c991eb01c100d6015801506c60112006c02b1e46005411c8d9d018e00c4653822d047609ec13c80cf1da603941af802900de17a42c985c11c22021c051878d0f221e2c3fc87b10352156401a81b71e5a07d492c83c7034e0d6c17e800d1d32052417593fb08b2029201ac35f0052033c072802b002a08ec65382790bd2164c6b482391b3a3c8c0638e11010e028c3c6879b01ee00d4769878b0f6206a42ac806f013200b43d783ff0aa503de07380ef24fa3a6204cc02b019e3b4c79180e5002a08e46ce80c70476329c13c85e90b26384404380a30f161ec40d485590f221fe43c685c1006209ec1af802900de03dc92c83c7034e0d6c17e800d1d320524175845927f500d601580cf1da63c8c072801504723674063823b194e09e42f485931c22021c051878b0f6206a42ac878d1ad21704018827b00de0d8c011809901ee49641e381a70aa6119422c8d7f0aa2493c147803481ef080c0fa8f61249e3cb2052c3c7194e456425a8f4d082a0f247a3404599623bba01ad3132531005607280cf06be00a41b1802b04ea09ec07682fd00ea00542e08045014a04dc060803501ee097c76340f79662061c7934035805200d414f81fb06561fd43f087bb24b20bb407b81cb28860f1c38d85df0362164430597ef208902960148e39053e0cac3fa87bb01ee510c0d897ef1c9101160148fb5053e0cac3fa87bb01ee510c0d897ef1f6d0056076822506c601d439f82fd04f609e407280cf06be00a4037802b2d6e02d4a5b831d043a00540108085012e55843f48045014a0a7c51540a59f6a031c6e040458552045c0b38fb51eea37047fb8031008a04dc3d886cf0d8e06a40c085591e4e404c3c08f192fb249c408e80a509d65d640984167853e0cac3fa87f70f761e3ca2180a31b8d045e3c587f301460cac14f8dc081ef0a7c0fd81c681db01bc1ad40e586be00ac0728c7b085652dc5988d6881cb03941af8029005603b40b581fc81db5adc01581c901cb5adc1af802b01ca3bac6cb841f18a600ac3ec40e580560d7cb5b8b1b00523ce4598841f0fb1033e1b1802b019e355c59880e4819f0d8c0678dd100563f14a5b8e5b03063e141b1802b01ca033c6298dd0819f0d8c696802b1f8a01bc067855901ca41dc2d689af20ea5b9472d81831f0a154c227845901da0c4c968863f084a076a076c02b06c626bc83b806f0ab23f1483a8d2d2dca396c0c18f850aa6116407284cd0d32109496840e59e6a3f1410f81812d6e3e12067c36300563f1406380e5019e06a2072ce6716623bf2067c7b10f1657940518f85010e5adc72d40cb9d4a3af205dc10700220dda02fc19b1c61010e021870f00a25ec2021c70f0ed61a0c02f8043019602ec1b5816e8197010c387876b0d0648ec08393a901960dd407b8d8e8197041ca16809f022d02ee0288011254e48ec00e837680bf032c0c540439d961cf426e870f0ed61a0c3198623254e48ec02880a100b6261c021801d288a4be4a468e1f023a03b40138021001e1bb40eb8011059e) (ReplayFast.packedGroup 6 0xf45158057012602342018e07049201f445191eb021e020202fc0d9002600f4112911f231a25c4049802f80d20884083802b0105004e0348a1f002600f451582250e7e036402f80cf024a076c0c181a7005e0a9458d98732c6e47acbfc808080bf03641128f13002629a439f802900be041c0138003009a47d49d380a700aa019c04d8d0f01b6257c05181c50229028e053803d1456089439f80a30cc2458c072814b18c9028ebdc8ee9090e0bfc9968a5481370364013810700064e9c03380a700aa47d4112803d14560924786951b23d6067c04382e5258a0b246f84067807a52dcaab8e1880bf036401e97f900be52dc99d822b114652cc0018e0680bf00f4bfc964f185a03641128f130026020c00180e300aa017c06086db1e1a116403390da810705046c7405f85c229a451586e300be0b9c08f945310da173427f941b0611017e51586e305c219ac53482852e8a017c27d8e4f28d21c8ca0d8a8e80bf1c0417082b500be038c12d929f1fd9004e534803d00d2287c00980832ff230b405b80b92d160c0c5328c8114c1020e0348a1f01b229a408380270006020c8fa81b1014e5a2c02a830319022992009ca1f01b200f451582250306069c8f594b70026076c06c8029014e009c0f98cfb0542352a009c0d9044a069ca5b818300d200f4bfc8c2d041e406400985530fb102166c794b71d46484a03aca2b0102287a01ec28d066a5c5c3c49749238a08948b3800300d2120c14c82fd007a253c03a8027008a03bc58d8c932aae026c0af815900f62a4404281330052029c10380a3037611c40bd8e788147287c19587f70f1e028c6e3825b1b0500f6ba491c5044a0cd48b3800305320bf41b29335005200f40af8159010a015c049808d042e04cc1998f4904c2028a01ec225066a459c1b2803d01c60154ba4933505c201a41a18483001e1cfc0778657193a1be40e18903024e2a1c0d983a70575049e01481fd1dd652dc0ae87d88233060c0138df301f100fe01f8e5a81b30cec06c41139026372a038c07100010366198800080a7033c0ed833b02da009c0a48053037e0852022c3310089030e0008003018600a418683611105030e0008321008b013401340419c52010467b804382ee04d2020d0511aba1a246a24033952209245b8959e803b033c075813101b24c6a000c161000200cc00e8045296e002c872888280670074a5b8045037205ac0008fb11a3500760228001149243940008d69000201145249015081e044a000c043003a0004022809f033a068408c8f831f163884020802b04020b547be8fa3032609740ff80c31e2a09bc872813f0f9e3aa41c4803305723e7a08cc1a10052010c0008361008f42840c88e8c808752dc00e8001008a011c6bc401da1b6000602280010426080c1b08353008a058c000c203008a091c9d3802b013e0d84100804302a6007406781190b3607ac10280d902de03b400081c70262203c0d789d312be08c42298dc904b235f40938e0b1b7e36244bc8aab2b0605541e68f90840b01141238361008606ea00ec045048e0d8402181bb008a027c1008247046e5a740a991f5274e00ac1028713003a1f4c34091dd0776403c02d82c7027e280c074845d164611c2102c3611379080e0d080288377154c1098556834306840dcc04502af055c02d8fa883430684c17804483430114190816b1b2643940f3412983425362022ca3b145606ec00b804502520c9448981b9153104a602281bb0405011618381bb1476287c02283430251080e00b836c837728ec515830710ce287a062c1c70aa5020e001945b285a5c84062951b0376009a004c687001101963438064803b1a1c00e400581060012068c68701a1052e343814a803f007c0024045808a0012048c0910009005e00b8004836b06d4002403d807a00120f9c1f3000907ee248800483eb086400241f1840a0012003c007000907be29680048223044400241ed9896001201cc0390009079643b800480a7014c00241db84f60012017c02f0009072e3438e5c838b1a1c0e24001800200120e4c6872eb1071e4458004837f303c00241b79b4200120d8c6871b4906a6343839280f701ec00241a7a37e00120cfc6872d59066e3439702831712f40024187894e00120c1c93d000906064d1800482f71a1cc2a416faf7a00120b6ca230009059ea8180048293563c00241378d0e558a098d7290009049636b800482335a4c00241178d0e51ba033c68700cd0456343847281ef1a1ca4440f58d0e4c4a076c7f100090396343860881b319f400240cf8caa0012063c6870d09030634384b4816f1a1c25940a589420012043c6870c1501a6a9b800980120d6408a8087143e01a48ce82470c0901a60438a1f00120d6408a8dad0eda1cfc6908247001e01a204cc2930545025624281e523e501de091812500ee02da043c009012a021c1ac824f066248ec88f91a1020e46e498d81ef04a1021e6d6809506b2021a04ac0051b5a0d6428781150eda091c91d90f114560254182832f0ba6067a04aca6929a621044468a5d14c248bc8984087a5ca5ec203fc037029d019e084949880cb22fc50f8a6f04da09acaf6400580ce01941ac914b00ca01fc00282ad00122faca10888523f20d647b380872c8e29e2043c005055a01940048beb284222148fc957114be01fe00282ad00ca)))) (q (q (ReplayFast.packedGroup 6 0x2440c597172afe009a00bc03f0eae006c01c801704f900e601f873f0036076c3ab80cf000a089403d8039036a016c726403f825e01a453a401b807e006c53381470012154401891b923f500fe00d8147001229d400d81470082000c05383310052287c136826b068619ac17e87070eb2226444e926b103e1eb401f82f1066e0c241968059278e12e43fa87f709a20f344b9817d05ba04e4645403f803600fc0a38041143e000c0538045091e1b6c34083312d5e47ac5368b3d03c240e2022ca1f0cd601041a1805c8083006c0a380050036051c0048041005603640a840418036051c39f8f1306e23f5c85080771d66484cb7296b701f603f410a84691a8d00fe00d8147000a006c0a38009007e01049de85570089010600d81470012155c090403f943e006c0a380090356013c03f81ad286250b439b85cd04aa29d44c380d1113648bc50e80b101c1006e00d8071007e002453a403f807e0c1c00d8321007a3dbc515403d8e26003c14686c9044603c4b4b401b800a006c0cc8a3b0c1a0c1a00dca3b060e43c401e40198ade100c02b801b00825e0c0468243061a3f0c000801906ba0b0a020d6bd08062cc42b788da8037006c2b7805700aa058400188310041006e2b7801b0ade010202bc56f01b2006c2b796bd1662363a02acf5300350146b0385828083100c7a4800502c9001e000800706220c34b82873f000a0144020800300020014201830d06860924703807d041e08448a781cd08661cda020c40304263b24bdc8b1b28c252dc62980dd270a0104234858280a300040028007001206ec2018313061a5c1439f842f091e489423594911636314c00196af2d760104219809f0e6d001e00180370426001c088404f839e013a005c1610015011e0e880a9078500f601e86df008e01540288b9a80ab00f402386df0c8a07a456480518dfe23c2023c03d00121cf40ad804700a203342a3812106860114057807300aa19149ac824080ab056c1779371054d011e01e80a1008e015405083f7090a231c183405581420a9c023c6450dbe4bbc2408a56808b1f6498d8922807b00f415b800902c200c42a5854717a601140ad819700de04a2022c64514762d2c0d18094807b0adc3228009178e00f45e984b9028e20bc27091d5111e536c706403f81b200a201ec009028e0584bf48403006100ee0b08030806f01a40b380510e7a058400081470062003c201876501fe079a019c31f06c20c72018c00b005600cc1b28045006600c4005802f000100ce00580311f5a061402340319f5a063c850800b06c200a40c6800b06ca41dc005802b014e00cc09d800b128e3eb40ff8037006202240b980c907ae0f34a16933721a100dea5b8dee8067002c025843321ad002e6b9804b024200ec00580af000200ec15981790202002c0258033277a02bc01b803d063a0d74061403d861631ea01dc195296e012c01e810918aa00ec025810902fd00f601d94b70096142c5248036807752dc01d8001007a21ac06c8003034900f601e804b277a142a01ec077009604243b9403b809600ec01e857b296e31540a3828d01d618acba3403d8076003c08187728077248c02580af007500ce3638102805f0d941b0806a80470354b2740138176000c213400d82263dda002c005007a004c123800d044a03640018279045600ba009c00d01b2000c01581e311d1003601e800501b20034123804d0379003606c8005001a01340d294b702d20234009803b238a035c04c83432319004e0b494870fb100360348005042600340f78556801b0014006806901b200f4112801300434574c1384268027084c0b58d971822037c06d97b92c5e198400981171cf1004e9078556801b0034109816b01b200f4112873f063a1b1c36797d91ad220f46c9400d82d600f406c82250e7e52dcb72807b1baa0034a5980331cf1003606c80930019001606c805f00060084002800dae2e008a002c0050042017c00180d9007a089439f800d00f63754124951b2e2e057c0eb803301de55fc03e91eb000600fa006c0050042017c00180d9002600f4112800d00f201f40568895229e47ac107821103da00fe2138003143e036401e8a2b009a0414014814b007d003602f80050042000c0348013007a089439f815f18a62c6c07380fd00ae00340308bc312c2085407c848f016602942ab80c701c631dc2dd80cb00aa34742f18064801b0364b8b9181000a2c6c629805f0006287c01e8a2b00ce01340068e6080cf036401e805f0006004c0028b1b0806020202bc0ad2f72246a002c02100be000c03480d9002600f4112831d29660264011805700ce001405697f90105001614a86d90d8e036401e82250cc212fc055824b28e60fec1cb88030b764adc1f181370356046401384030009019e78980d900f202b444a866103a6084414581ed14d65074538405781b2089418e8295296600f40d28e070492100c03e88a323d6043c03a4023807a52dc16680b48043017c00180d9002600f4112873f0046008402b831d0d9e019ca5b809700f60694703951b0066082c201807900fa0f8405c811d0a8a299c08d8f5880cf036402b8021000601a401e8067010601849998d6881070364112831d007a1cfc04184030089020e36786c70102042c0474081945601d48f5808a80cf375404e40578042008c0018a1f01b2) (q (ReplayFast.packedGroup 5 0x8c0048001001e00bc0038161002200e41fc80250eca1d9c01593a723ea0d9439e84711c36021c07281a90cb200d40ee91628073009c019c02300120004007802f02c2016c1044025801200ea007c02300120004007802702560584012402980b6364a011c007004e000c0118d210075008e01380030076009c01180030002003c9d391f500d6280ca18825709d616ac53e81ba8047009c001816106b6041c0118f16804f016c86d8007000a001c6908027008e05946cb4027800e03cc7a4400781b200cc013803300520bcc872915d000d00ce014803300060d6c0a291750e7a1c3c2724033839e041a014c02900064e9c0e7800102c20b0411b8dd704a6089a014c0290066016c4ab8c53296e010c7f340339d623b72012c05b0035008609080af0285006e07489c080230a940f34007825a005a001c005001a0d94003800303f20042001c00700620054006836100d2154401e800d002a001c001814d035e036c71a400380d200542a887130aa6001c006836106ca000c11b8733006618ac00d81b701da257c05e401b8e7e154438982372d3a1f4ca59934b051e03d40cd81ae802b00340038365086608dc008c2250065001e0088015001a10340038016802b00341b0802480230034001836506c2004400a806d304e008438982b1062600e4b4e84f302ba006a01cd3a723ea12647034021801a0d84001804d00d2154200ad1f5274e0044006836106ca000c0348021002a075c376804d1c0e126414d8732804300348fa836106ca609c0c0803d029e2ee40e587368037005c08680172c5e3042008c00d06c25c5a006c005001a005c0e78038801b00441ba8011223e23e4190800d223e00444738021296e005c00d91a2801b00340ae806280234df401f8011223e006c00b918d052a02ec8ae8280807f00fc00d909e807f100c850801b81b20d0c88f8343007e076401f801b0686010499a80ba808325fc01fc03f002e0d0c11a403f868600e606c81068037006c01c8031056200e41a1801b0062555c0244039803604841a1801b0062010401f804501ee00e2022c34311d222dca4396b71ce6062477a4041868603640ed8069020e0dd411081fb26e500fe020803f00360d0c022822b035a25ea022c8e900d2018416581df0091010601f801b06860dac01888e906d6185c0a1403f803600c41a180392aae012400d803106860ac401cc17506ed006e00d8343002e100c1098371008e185c042401b802e084c2b481ab0686048c00d95571ca5006e0d5801704260d0c091827f0ad2005c78b80bf1b69005e183801b007e1d5c00b85510095006e00b81470036001406c8183030e) (ReplayFast.packedGroup 3 0x8400c801108060142010c0190006058200cc0070382004600c8011007600c48e2970501de00b404980030fb1006659880118076001c0018031001a04f418687d90bd2034c775400f800e10d40038109001e048400c8046801f001c084856b006204f4008800f2abd00466f494b71b0d003e003856b00761cfc0188109004207f40fb400981b2365a003c007004e008c0048d2106c258cc0194009804600240138161001e4bc40a28028801f008c004800f004e058401580a7000200bc0128ee90d120042012c023001e001c0138009000200943b3836500561cf406a81d5296e22840d782bd02e2167c0e44011804e))) (q (ReplayFast.packedGroup 2 0x76c21381f500090006003800103ca001c02980008013001c0ab800f0012014c018800f2e92001c0ab8037042605aca18835b00350026003815703160022007c1570062100c02381570002005400240098012036463d40098012003c0b58030801f016c004cb3103cd001e0038011080600840048007001e) (q (ReplayFast.packedGroup 1 0x3418683131372000400981db003a069c99a82f9001603146c3400b8012001cb5981f101560a92000c0010806002c003801f000900060008009000e) (ReplayFast.packedGroup 0 0xb8005000601a40004003800600160b080088003001400380cf0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34283 : (runProg 6 (evenMask 217) (s34283,get4 s34283 0) p34283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h45 h46 h47 h64 h78 h79 h86 h87 h91 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7518 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z4698,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z5838,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2713,Z6902,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R (R Z7753 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1228 96),(R Z4890 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2034,Z6150,Z2034,Z2034⟩,⟨(R u117 Z2844 117),(R Z7027 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R Z4230 u87 87),Z440,Z440⟩,⟨(R Z1469 u61 61),Z5339,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2252,(R Z6440 u47 47),Z2252,Z2252⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7167 u46 46) u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4537,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),(R (R Z5663 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),(R Z6728 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3352,Z7343,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,Z7579,(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),(R (R Z4780 u78 78) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,Z5867,Z1962,Z1962⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6929 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z243,Z3967,(R (R (R Z7795 u47 47) u64 64) u128 128),Z243⟩,⟨Z1300,(R Z5204 u87 87),Z1300,Z1300⟩,⟨Z2070,(R Z6224 u47 47),Z2070,Z2070⟩,⟨Z2908,Z7058,Z2908,Z2908⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4276 u42 42) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,Z5403,Z1500,Z1500⟩,⟨(R Z2289 u106 106),Z6510,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),(R Z7199 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4569 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u106 106),(R (R Z5712 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2600,Z6768,Z2600,Z2600⟩,⟨Z3420,(R (R Z7387 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R Z7630 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1118 86),(R Z4822 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1990,Z6006,Z1990,Z1990⟩,⟨Z2753,Z6964,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4012 u42 42) u78 78) u106 106),Z7825,(R u4 Z339 4)⟩,⟨Z1337,(R Z5264 u87 87),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z7087,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4374,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1544 86),Z5528,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6600 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3158,(R Z7261 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z859,(R (R Z4587 u42 42) u106 106),Z859,Z859⟩,⟨Z1815,(R (R Z5755 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2658,(R (R Z6805 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1151,(R Z4856 u78 78),Z1151,Z1151⟩,⟨Z2016,(R Z6086 u46 46),Z2016,Z2016⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6998 u47 47),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4046 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5299 u87 87),Z1394,Z1394⟩,⟨Z2224,Z6362,Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4418,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1635 96),Z5556,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6682,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7292 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u27 Z935 27),Z4665,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1853 68),(R (R Z5778 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,(R Z6859 u46 46),Z2681,Z2681⟩,⟨Z3583,(R (R Z7482 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7527 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4714,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5848,Z1937,Z1937⟩,⟨Z2717,Z6911,Z2717,Z2717⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4894 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2052,(R (R Z6166 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2878,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z466 u42 42),(R Z4239 u87 87),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1473 u61 61),Z5371,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u42 42),Z6450,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4552,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1700 65),(R (R Z5668 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6734,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R Z7358 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7588,(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R Z4788 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5871,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6937,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z3985 u78 78),(R (R Z7802 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1311,(R Z5224 u87 87),Z1311,Z1311⟩,⟨Z2076,Z6234,Z2076,Z2076⟩,⟨(R u57 Z2914 57),(R Z7065 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4286,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1519,Z5408,Z1519,Z1519⟩,⟨Z2293,Z6526,Z2293,Z2293⟩,⟨Z3093,Z7217,Z3093,Z3093⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4574 u42 42) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1782,(R (R Z5716 u42 42) u106 106),Z1782,Z1782⟩,⟨Z2608,(R Z6775 u46 46),Z2608,Z2608⟩,⟨Z3458,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,Z7641,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1123 86),(R Z4838 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2002 u47 47),(R Z6018 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2758 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R (R Z7832 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u27 Z1343 27),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2198,Z6318,Z2198,Z2198⟩,⟨(R u121 Z2935 121),Z7098,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4385,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1566 27),Z5538,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,(R Z6638 u46 46),Z2435,Z2435⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7274 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4600,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1822 4),(R (R Z5759 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6820,Z2663,Z2663⟩,⟨Z3543,Z7447,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R (R Z7696 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1182,(R (R (R Z4861 u42 42) u78 78) u106 106),Z1182,Z1182⟩,⟨Z2022,(R (R Z6100 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u53 Z2809 53),Z7004,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4198 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1404 27),(R Z5304 u87 87),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2232,Z6382,Z2232,Z2232⟩,⟨(R u57 Z2955 57),(R Z7134 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z653,(R (R Z4475 u42 42) u106 106),Z653,Z653⟩,⟨(R u96 Z1643 96),Z5573,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2484,(R Z6694 u46 46),Z2484,Z2484⟩,⟨(R Z3258 u128 128),Z7298,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4677,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5782 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R (R Z6878 u46 46) u47 47),Z2694,Z2694⟩,⟨Z3591,(R Z7486 u47 47),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z4720,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z5858,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R Z7783 u46 46),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z4898 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6186,Z2059,Z2059⟩,⟨(R Z2885 u64 64),Z7038,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4252 u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1485,(R (R Z5376 u42 42) u106 106),Z1485,Z1485⟩,⟨(R Z2268 u42 42),Z6474,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7183,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4561 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1734 u42 42),Z5693,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,Z6742,Z2560,Z2560⟩,⟨Z3378,Z7363,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R Z7601 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1107 86),(R Z4795 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1971,Z5962,Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3996 u78 78),(R (R Z7807 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1319,(R Z5229 u87 87),Z1319,Z1319⟩,⟨Z2080,Z6266,Z2080,Z2080⟩,⟨(R u57 Z2920 57),Z7072,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4294,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5412,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6542,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3100 u128 128),Z7238,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4578 u42 42) u106 106),Z811,Z811⟩,⟨Z1796,Z5742,Z1796,Z1796⟩,⟨Z2613,Z6783,Z2613,Z2613⟩,⟨Z3470,Z7398,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3786,(R (R Z7651 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u86 Z1127 86),(R Z4845 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2007,Z6034,Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4037 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u27 Z1349 27),(R (R (R Z5274 u42 42) u87 87) u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2215 u47 47),(R Z6334 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z595,Z4397,Z595,Z595⟩,⟨(R u27 (R u15 Z1570 15) 27),(R (R Z5544 u42 42) u106 106),(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6652 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u86 Z901 86),Z4608,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),(R (R Z5770 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R (R Z6838 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3563,(R (R Z7452 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R (R Z7726 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z4865 u42 42) u78 78) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,Z6118,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4213 u42 42) u87 87) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1432 96),(R Z5310 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2237,Z6406,Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R Z7142 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z658,Z4505,Z658,Z658⟩,⟨(R (R u96 Z1654 96) u128 128),Z5577,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2491,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2491,Z2491⟩,⟨Z3263,(R Z7304 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z973 4),Z4682,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R Z5786 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2700,(R (R Z6883 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3596,Z7491,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7574 u46 46),(R u65 Z24 65)⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨Z1954,Z5862,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z6923,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R (R Z7790 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1288,(R Z4902 u78 78),Z1288,Z1288⟩,⟨Z2065,Z6210,Z2065,Z2065⟩,⟨Z2901,(R (R Z7052 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),Z4269,(R u27 (R u15 Z505 15) 27),(R u27 (R u15 Z505 15) 27)⟩,⟨Z1496,(R (R Z5381 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2276,(R (R Z6492 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z3039 121),Z7193,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4565 u42 42) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1750,Z5707,Z1750,Z1750⟩,⟨Z2583,(R (R Z6747 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3413,(R Z7367 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4815 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4008 u78 78),(R (R Z7817 u64 64) u128 128),(R (R Z332 u79 79) u87 87)⟩,⟨Z1329,(R Z5234 u87 87),Z1329,Z1329⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6286,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2927 57),(R Z7078 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4305,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1535 86),Z5521,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6562,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3104 u128 128),Z7251,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4583 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5749,Z1805,Z1805⟩,⟨Z2639,(R Z6789 u46 46),Z2639,Z2639⟩,⟨Z3489,Z7424,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3792,(R (R Z7672 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨Z2011,Z6062,Z2011,Z2011⟩,⟨(R u117 Z2785 117),Z6990,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4041 u78 78),(R (R Z7848 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u27 Z1363 27),(R Z5283 u87 87),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2220,(R (R Z6348 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z7118,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u45 Z609 45),Z4406,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u96 Z1583 96),(R (R Z5548 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7288 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z917,Z4620,Z917,Z917⟩,⟨(R u4 Z1837 4),(R (R Z5774 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,(R (R Z6847 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3575,(R Z7464 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R (R Z7732 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4872 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z7020,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4218 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),Z5329,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨Z2999,(R (R Z7151 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z666,Z4526,Z666,Z666⟩,⟨(R (R u96 Z1658 96) u128 128),Z5584,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2501 u128 128),Z6718,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3337,(R (R Z7331 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z982 4),Z4690,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z5807,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,(R Z6898 u47 47),Z2706,Z2706⟩,⟨Z3603,Z7501,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,Z7520,(R u1 Z7 1)⟩,⟨(R u4 Z990 4),Z4702,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1919 u109 109),Z5839,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2714,Z6904,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R (R Z7758 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1235,(R Z4891 u78 78),Z1235,Z1235⟩,⟨Z2035,(R Z6154 u46 46),Z2035,Z2035⟩,⟨(R u117 Z2846 117),(R Z7028 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z461,(R Z4234 u87 87),Z461,Z461⟩,⟨(R Z1470 u61 61),(R (R Z5353 u42 42) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2259,Z6442,Z2259,Z2259⟩,⟨(R u57 Z3010 57),(R Z7168 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4538,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),(R (R Z5665 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3353,(R Z7350 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R Z7584 u46 46),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4781 u78 78) u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3970,(R (R Z7796 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1302,(R Z5205 u87 87),Z1302,Z1302⟩,⟨Z2071,Z6226,Z2071,Z2071⟩,⟨(R Z2909 u128 128),Z7062,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4277,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1506,Z5404,Z1506,Z1506⟩,⟨(R Z2290 u106 106),Z6514,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4570 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5713 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2601,Z6769,Z2601,Z2601⟩,⟨Z3451,(R Z7389 u47 47),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1119 86),(R Z4823 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1998 u47 47),Z6010,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2754 53),Z6965,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4016 u78 78),(R (R Z7826 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1338,(R Z5265 u87 87),Z1338,Z1338⟩,⟨(R (R Z2131 u106 106) u109 109),Z6302,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2932 121),Z7088,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4378,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R (R Z5532 u42 42) u106 106),Z1553,Z1553⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7262 u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z864,(R (R Z4588 u42 42) u106 106),Z864,Z864⟩,⟨Z1816,(R (R Z5756 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2659,Z6809,Z2659,Z2659⟩,⟨Z3538,(R Z7441 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R (R Z7687 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1153,(R Z4857 u78 78),Z1153,Z1153⟩,⟨Z2018,(R Z6090 u47 47),Z2018,Z2018⟩,⟨Z2806,Z6999,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4189 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1396 27),(R Z5300 u87 87),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2225,Z6370,Z2225,Z2225⟩,⟨(R u57 Z2950 57),Z7128,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4472,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1637 96),Z5558,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6686 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3255,Z7295,Z3255,Z3255⟩⟩,⟨⟨Z940,Z4666,Z940,Z940⟩,⟨(R u68 Z1854 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,(R Z6865 u46 46),Z2683,Z2683⟩,⟨Z3585,(R (R Z7483 u46 46) u47 47),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R (R Z7530 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4717,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z5854,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2718,Z6912,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4895 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R Z7034 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4242 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1475,Z5372,Z1475,Z1475⟩,⟨(R Z2265 u42 42),Z6454,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7173,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4553 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1706,(R (R Z5669 u42 42) u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z7359 u47 47),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3730,(R Z7593 u46 46),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4789 u42 42) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5872,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z6940,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z3987 u78 78),Z7803,(R u86 Z270 86)⟩,⟨Z1312,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1312,Z1312⟩,⟨Z2077,Z6246,Z2077,Z2077⟩,⟨(R u57 Z2916 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4289,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5409,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R Z2294 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,Z7220,Z3094,Z3094⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4575 u42 42) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,⟨Z2609,(R Z6776 u47 47),Z2609,Z2609⟩,⟨Z3462,(R Z7395 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R (R Z7642 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1124 86),(R (R (R Z4839 u42 42) u78 78) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2003 u47 47),Z6022,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2759 53),Z6976,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),Z7835,(R u4 Z347 4)⟩,⟨(R u27 Z1344 27),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2210 u47 47),Z6322,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2936 121),Z7099,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4386,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1567 15),Z5539,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2444,(R Z6642 u47 47),Z2444,Z2444⟩,⟨(R (R Z3183 u46 46) u61 61),Z7276,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R Z890 u22 22),Z4604,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1825 4),(R (R Z5760 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6823,Z2665,Z2665⟩,⟨Z3546,(R Z7449 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R (R Z7704 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1189,(R (R (R Z4862 u42 42) u78 78) u106 106),Z1189,Z1189⟩,⟨Z2023,Z6106,Z2023,Z2023⟩,⟨(R u53 Z2810 53),(R Z7005 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4200 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1410,(R Z5306 u87 87),Z1410,Z1410⟩,⟨Z2233,Z6394,Z2233,Z2233⟩,⟨(R u121 Z2973 121),Z7135,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z654,Z4490,Z654,Z654⟩,⟨(R u96 Z1644 96),Z5574,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2485,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2485,Z2485⟩,⟨(R Z3259 u128 128),Z7301,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4678,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5783 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,(R Z6879 u46 46),Z2695,Z2695⟩,⟨Z3593,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z4721,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),Z5859,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),Z6917,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R Z7784 u47 47),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z4899 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z6190,Z2061,Z2061⟩,⟨Z2892,Z7048,Z2892,Z2892⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4257,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1487,(R (R Z5378 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2273,(R Z6478 u46 46),Z2273,Z2273⟩,⟨(R u121 Z3028 121),(R Z7184 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4562 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨Z2576,Z6743,Z2576,Z2576⟩,⟨Z3380,Z7364,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R Z7602 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4796 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1972,Z5966,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z6946,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,(R Z4001 u78 78),Z7810,Z304⟩,⟨Z1325,(R Z5231 u87 87),Z1325,Z1325⟩,⟨Z2081,Z6270,Z2081,Z2081⟩,⟨(R u57 Z2921 57),Z7073,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4297,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z5413,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6546,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3101 u128 128),(R Z7245 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4579 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,Z5743,Z1799,Z1799⟩,⟨Z2623,Z6784,Z2623,Z2623⟩,⟨Z3471,(R Z7407 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3787,(R Z7656 u46 46),(R u4 Z149 4)⟩,⟨(R u86 Z1128 86),(R Z4847 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2008,Z6038,Z2008,Z2008⟩,⟨(R u117 Z2782 117),Z6983,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4038 u78 78),(R (R Z7842 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u27 Z1352 27),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2216,(R Z6338 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z7109,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨(R u27 Z1571 27),(R (R Z5545 u42 42) u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2451 u79 79) u109 109),Z6654,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3208 u128 128),(R Z7284 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u86 Z903 86),Z4609,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),(R (R Z5771 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z6839,Z2671,Z2671⟩,⟨Z3566,(R Z7457 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3841,(R (R Z7727 u46 46) u47 47),(R u68 Z166 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z4866 u42 42) u78 78) u106 106),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2027,Z6122,Z2027,Z2027⟩,⟨(R u53 Z2820 53),(R Z7013 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1433 96),(R Z5311 u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨(R u121 Z2979 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z660,Z4506,Z660,Z660⟩,⟨(R (R u96 Z1655 96) u128 128),Z5581,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2493,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2493,Z2493⟩,⟨Z3317,(R (R Z7306 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z976 4),Z4685,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R Z5787 u42 42) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z6888,Z2701,Z2701⟩,⟨Z3599,Z7495,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7576,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),Z4730,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨(R u53 Z2731 53),Z6926,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R (R Z7791 u46 46) u47 47),(R u65 Z219 65)⟩,⟨Z1290,(R Z4903 u78 78),Z1290,Z1290⟩,⟨Z2066,Z6214,Z2066,Z2066⟩,⟨Z2904,Z7053,Z2904,Z2904⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z4270,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z1497,Z5386,Z1497,Z1497⟩,⟨Z2278,Z6494,Z2278,Z2278⟩,⟨Z3052,Z7196,Z3052,Z3052⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4566 u42 42) u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1760 u106 106),(R (R Z5708 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,(R Z6760 u46 46),Z2585,Z2585⟩,⟨Z3415,(R (R Z7369 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z4816 u42 42) u78 78) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨(R u117 Z2750 117),Z6960,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R (R Z4009 u42 42) u78 78) u106 106),Z7818,(R (R Z333 u79 79) u87 87)⟩,⟨Z1334,(R (R (R Z5248 u42 42) u87 87) u106 106),Z1334,Z1334⟩,⟨(R u57 (R u45 Z2100 45) 57),(R (R Z6290 u64 64) u128 128),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2928 57),(R Z7079 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4306,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z5522 u42 42) u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z6566 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7253 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4584 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨Z2645,(R Z6790 u47 47),Z2645,Z2645⟩,⟨Z3491,Z7428,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R (R Z7677 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1135,(R Z4852 u78 78),Z1135,Z1135⟩,⟨Z2012,Z6077,Z2012,Z2012⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4042 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u27 Z1364 27),(R Z5294 u87 87),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2221,Z6350,Z2221,Z2221⟩,⟨(R u121 Z2945 121),Z7119,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z4410,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5549 u42 42) u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2472,(R (R Z6670 u64 64) u128 128),Z2472,Z2472⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z922 27),Z4652,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u4 Z1838 4),(R (R Z5775 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z6852 u46 46),Z2677,Z2677⟩,⟨Z3577,(R Z7475 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R Z7738 u47 47),(R u68 Z170 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4874 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2031,Z6140,Z2031,Z2031⟩,⟨(R u117 Z2834 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4220 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),(R (R Z5330 u42 42) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,Z6425,Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z669,Z4529,Z669,Z669⟩,⟨Z1659,Z5585,Z1659,Z1659⟩,⟨Z2502,Z6719,Z2502,Z2502⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z984 4),Z4692,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),Z5811,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,Z6899,Z2707,Z2707⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z7521 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z5843,Z1924,Z1924⟩,⟨Z2715,Z6908,Z2715,Z2715⟩⟩,⟨⟨Z175,Z3873,(R (R Z7762 u64 64) u128 128),Z175⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4892 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2038,(R Z6158 u47 47),Z2038,Z2038⟩,⟨(R Z2857 u87 87),(R (R Z7030 u64 64) u128 128),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4237 u87 87),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1471 u61 61),Z5357,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2261,(R (R Z6446 u64 64) u128 128),Z2261,Z2261⟩,⟨(R u57 Z3011 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4545,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),(R (R Z5666 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R (R Z7352 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,Z7586,(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4782 u78 78) u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1964,Z5869,Z1964,Z1964⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z250,(R (R Z3982 u78 78) u87 87),(R Z7799 u46 46),Z250⟩,⟨Z1305,(R Z5206 u87 87),Z1305,Z1305⟩,⟨Z2072,(R (R Z6230 u64 64) u128 128),Z2072,Z2072⟩,⟨(R Z2910 u128 128),Z7063,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4278,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1507,Z5405,Z1507,Z1507⟩,⟨(R Z2291 u106 106),(R Z6522 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,Z7202,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4572 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1771,(R (R Z5714 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2602,Z6773,Z2602,Z2602⟩,⟨Z3454,(R (R Z7391 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R (R Z7632 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R Z4824 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2000,(R Z6014 u46 46),Z2000,Z2000⟩,⟨(R u53 Z2755 53),(R Z6967 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4021 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1339,(R Z5266 u87 87),Z1339,Z1339⟩,⟨Z2189,Z6306,Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z7091 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4381 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1564 27),Z5535,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2432,Z6630,Z2432,Z2432⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7264 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z879,Z4596,Z879,Z879⟩,⟨Z1817,(R (R Z5757 u42 42) u106 106),Z1817,Z1817⟩,⟨Z2660,(R Z6814 u46 46),Z2660,Z2660⟩,⟨Z3539,(R (R Z7443 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3827,Z7688,(R u68 Z159 68)⟩,⟨Z1154,(R Z4858 u78 78),Z1154,Z1154⟩,⟨Z2020,Z6094,Z2020,Z2020⟩,⟨(R u53 Z2807 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4190 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1398 27),(R Z5302 u87 87),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2226,Z6374,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7131,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4473 u42 42) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1638 96),Z5568,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,(R (R Z6688 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3256,Z7296,Z3256,Z3256⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4674,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5780 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2691,(R (R Z6868 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3586,(R Z7484 u46 46),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R (R Z7538 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z4718,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1946 u46 46),Z5855,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6913 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R (R Z7768 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R Z4896 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R Z2881 u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4246 u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1476,(R (R Z5373 u42 42) u106 106),Z1476,Z1476⟩,⟨(R Z2266 u42 42),Z6466,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7179,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4554 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,(R (R Z5670 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,Z7360,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7594 u47 47),(R u65 Z34 65)⟩,⟨(R u86 Z1103 86),(R Z4793 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨(R u117 Z2742 117),(R Z6942 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3988 u78 78),(R Z7805 u47 47),(R Z276 u78 78)⟩,⟨Z1313,(R Z5226 u87 87),Z1313,Z1313⟩,⟨Z2078,Z6250,Z2078,Z2078⟩,⟨(R u57 Z2917 57),Z7070,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1524 u22 22) u32 32),Z5410,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u45 Z2313 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3098,(R (R Z7226 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4576 u42 42) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1789,Z5723,Z1789,Z1789⟩,⟨Z2610,(R (R Z6778 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3465,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R Z7648 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R Z4842 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2004,(R (R Z6026 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u53 Z2761 53),(R Z6978 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4032 u78 78),(R (R Z7837 u46 46) u47 47),(R u4 Z351 4)⟩,⟨(R u27 Z1346 27),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2212 u47 47),Z6326,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),Z7100,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4393,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,Z5540,Z1568,Z1568⟩,⟨(R Z2448 u109 109),Z6646,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3201,(R (R Z7277 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u86 Z895 86),Z4605,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1827 4),(R (R Z5768 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z6828 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3547,(R Z7450 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R (R Z7717 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1192,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1192,Z1192⟩,⟨Z2024,Z6110,Z2024,Z2024⟩,⟨(R u53 Z2817 53),(R Z7006 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4206 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),(R Z5308 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2234,(R (R Z6398 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2974 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z655,Z4494,Z655,Z655⟩,⟨(R u96 Z1646 96),Z5575,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2487,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2487,Z2487⟩,⟨(R Z3260 u128 128),Z7302,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4679,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5784 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2697,Z2697⟩,⟨Z3594,(R (R Z7488 u64 64) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7566 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),Z4722,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,Z5860,Z1951,Z1951⟩,⟨(R u53 Z2726 53),Z6919,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R (R Z7786 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R Z4900 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,Z6194,Z2062,Z2062⟩,⟨Z2895,(R Z7049 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1490,(R (R Z5379 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2274,Z6486,Z2274,Z2274⟩,⟨(R u121 Z3036 121),(R Z7185 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4563 u42 42) u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1736 u42 42),Z5705,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,(R Z6744 u46 46),Z2581,Z2581⟩,⟨Z3382,Z7365,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R (R Z7604 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R Z4797 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1973,Z5970,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6953,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4004 u78 78),(R (R Z7811 u64 64) u128 128),(R (R Z328 u79 79) u87 87)⟩,⟨Z1326,(R Z5232 u87 87),Z1326,Z1326⟩,⟨Z2082,Z6274,Z2082,Z2082⟩,⟨(R u57 Z2922 57),Z7076,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4298,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1531 86),Z5414,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6550,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3102,(R (R Z7247 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4581 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,Z5746,Z1802,Z1802⟩,⟨Z2634,Z6787,Z2634,Z2634⟩,⟨Z3472,(R (R Z7410 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3789,(R (R Z7659 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1130,(R Z4848 u78 78),Z1130,Z1130⟩,⟨Z2009,Z6042,Z2009,Z2009⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6988 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4039 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u27 Z1358 27),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2217,Z6342,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7114 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z602 15),Z4402,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u27 (R u15 Z1572 15) 27),(R (R Z5546 u42 42) u106 106),(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R Z2452 u79 79),(R Z6658 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3209,(R (R Z7286 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u86 Z908 86),Z4612,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),(R (R Z5772 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2672,(R Z6844 u46 46),Z2672,Z2672⟩,⟨Z3570,(R Z7458 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R (R Z4867 u42 42) u78 78) u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2028,Z6126,Z2028,Z2028⟩,⟨(R u53 Z2821 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1435,(R Z5312 u87 87),Z1435,Z1435⟩,⟨Z2239,Z6414,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7145,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z663,(R (R Z4513 u42 42) u106 106),Z663,Z663⟩,⟨(R (R u96 Z1656 96) u128 128),Z5582,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2495,(R (R Z6710 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3331,(R (R Z7319 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z978 4),Z4686,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z5788 u42 42) u106 106),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2703,Z6892,Z2703,Z2703⟩,⟨Z3601,Z7499,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R (R Z7577 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1039 53),(R (R Z4773 u78 78) u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1959,Z5865,Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z6927,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3885,(R Z7792 u46 46),Z225⟩,⟨Z1294,(R Z5194 u87 87),Z1294,Z1294⟩,⟨Z2067,(R Z6218 u46 46),Z2067,Z2067⟩,⟨(R Z2906 u128 128),Z7056,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4273 u42 42) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1498,Z5399,Z1498,Z1498⟩,⟨Z2285,Z6498,Z2285,Z2285⟩,⟨Z3072,Z7197,Z3072,Z3072⟩⟩,⟨⟨Z758,(R (R Z4567 u42 42) u106 106),Z758,Z758⟩,⟨Z1761,(R (R Z5710 u42 42) u106 106),Z1761,Z1761⟩,⟨Z2598,(R (R Z6763 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3417,(R Z7384 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R (R Z7627 u46 46) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1116 86),(R Z4819 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z6961,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R (R (R Z4010 u42 42) u78 78) u106 106),Z7821,Z334⟩,⟨Z1335,(R Z5256 u87 87),Z1335,Z1335⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R Z6292 u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7081 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z574 68),Z4310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1539 96),Z5525,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6568 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7256 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4585 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5751,Z1813,Z1813⟩,⟨Z2646,(R (R Z6792 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3493,(R Z7430 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R (R Z7681 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1137,(R Z4854 u78 78),Z1137,Z1137⟩,⟨Z2013,Z6078,Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z6995,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4043 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u27 Z1366 27),(R Z5297 u87 87),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2222,Z6354,Z2222,Z2222⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4413,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1633 96),(R (R Z5550 u42 42) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6674 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7290 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨(R u68 Z1848 68),(R (R Z5776 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,(R Z6853 u47 47),Z2678,Z2678⟩,⟨Z3579,(R (R Z7478 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R (R Z7740 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u86 Z1224 86),(R Z4885 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2032,Z6142,Z2032,Z2032⟩,⟨(R u117 Z2835 117),(R Z7023 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4226 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5333,Z1447,Z1447⟩,⟨Z2247,Z6426,Z2247,Z2247⟩,⟨(R u57 Z3001 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4530,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),Z6722,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3341,(R Z7340 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z986 4),Z4694,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1907 117),Z5812,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2709,(R (R Z6900 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3620,(R (R Z7511 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7522,(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4713,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,Z5846,Z1925,Z1925⟩,⟨Z2716,Z6910,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R Z7764 u46 46),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R Z4893 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z6162,Z2044,Z2044⟩,⟨Z2859,(R (R Z7031 u46 46) u47 47),Z2859,Z2859⟩⟩,⟨⟨(R Z464 u42 42),(R Z4238 u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1472 u61 61),Z5369,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2263 u42 42),(R (R Z6448 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4546,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1698 65),(R (R Z5667 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7356,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R (R Z7587 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4783 u78 78) u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1965,Z5870,Z1965,Z1965⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z3984 u78 78) u87 87),(R Z7800 u47 47),(R Z254 u22 22)⟩,⟨Z1310,(R Z5207 u87 87),Z1310,Z1310⟩,⟨Z2073,(R (R Z6232 u64 64) u128 128),Z2073,Z2073⟩,⟨(R Z2911 u128 128),(R Z7064 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z546,Z4285,Z546,Z546⟩,⟨Z1510,Z5407,Z1510,Z1510⟩,⟨(R Z2292 u106 106),(R Z6524 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,(R (R Z7214 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z771,(R (R Z4573 u42 42) u106 106),Z771,Z771⟩,⟨Z1777,(R (R Z5715 u42 42) u106 106),Z1777,Z1777⟩,⟨Z2607,Z6774,Z2607,Z2607⟩,⟨Z3456,(R (R Z7392 u46 46) u47 47),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R Z7639 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1122 86),(R Z4825 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2001 u47 47),(R Z6016 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),Z6969,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4025 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1340,(R Z5267 u87 87),Z1340,Z1340⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨(R u121 Z2934 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4382 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 (R u15 Z1565 15) 27),Z5536,(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨Z2433,Z6634,Z2433,Z2433⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7271 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4597,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1818,(R (R Z5758 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2661,(R (R Z6817 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3540,Z7444,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R Z7693 u46 46),(R u68 Z160 68)⟩,⟨Z1155,(R (R (R Z4859 u42 42) u78 78) u106 106),Z1155,Z1155⟩,⟨Z2021,(R (R Z6098 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z7001,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R Z4197 u87 87),Z387,Z387⟩,⟨(R u27 Z1403 27),(R Z5303 u87 87),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2228,Z6378,Z2228,Z2228⟩,⟨(R u57 Z2953 57),(R Z7133 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4474 u42 42) u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1640 96),Z5571,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2482,(R (R Z6690 u46 46) u47 47),Z2482,Z2482⟩,⟨Z3257,Z7297,Z3257,Z3257⟩⟩,⟨⟨(R Z966 u87 87),Z4676,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1859 68),(R (R Z5781 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,(R (R Z6873 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3589,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7560 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z4719,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z5856,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),(R Z6914 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,(R Z7778 u46 46),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R Z4897 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,Z6182,Z2058,Z2058⟩,⟨(R Z2883 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4250 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1479,(R (R Z5375 u42 42) u106 106),Z1479,Z1479⟩,⟨Z2267,Z6470,Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z7182,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4556 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1724,(R (R Z5671 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R (R Z7361 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7596 u64 64) u128 128),Z35⟩,⟨(R u86 Z1105 86),(R Z4794 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1970,Z5958,Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R Z6943 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,(R Z3993 u78 78),Z7806,Z281⟩,⟨Z1316,(R Z5228 u87 87),Z1316,Z1316⟩,⟨Z2079,Z6254,Z2079,Z2079⟩,⟨(R u57 Z2918 57),Z7071,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1527 96),Z5411,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6534,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3099 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4577 u42 42) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1790,Z5734,Z1790,Z1790⟩,⟨Z2611,Z6781,Z2611,Z2611⟩,⟨Z3467,(R (R Z7397 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z7649 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1126 86),(R Z4844 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2005,Z6030,Z2005,Z2005⟩,⟨(R u117 Z2780 117),Z6980,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4034 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u27 Z1347 27),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2214 u47 47),Z6330,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7103 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4394,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1569 15),(R (R Z5542 u42 42) u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6650 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3205 u128 128),(R Z7279 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u86 Z897 86),Z4606,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1828 4),(R (R Z5769 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6829,Z2667,Z2667⟩,⟨Z3550,Z7451,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R (R Z7722 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4864 u42 42) u78 78) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2025,Z6114,Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z7007,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4210 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1431 96),(R Z5309 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2236,Z6402,Z2236,Z2236⟩,⟨(R u121 Z2976 121),(R Z7141 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z657,Z4496,Z657,Z657⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2489,(R Z6702 u47 47),Z2489,Z2489⟩,⟨(R Z3261 u128 128),(R Z7303 u46 46),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z970,Z4680,Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R Z5785 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2699,Z2699⟩,⟨Z3595,Z7490,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7567,(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4723,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1952,Z5861,Z1952,Z1952⟩,⟨(R u53 Z2728 53),Z6922,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R Z7788 u47 47),(R u65 Z214 65)⟩,⟨(R Z1282 u91 91),(R Z4901 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2064,Z6206,Z2064,Z2064⟩,⟨Z2897,(R Z7050 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u27 (R u15 Z499 15) 27),Z4265,(R u27 (R u15 Z499 15) 27),(R u27 (R u15 Z499 15) 27)⟩,⟨Z1495,(R (R Z5380 u42 42) u106 106),Z1495,Z1495⟩,⟨Z2275,(R (R Z6490 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u121 Z3037 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4564 u42 42) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1744,Z5706,Z1744,Z1744⟩,⟨Z2582,(R Z6745 u47 47),Z2582,Z2582⟩,⟨Z3412,(R Z7366 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R (R Z7617 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),(R Z4814 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6957,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4005 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1328,(R Z5233 u87 87),Z1328,Z1328⟩,⟨Z2083,(R Z6278 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7077,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4302,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1533,Z5417,Z1533,Z1533⟩,⟨Z2388,(R Z6554 u46 46),Z2388,Z2388⟩,⟨(R Z3103 u128 128),Z7248,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4582 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5748,Z1803,Z1803⟩,⟨Z2635,Z6788,Z2635,Z2635⟩,⟨Z3488,(R (R Z7422 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3791,(R (R Z7666 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1132,(R (R (R Z4849 u42 42) u78 78) u106 106),Z1132,Z1132⟩,⟨Z2010,Z6054,Z2010,Z2010⟩,⟨(R u117 Z2784 117),(R Z6989 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4040 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u27 Z1361 27),(R Z5281 u87 87),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2219,(R (R Z6346 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z4405,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨(R u15 Z1573 15),(R (R Z5547 u42 42) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6662 u47 47),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3211,(R (R Z7287 u46 46) u47 47),Z3211,Z3211⟩⟩,⟨⟨Z914,Z4614,Z914,Z914⟩,⟨(R u4 Z1836 4),(R (R Z5773 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,(R Z6845 u47 47),Z2674,Z2674⟩,⟨Z3574,(R (R Z7460 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1221 86),(R Z4871 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R u53 Z2822 53),(R Z7019 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4217 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),Z5328,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨(R Z2998 u106 106),Z7150,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z664,(R (R Z4516 u42 42) u106 106),Z664,Z664⟩,⟨(R (R u96 Z1657 96) u128 128),Z5583,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2498,Z6716,Z2498,Z2498⟩,⟨Z3335,Z7323,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z980 4),Z4689,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5802,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2704,(R Z6897 u46 46),Z2704,Z2704⟩,⟨Z3602,(R (R Z7500 u64 64) u128 128),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7578,(R u65 Z27 65)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z4774 u42 42) u78 78) u87 87) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1961,Z5866,Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R Z6928 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3886,(R (R (R Z7793 u46 46) u64 64) u128 128),Z228⟩,⟨Z1299,(R (R (R Z5198 u42 42) u87 87) u106 106),Z1299,Z1299⟩,⟨Z2068,(R Z6222 u47 47),Z2068,Z2068⟩,⟨(R Z2907 u128 128),Z7057,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4274 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1499,Z5401,Z1499,Z1499⟩,⟨Z2287,Z6506,Z2287,Z2287⟩,⟨(R Z3073 u64 64),(R Z7198 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4568 u42 42) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1762 u106 106),(R (R Z5711 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2599,Z6764,Z2599,Z2599⟩,⟨Z3418,(R Z7385 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1117 86),(R Z4820 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1984,Z6002,Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6962,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4011 u42 42) u78 78) u106 106),(R (R Z7822 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1336,(R (R (R Z5258 u42 42) u87 87) u106 106),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),Z7086,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4373,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5526,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6598 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7260,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4586 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5754 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2649,(R Z6802 u46 46),Z2649,Z2649⟩,⟨Z3495,(R (R Z7433 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1146,(R Z4855 u78 78),Z1146,Z1146⟩,⟨Z2014,Z6082,Z2014,Z2014⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6997 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4044 u78 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u27 Z1367 27),(R Z5298 u87 87),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2223,Z6358,Z2223,Z2223⟩,⟨(R u57 Z2947 57),(R Z7124 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4414,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1634 96),Z5555,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6678 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u27 Z926 27),Z4658,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1851 68),(R (R Z5777 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,(R (R Z6855 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3582,(R Z7480 u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R (R Z7747 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u96 Z1226 96),(R Z4889 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2033,Z6146,Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R Z4229 u87 87),Z436,Z436⟩,⟨Z1450,Z5336,Z1450,Z1450⟩,⟨Z2248,Z6430,Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R (R Z7166 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4534,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1668 1),(R (R Z5653 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2504 u128 128),Z6725,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3351,(R (R Z7342 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z987 4),Z4696,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z5814,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2710,Z6901,Z2710,Z2710⟩,⟨Z3633,Z7513,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34283 ok34283)
