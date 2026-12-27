import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28802 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810734803405406238) (lf 6936768496512700645414) (lf 90117)) (node (lf 125905692598437) (lf 102261024522298) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 138004280344680) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859755) (lf 6789194534027151147028) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 1089632) (lf 990896383974686776) (lf 1646737)) (node (lf 33538124849165) (lf 15301640288) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 6493992581253686394892) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 990883187553255446) (lf 7852564565) (lf 7852564565))) (node (node (lf 5570224147) (lf 10603888670) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 138003608666132) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415255) (lf 675618011176157198) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391773) (lf 972874282441244698) (lf 3391773) (lf 3391773))) (node (node (lf 2214813709) (lf 963865983540953134) (lf 2214813709) (lf 2214813709)) (node (lf 1126004373065261234) (lf 124809469280294) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 57731139018789) (lf 7969840194643703595022) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 990893083829141536) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 1026915279751708679) (lf 999903582021468198) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 13690896460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 5903624713299868942348) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927759) (lf 7969840197942238478356) (lf 7449927759) (lf 7449927759))) (node (node (lf 3020005387) (lf 126452897923174) (lf 7969876248729490063420) (lf 3020005387)) (node (lf 8707655931444491223180) (lf 124803965206540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 999890386136907788) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577781975) (lf 999902481436082198) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 124809469149206) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 792711602964217870) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440941) (lf 972881979022753818) (lf 3440941) (lf 3440941))) (node (node (lf 34636831121423) (lf 95665968316462) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 1022421581366280248) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 122060555796494) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 999903581618815008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 442373) (lf 7010609521500759752752) (lf 1105927)) (node (lf 3825606697) (lf 983118) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 6124994649384040972300) (lf 14564270279) (lf 14564270279)) (node (lf 15906513073) (lf 122060555845652) (lf 15906513073) (lf 15906513073))) (node (node (lf 81605370723245044590043142) (lf 783713201815928862) (lf 122060556189758) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1044959917515800588) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 7674692288364302270476) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 122060555862038) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 119858310889516) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 127558583386138) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7010483402019495477262) (lf 1794139) (lf 1794139)) (node (lf 3309881) (lf 127558247841818) (lf 3309881) (lf 3309881))) (node (node (lf 122608365592719) (lf 12080382004) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 1022425979815510078) (lf 1564861) (lf 1564861)) (node (lf 57731273498697) (lf 882786895388688404) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 990910676015448096) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335889) (lf 638981) (lf 999907980739133488) (lf 335889)) (node (lf 3959791659) (lf 1032276) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 972854491231764492) (lf 14698520779) (lf 14698520779)) (node (lf 2007251) (lf 6789122477532624715798) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 86869472100382) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365777) (lf 1044959917650018318) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544182333624451366932) (lf 999917873928011788) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260687) (lf 972867685371379738) (lf 3260687) (lf 3260687))) (node (node (lf 14563877013) (lf 95663149203502) (lf 14563877013) (lf 14563877013)) (node (lf 66524279119913) (lf 1022418281489170468) (lf 66524279119913) (lf 66524279119913)) (node (lf 14967062742) (lf 999890386271125518) (lf 14967062742) (lf 14967062742)) (node (lf 3227975) (lf 8560036935707285307424) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 6443139126) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 124809335324742) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 990879888884105236) (lf 909387) (lf 909387)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286727) (lf 918821194462494750) (lf 6936804525309719674918) (lf 286727)) (node (lf 8412490009117514285188) (lf 119859250413626) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 5903597691702104670220) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 7969786154746709934100) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7379454317793767374980) (lf 9060728928) (lf 999913478834225208) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 1032288) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 7231862344203410636812) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443539636) (lf 7010555464011580047382) (lf 16443539636) (lf 16443539636))) (node (node (lf 14161191059) (lf 10603986974) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1022407285433204758) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 6493929531958414721038) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 855785088431357978) (lf 3244321) (lf 3244321))) (node (node (lf 4093861901) (lf 963865985822670894) (lf 4093861901) (lf 4093861901)) (node (lf 1548349) (lf 1130506872374657072) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7674701296663068655630) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178841) (lf 7231970441589584003104) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 95665565057031) (lf 999913477626265638) (lf 1335443)) (node (lf 8486285992611741450374) (lf 126457528238156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 6789068428839538032652) (lf 5436416071) (lf 5436416071)) (node (lf 7449731119) (lf 7231979442191768993812) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552868493) (lf 1106040) (lf 990906279847919676) (lf 112711552868493)) (node (lf 1433647) (lf 1022413881831981068) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 7674638245168773726220) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13872496543863466164280) (lf 990896381692985366) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 84023517438318590189256710) (lf 11543167020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 124805575901210) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865689) (lf 882783596853805070) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 120959432949786) (lf 3244337) (lf 3244337))) (node (node (lf 34636696838159) (lf 12080037940) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 124809335210040) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288199) (lf 6124994653782087483412) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473761) (lf 7969876233336327274528) (lf 3473761) (lf 3473761)))) (node (node (node (lf 581639) (lf 9060728886) (lf 7969840213335401267248) (lf 581639)) (node (lf 11879653543) (lf 1026938369496236116) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 7969669056758351577100) (lf 15638012101) (lf 15638012101)) (node (lf 1712305) (lf 792716001010728982) (lf 1712305) (lf 1712305))) (node (node (lf 711647915559436422) (lf 783713204634501150) (lf 8560181070686570725444) (lf 711647915559436422)) (node (lf 96218744414351) (lf 1022407284896333838) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107603027) (lf 8560136003903971360780) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 828750296124751898) (lf 3416479) (lf 3416479))) (node (node (lf 2214797333) (lf 126455380754476) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930775) (lf 1022418281220735008) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 7969714093854136991758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3506491) (lf 6936714450018637217824) (lf 3506491) (lf 3506491))) (node (node (lf 999903581619609742) (lf 1035926878798266420) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564849) (lf 120959030550590) (lf 1564849) (lf 1564849)) (node (lf 66527500738633) (lf 120956211380244) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 1044956070567280672) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598057) (lf 8456355847) (lf 990910677089189936) (lf 598057)) (node (lf 12550774955) (lf 1026938370838528086) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 6051252709085342334988) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 837756397344473118) (lf 10805715087) (lf 10805715087)) (node (lf 1369121227842846736) (lf 1022407285298987028) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544308436063486509076) (lf 5903624714399380570126) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227925) (lf 828753594659684378) (lf 3227925) (lf 3227925))) (node (node (lf 7969822190145161576596) (lf 95665565122606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11511308765289750265880) (lf 1022431475628900388) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610177982622) (lf 7305703364793423233038) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375437) (lf 7231916398394055458848) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 14630469686) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1022435876628267088) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 6789140490831622602772) (lf 614443) (lf 614443)) (node (lf 3219847) (lf 7969822192339821985828) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 86867861291015) (lf 8560118003799113007142) (lf 286739)) (node (lf 1368103) (lf 1026922978078392378) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7010402336126691033100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 7010591491709087449108) (lf 1941733) (lf 1941733))) (node (node (lf 1812062219) (lf 15301640197) (lf 1044957171689521208) (lf 1812062219)) (node (lf 97318390243469) (lf 15301804132) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 999889286625263628) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 1026907584915603486) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1022420479572934678) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7231799294908138962958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 122058139172890) (lf 3260709) (lf 3260709))) (node (node (lf 4093812749) (lf 1035923578652721198) (lf 4093812749) (lf 4093812749)) (node (lf 4094074925) (lf 1022431476434206768) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 7305793436785970806798) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293529) (lf 990895282852429856) (lf 3293529) (lf 3293529)))) (node (node (node (lf 106501) (lf 95666572345390) (lf 1044957170481561638) (lf 106501)) (node (lf 1384489) (lf 8456405070) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 7674512144379207122956) (lf 5973286981) (lf 5973286981)) (node (lf 1958121) (lf 7305793440084505690132) (lf 1958121) (lf 1958121))) (node (node (lf 918828891447050372) (lf 774706000950558750) (lf 122060556173372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 1022424876948422668) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 6936804511016068513804) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007707) (lf 7674737329858134196246) (lf 1007707) (lf 1007707))) (node (node (lf 118208171548823) (lf 837764097147093036) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025317) (lf 124807320944666) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048106303450790821912) (lf 120955808727054) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3391797) (lf 972891874627551258) (lf 3391797) (lf 3391797))) (node (node (lf 105014166282391) (lf 112162266251316) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216607263) (lf 1022424880169648188) (lf 69823216607263) (lf 69823216607263)) (node (lf 135805189808295) (lf 7969669061156398088212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 7674737335355692335136) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 12483354682) (lf 7231979457584931782704) (lf 1630343)) (node (lf 12416524453) (lf 117656200593492) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 738667307118837772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974931) (lf 882787994900316182) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 810734799580200990) (lf 8560262135479863541828) (lf 1187857)) (node (lf 131404458745999) (lf 1022420479036063758) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 7305793435686459179020) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 891800691847462938) (lf 3211529) (lf 3211529))) (node (node (lf 5972959257) (lf 11543756844) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1022425977802244128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967399051474) (lf 7010501416418004992014) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3547567) (lf 999889287967440928) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 102259816349750) (lf 6509830169) (lf 6509830169)) (node (lf 12685025441) (lf 1044959920871243838) (lf 12685025441) (lf 12685025441)) (node (lf 15638257893) (lf 6125039689778361270292) (lf 15638257893) (lf 15638257893)) (node (lf 3391859) (lf 7010510435711887654948) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 9060483156) (lf 7010609525898806263864) (lf 1384583)) (node (lf 11745452171) (lf 117656200872022) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 6936696424625011425292) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 999887088273063958) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 112160789856286) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 1022420479438716948) (lf 1450159) (lf 1450159)) (node (lf 12618104419557713788950) (lf 6789068429939049660430) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 972868784883023898) (lf 3211543) (lf 3211543))) (node (node (lf 6107160603) (lf 837765194645454894) (lf 6107160603) (lf 6107160603)) (node (lf 101716906541208) (lf 1044959919126413348) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556703776) (lf 999895883829346318) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457359) (lf 990888685782564896) (lf 3457359) (lf 3457359))) (node (node (lf 55528894341157) (lf 15301640246) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 124809335472216) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 7674584206371291693076) (lf 2056429) (lf 2056429)) (node (lf 3408255) (lf 7969840206738331500580) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 10603446279) (lf 990895283255083046) (lf 1335429)) (node (lf 56628540203047) (lf 12483280954) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 7969633027961332547596) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 999900282278576148) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 15435874309) (lf 990896384243122236) (lf 11476787339)) (node (lf 130303739076749) (lf 1032312) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 7010510422517748121612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800631) (lf 7010609507207108591638) (lf 8523800631) (lf 8523800631))) (node (node (lf 83572884127876) (lf 10604232734) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661720085) (lf 1022431474689376278) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 990874390923231246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 120958896013338) (lf 3227943) (lf 3227943))) (node (node (lf 18144022454287) (lf 1026916381008625710) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685058221) (lf 124809469362224) (lf 12685058221) (lf 12685058221)) (node (lf 9003056068993060733092) (lf 990906276760911886) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440987) (lf 7305766425083811184672) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155205) (lf 98964502642693) (lf 7305739412282139934768) (lf 1155205)) (node (lf 7046766631) (lf 125352379449422) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 8559955859918876213260) (lf 7047159881) (lf 7047159881)) (node (lf 15906709713) (lf 999913476418306068) (lf 15906709713) (lf 15906709713))) (node (node (lf 43433863667727) (lf 774706005782396958) (lf 990906279982137406) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 124809334849548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 7969822179145682452492) (lf 53331750412305) (lf 53331750412305)) (node (lf 1720444884832141422) (lf 990906277297782806) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963853893275631750) (lf 94566053740588) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 124809065988122) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564376728) (lf 6125039686479826386958) (lf 14564376728) (lf 14564376728)) (node (lf 3178809) (lf 120960775290906) (lf 3178809) (lf 3178809))) (node (node (lf 122608365609119) (lf 12080283700) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 124809335242812) (lf 12819226783) (lf 12819226783)) (node (lf 9076843046387410583718) (lf 792714901499101204) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408231) (lf 8560181050895361425440) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598023) (lf 13691297868) (lf 990896383437815856) (lf 598023)) (node (lf 15637881001) (lf 15301640276) (lf 15637881001) (lf 15637881001)) (node (lf 5302214723) (lf 846753699786342412) (lf 5302214723) (lf 5302214723)) (node (lf 111830139851395718072385586) (lf 120956345597974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 810734802801426462) (lf 999917878491414608) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1022435872199081998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 7969930265536739541004) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 122056528363546) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 810743598894448686) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813337) (lf 138003474546720) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810650) (lf 7305658328797149446158) (lf 1810650) (lf 1810650)) (node (lf 3260741) (lf 7010510433512864399392) (lf 3260741) (lf 3260741))) (node (node (lf 10805829777) (lf 102263037575222) (lf 10805829777) (lf 10805829777)) (node (lf 1515697) (lf 124809335308356) (lf 1515697) (lf 1515697)) (node (lf 15638241449) (lf 7010483405318030360596) (lf 15638241449) (lf 15638241449)) (node (lf 3252619) (lf 7674638258362913259556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 117655797940229) (lf 999902483717783608) (lf 1384581)) (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7969714092754625363980) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 999889287296352278) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 86869874950174) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 1022425976996937748) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 7305577264003856629774) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326231) (lf 828759092217905178) (lf 3326231) (lf 3326231))) (node (node (lf 6107389979) (lf 95663954706478) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1022421580158320678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 990893082621181966) (lf 1892579) (lf 1892579)) (node (lf 3244369) (lf 7010591498306157215776) (lf 3244369) (lf 3244369))) (node (node (lf 99517413499043) (lf 1032246) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 1044959922616074328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 6789149498030877360148) (lf 2056431) (lf 2056431)) (node (lf 3539327) (lf 990899681167441956) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 86865042718725) (lf 990888686185218086) (lf 155653)) (node (lf 125906229469349) (lf 12482936890) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 5460875833932270125068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 6936768486617095995412) (lf 2056395) (lf 2056395))) (node (node (lf 1384601) (lf 786439) (lf 990899682509619256) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 15435874400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 6789140486433576091660) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 999890386807996438) (lf 7852564533) (lf 7852564533))) (node (node (lf 5570256915) (lf 86869874999326) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 1044959918052671508) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 5903633721598635327502) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408159) (lf 120958090608666) (lf 3408159) (lf 3408159))) (node (node (lf 4093911067) (lf 95665565368366) (lf 4093911067) (lf 4093911067)) (node (lf 1126004373065261226) (lf 1044959919260631078) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 107598678076773038304280644) (lf 990895281644470286) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424597) (lf 999900283083882528) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 11543814188) (lf 999907980068044838) (lf 1204363)) (node (lf 127005338443943) (lf 963882478497087564) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 6051198665889813790732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 990895282047123476) (lf 7449927727) (lf 7449927727))) (node (node (lf 5167751181) (lf 983045) (lf 999906882032795708) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 1022405085738827788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 6789194529629104635916) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577773782) (lf 8560136009401529499670) (lf 16577773782) (lf 16577773782))) (node (node (lf 30238650343447) (lf 783720901618548780) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 138003608682518) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 828740400520052750) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506477) (lf 120959030247450) (lf 3506477) (lf 3506477))) (node (node (lf 17044242358287) (lf 11677974574) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705591) (lf 1022424879901212728) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 1044957168870948878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 8560145022098342395936) (lf 3375457) (lf 3375457)))) (node (node (node (lf 122887) (lf 1089590) (lf 7231970450385677025328) (lf 122887)) (node (lf 7046832169) (lf 8456699982) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 6493929530858903093260) (lf 15638012103) (lf 15638012103)) (node (lf 1908945) (lf 1044956069761974292) (lf 1908945) (lf 1908945))) (node (node (lf 96217938927759) (lf 783713202218582046) (lf 7674737355146901635140) (lf 96217938927759)) (node (lf 105015240155279) (lf 1022399588314824718) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912656949392) (lf 7969840193544191967244) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162371) (lf 1044957169407819798) (lf 3162371) (lf 3162371))) (node (node (lf 2214797335) (lf 11543511084) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 1022407286104293408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558312547387064394) (lf 7231844330904412749838) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3359035) (lf 6125057710773940551712) (lf 3359035) (lf 3359035))) (node (node (lf 855771900802154638) (lf 125356405981236) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819308705) (lf 1022431477373730878) (lf 12819308705) (lf 12819308705)) (node (lf 57731273498665) (lf 891794094777647124) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 999917875270189088) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598033) (lf 1089614) (lf 990906279042613296) (lf 598033)) (node (lf 3959808043) (lf 981902374564741206) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 120955674509324) (lf 13758980235) (lf 13758980235)) (node (lf 2007219) (lf 6936696430122569564182) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 10603642910) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1022399588717477908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623764) (lf 122060555780108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326223) (lf 120957285203994) (lf 3326223) (lf 3326223))) (node (node (lf 12416458905) (lf 963865983540707374) (lf 12416458905) (lf 12416458905)) (node (lf 66524279119897) (lf 1022420480512458788) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610177982622) (lf 6789194530728616263694) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260743) (lf 6789194540624220913696) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 688182) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 124809469542470) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 999887088138846228) (lf 909355) (lf 909355)) (node (lf 3473785) (lf 6936804524210208047140) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548871) (lf 86866653331463) (lf 7010591501604692099110) (lf 548871)) (node (lf 8412526037914533249156) (lf 12483035194) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 6124958620587021942796) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 990888684977258516) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 1035953267547095140) (lf 990910677626060856) (lf 1138699)) (node (lf 95119232770189) (lf 1035953266674679908) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 7674584201973245181964) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 7674638250666331865110) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 86869875097630) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1022408384944848918) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 6789077437138304417806) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 936849882931986458) (lf 3277089) (lf 3277089))) (node (node (lf 2214764557) (lf 981880384332185646) (lf 2214764557) (lf 2214764557)) (node (lf 33539064504365) (lf 1022421580829409328) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132901) (lf 7969849201842958352398) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211609) (lf 7305757417884556427296) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 11677319173) (lf 990910676418101286) (lf 1597587)) (node (lf 1035920284480454790) (lf 13691191372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 6936642381429482881036) (lf 5973286983) (lf 5973286983)) (node (lf 1958119) (lf 7674701299961603538964) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 8456699911) (lf 999913479102660668) (lf 774698310208405636)) (node (lf 34637904994343) (lf 1022418279878557708) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758518798) (lf 7969786150348663422988) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13872496543863466033208) (lf 999903580947726358) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517546404981246148614) (lf 94566456148012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 124806381305882) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769417) (lf 891790796242763790) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 122058944577562) (lf 3260721) (lf 3260721))) (node (node (lf 10551816850933027127310) (lf 98964502659124) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 34638307647519) (lf 138003474743352) (lf 34638307647519) (lf 34638307647519)) (node (lf 135805324288167) (lf 6789077440436839301140) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490145) (lf 990899680899006496) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171591) (lf 102259816349703) (lf 990895283926171696) (lf 1171591)) (node (lf 12416524455) (lf 1035945568885194836) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 990874390789013516) (lf 14564335817) (lf 14564335817)) (node (lf 1071986469257216176) (lf 828744798566563862) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 783705509597364358) (lf 95668115193886) (lf 7969930296323065118788) (lf 783705509597364358)) (node (lf 105015105904783) (lf 1022408384407977998) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 7674701295563557027852) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 846764694902669338) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 1035922480751755308) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 1022420480244023328) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350227) (lf 990879888481452046) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522875) (lf 7010501426313609642016) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552427150) (lf 12080578612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564833) (lf 124809335259198) (lf 1564833) (lf 1564833)) (node (lf 66527500738601) (lf 122055723008020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 1044957170078908448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014184452) (lf 9060728910) (lf 999917876343930928) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 125358687682646) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 6125039685380314759180) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 837756398552432670) (lf 11879456911) (lf 11879456911)) (node (lf 1369121227708629008) (lf 1022408384810631188) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1761367) (lf 6051198666989325418510) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 846767993437601818) (lf 3277077) (lf 3277077))) (node (node (lf 2080595987) (lf 11677384750) (lf 2080595987) (lf 2080595987)) (node (lf 11511308765289616048152) (lf 1022435873675477028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 7674638246268285353998) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440973) (lf 7305703374689027883040) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 786486) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 124809335406672) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 6936714443421567451156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3416479) (lf 990893084097576996) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 1026907585519583262) (lf 7010609516003201613862) (lf 548899)) (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 7231763265011608305676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941709) (lf 7674674278363839266836) (lf 1941709) (lf 1941709))) (node (node (lf 9597722763) (lf 15301910628) (lf 7305766440476973973564) (lf 9597722763)) (node (lf 103915728511117) (lf 15301853284) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 6494001588452941152268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 7674674279463350894614) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 126454441230366) (lf 5704687637) (lf 5704687637)) (node (lf 33538930286629) (lf 1022421579084578838) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 7305586271203111387150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 855787287454646298) (lf 3309861) (lf 3309861))) (node (node (lf 1279055281669750796) (lf 11677728814) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12685107381) (lf 1022435874480783408) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 7969885230639977381902) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342681) (lf 999902482107170848) (lf 3342681) (lf 3342681)))) (node (node (node (lf 172037) (lf 98964972765236) (lf 6936804530807277813808) (lf 172037)) (node (lf 2751782949) (lf 14362001486) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 7969660049559096819724) (lf 7047028805) (lf 7047028805)) (node (lf 1958097) (lf 999907978860085268) (lf 1958097) (lf 1958097))) (node (node (lf 918828891648401540) (lf 6862963501421172195358) (lf 1044957171957956668) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 1022425976460066828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 7010591487311040937996) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007675) (lf 7969885235038023893014) (lf 1007675) (lf 1007675))) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 124807723647002) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584074776) (lf 122055320354830) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3424565) (lf 120960238354458) (lf 3424565) (lf 3424565))) (node (node (lf 122606352326807) (lf 12080234548) (lf 122606352326807) (lf 122606352326807)) (node (lf 11732696719070832541726) (lf 1022425979681292348) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 9076870068535266394310) (lf 990874391325884436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 7969885240535582031904) (lf 3457381) (lf 3457381)))) (node (node (node (lf 139271) (lf 112159246368844) (lf 7305766433879904206896) (lf 139271)) (node (lf 15637749925) (lf 14630469716) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 747674506507796492) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 891795194289274902) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 810734799982854174) (lf 999917877820325958) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1022424877082640398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 7969876222341210996748) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 936836688792256538) (lf 3227913) (lf 3227913))) (node (node (lf 5973155865) (lf 810743594062610478) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 1022431475360464928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967399051466) (lf 7305649321597894688782) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178821) (lf 6494001599448057430048) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 102261024309302) (lf 6509830161) (lf 6509830161)) (node (lf 1548465) (lf 1022425980218163268) (lf 1548465) (lf 1548465)) (node (lf 15638257865) (lf 6493974571253223391252) (lf 15638257865) (lf 15638257865)) (node (lf 3424627) (lf 8560036937906308562980) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 688133) (lf 7674692312553558081592) (lf 1646727)) (node (lf 12550758563) (lf 14362329174) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 7010483400919983849484) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 6789140491931134230550) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 918821193858514974) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 1022421578950361108) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 6936642382528994508814) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227927) (lf 120957419438106) (lf 3227927) (lf 3227927))) (node (node (lf 3959644179) (lf 837765196256067630) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 1022413883576811558) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 6936804512115580141582) (lf 827491) (lf 827491)) (node (lf 3490127) (lf 999895885037305888) (lf 3490127) (lf 3490127))) (node (node (lf 88253503491431971867082756) (lf 15435874358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 138003475005528) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941707) (lf 990882087907393556) (lf 1941707) (lf 1941707)) (node (lf 3441023) (lf 999902482375606308) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 10604306462) (lf 7674701309857208188966) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 13690847308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 990869992742436876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906480301) (lf 8560117993903508357140) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 15436128358) (lf 999903583497863228) (lf 13624270987)) (node (lf 130304812884109) (lf 1022395190134030348) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 7231871351402665394188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 7674692293861860409366) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 783720896786710572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 1022435872735952918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 999881590177972238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 122058407641114) (lf 3260711) (lf 3260711))) (node (node (lf 34636831121435) (lf 126455514972206) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916332548268) (lf 138003608895536) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 999913476015652878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473755) (lf 7674701306558673305632) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1220741) (lf 112155286749189) (lf 7674674293757002055728) (lf 1220741)) (node (lf 3288670245) (lf 15301640270) (lf 3288670245) (lf 3288670245)) (node (lf 99135754527527676485877828) (lf 675616911664529420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709681) (lf 8560226080294565445652) (lf 15906709681) (lf 15906709681))) (node (node (lf 81604190059559036492267526) (lf 6641611579735509680158) (lf 999913479236878398) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 138003474382860) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396576851988690042896) (lf 990893082486964236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529086) (lf 999913476552523798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963857191877664902) (lf 11543412780) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857885867424759972) (lf 15235514394) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 6493974567954688507918) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211577) (lf 122060286918682) (lf 3211577) (lf 3211577))) (node (node (lf 105014031999119) (lf 117659824472116) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 138003474776124) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870067985174806694) (lf 828743699054936084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 7969930276531855818784) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204805) (lf 13690830855) (lf 999903582692556848) (lf 204805)) (node (lf 8560118009301034123428) (lf 15435874388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553867) (lf 855760899175301132) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 122055857225750) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 837756396002263070) (lf 8560262142076933308496) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 124809334865934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 990906276626694156) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 1044923081459761178) (lf 3195149) (lf 3195149))) (node (node (lf 14563877015) (lf 837765192095285294) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136309) (lf 138003608764448) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832845004) (lf 7674593210272011567118) (lf 14832845004) (lf 14832845004)) (node (lf 3342661) (lf 7969741125347505913888) (lf 3342661) (lf 3342661))) (node (node (lf 88521290481808) (lf 13690830902) (lf 88521290481808) (lf 88521290481808)) (node (lf 1515681) (lf 124809469526084) (lf 1515681) (lf 1515681)) (node (lf 1049465172316979368) (lf 7231844334202947633172) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375481) (lf 7969786163542802956324) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 14362402902) (lf 8560136028093227171896) (lf 1646725)) (node (lf 33538393350181) (lf 126458467762266) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 990879888347234316) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121131109) (lf 6936723451720333836310) (lf 8121131109) (lf 8121131109))) (node (node (lf 1543675923) (lf 963857187447930910) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1022431474555158548) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 7969660050658608447502) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 846773490995822618) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707979) (lf 95665565319214) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550600218) (lf 1022424878693253158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 999900281875922958) (lf 1859779) (lf 1859779)) (node (lf 3342673) (lf 7305739403486046912544) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 15235530972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 6936723450620822208532) (lf 1958091) (lf 1958091)) (node (lf 8926117895) (lf 999907979933827108) (lf 8926117895) (lf 8926117895)))))) (node (node (node (node (node (lf 548869) (lf 86870478733342) (lf 999895885439959078) (lf 548869)) (node (lf 125906229502117) (lf 963872582892437562) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 5534662810227242549260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056363) (lf 7010555462912068419604) (lf 2056363) (lf 2056363))) (node (node (lf 1646745) (lf 1106016) (lf 990900782021263416) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 983136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960662733) (lf 6936714439023520940044) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852433461) (lf 6789194535126662774806) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 963857189729648670) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 124804636295190) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 6051207674188580175886) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490079) (lf 122057602236442) (lf 3490079) (lf 3490079))) (node (node (lf 1812111373) (lf 11677630510) (lf 1812111373) (lf 1812111373)) (node (lf 1126003273486450858) (lf 1022418282294476848) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598678076773038304280612) (lf 999902480899211278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 8560118000500578123808) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 11543085063) (lf 7969930279830390702118) (lf 1335435)) (node (lf 127005338427555) (lf 13690994764) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 999902481301864468) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017446539126980612) (lf 1089656) (lf 8560172059089269456956) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1022407284762116108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 6936768482219049484300) (lf 43435743043599) (lf 43435743043599)) (node (lf 66527500640313) (lf 7674701301061115166742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 47832447049751) (lf 98967589650476) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 1044959918186889238) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287332425) (lf 846754799297970190) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457327) (lf 122058541875226) (lf 3457327) (lf 3457327))) (node (node (lf 34636696870935) (lf 837768490630168628) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 1022431476971077688) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 675621309711040532) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408225) (lf 7305793446681575456800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 442375) (lf 7305757426680649449520) (lf 188423)) (node (lf 7046897705) (lf 1032270) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 6936651388628737638412) (lf 14027399365) (lf 14027399365)) (node (lf 1908913) (lf 720658405899059222) (lf 1908913) (lf 1908913))) (node (node (lf 96217938911371) (lf 8043564129339985739806) (lf 7969885260326791331908) (lf 96217938911371)) (node (lf 131403519221903) (lf 124804099424270) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 990895281510252556) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 747685501624123418) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 125355869110316) (lf 3825410071) (lf 3825410071)) (node (lf 31339772796951) (lf 1022408385615937568) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558312547387064346) (lf 7305631307199385174030) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3391803) (lf 6493992592248802672672) (lf 3391803) (lf 3391803))) (node (node (lf 999887088878010510) (lf 1026919679543509044) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1564857) (lf 972881979761164350) (lf 1564857) (lf 1564857)) (node (lf 66527500755017) (lf 936830091722440724) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 8560262115688654241824) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335897) (lf 638983) (lf 999913478297354288) (lf 335897)) (node (lf 11745468587) (lf 1026938369496318038) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 122055186137100) (lf 14698504387) (lf 14698504387)) (node (lf 2056439) (lf 7010483406417541988374) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 86869874753566) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879528) (lf 124804502077460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102762974708232082422267924) (lf 5534689832924518449166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178773) (lf 122056796831770) (lf 3178773) (lf 3178773))) (node (node (lf 14563942553) (lf 981880382318624814) (lf 14563942553) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 1022421580024102948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967062686) (lf 6936768483318561112078) (lf 14967062686) (lf 14967062686)) (node (lf 3342663) (lf 6936768493214165762080) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 117655797940278) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 138003609075782) (lf 5570601027) (lf 5570601027)) (node (lf 811083) (lf 8560009907512451268628) (lf 811083) (lf 811083)) (node (lf 3506553) (lf 7010591500505180471332) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 155659) (lf 86870478929950) (lf 7674674288259443916838) (lf 155659)) (node (lf 8412526040113556504708) (lf 102263037886522) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 6493893502061884063756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 999895884231999508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 1035953267681312868) (lf 999917876880801848) (lf 1006739467)) (node (lf 103915460059277) (lf 126459138850916) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 7969732107153134878732) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 999895884366217238) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 8486529181489698734110) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1022413882503069718) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 6936651389728249266190) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 972878680487821338) (lf 3195173) (lf 3195173))) (node (node (lf 4093911061) (lf 119858445107246) (lf 4093911061) (lf 4093911061)) (node (lf 4094124085) (lf 1022424879364341808) (lf 4094124085) (lf 4094124085)) (node (lf 134705812644037) (lf 990896381156114446) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227993) (lf 7674692299359418548256) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 11678031918) (lf 999917875672842278) (lf 1597603)) (node (lf 1035923583082487942) (lf 13691240524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 7010429357724455305228) (lf 7047028807) (lf 7047028807)) (node (lf 1958063) (lf 7969849205141493235732) (lf 1958063) (lf 1958063))) (node (node (lf 918813498284261508) (lf 1089662) (lf 990910677894496316) (lf 918813498284261508)) (node (lf 26941189316623) (lf 1022420478901846028) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 990888684440387596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13872496542763149099064) (lf 7305793441184017317910) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 84023517546408279848181766) (lf 8043618180232095678508) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 124806918242330) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769369) (lf 936826793187557390) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 120959567183898) (lf 3309873) (lf 3309873))) (node (node (lf 10551816850933027094542) (lf 102266661453876) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216672815) (lf 1044959920468590648) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 6936651393026784149524) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 999906880153747488) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 102262634921991) (lf 999902483180912688) (lf 1237127)) (node (lf 15637749927) (lf 117655797940308) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 999881590043754508) (lf 15638077641) (lf 15638077641)) (node (lf 958547) (lf 846759197344481302) (lf 958547) (lf 958547))) (node (node (lf 783713206245908614) (lf 783713205037154334) (lf 990906280384790596) (lf 783713206245908614)) (node (lf 105015105872015) (lf 1022413881966198798) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 7969849200743446724620) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 855771894291628058) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 11543707692) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 1022421579755667488) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 999887087736193038) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309887) (lf 7969732118148251156512) (lf 3309887) (lf 3309887))) (node (node (lf 1318945) (lf 98964503199796) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 138003474792510) (lf 12685090977) (lf 12685090977)) (node (lf 13282196222757367775272) (lf 1044916484389945364) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187975) (lf 6443139077) (lf 122060556075056) (lf 1187975)) (node (lf 11745452195) (lf 126458199326806) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 6493974566855176880140) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 7969714098252183502870) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 102265185058846) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 1022413882368851988) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 6124985643284297842702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326229) (lf 855775192826560538) (lf 3326229) (lf 3326229))) (node (node (lf 2080595979) (lf 95665967775790) (lf 2080595979) (lf 2080595979)) (node (lf 12416622761) (lf 124809335046180) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769360) (lf 7969786151448175050766) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457357) (lf 7674638256163890004000) (lf 3457357) (lf 3457357))) (node (node (lf 29140078338083) (lf 8456503350) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 1044959922079203408) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 7010501419716539875348) (lf 1958125) (lf 1958125)) (node (lf 3359103) (lf 8560118002699601379364) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 86869471903749) (lf 7674692302657953431590) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 12483231802) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497987) (lf 7305550241306580729868) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941677) (lf 7969822183543728963604) (lf 1941677) (lf 1941677))) (node (node (lf 11476770955) (lf 15301640199) (lf 7674701321951836094524) (lf 11476770955)) (node (lf 103915460010125) (lf 15436021862) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 6789149493632830849036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800679) (lf 990893083158052886) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 10604183582) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 1022424877619511318) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 7674521152677973508110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 936852081955274778) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 95665968119854) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 124809335144496) (lf 12685107373) (lf 12685107373)) (node (lf 9003074085041039229092) (lf 990900779202691086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359067) (lf 8560136014899087638560) (lf 3359067) (lf 3359067)))) (node (node (node (lf 303109) (lf 12080685108) (lf 7010591507102250238000) (lf 303109)) (node (lf 3288670247) (lf 14630469710) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 990873291277369356) (lf 5973352521) (lf 5973352521)) (node (lf 1958065) (lf 7969930269934786052116) (lf 1958065) (lf 1958065))) (node (node (lf 1171471) (lf 774706005379743774) (lf 990900782423916606) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1022431474018287628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 7231952416195958210572) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056411) (lf 990900779739562006) (lf 2056411) (lf 2056411))) (node (node (lf 711652314142883974) (lf 11543363628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996881045) (lf 124807857881114) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564376776) (lf 1044913185855062030) (lf 14564376776) (lf 14564376776)) (node (lf 3424567) (lf 122059749982234) (lf 3424567) (lf 3424567))) (node (node (lf 105014166282383) (lf 98964502855732) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 1022431477239513148) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 720657306387431444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 990900780410650656) (lf 3506533) (lf 3506533)))) (node (node (node (lf 204807) (lf 1026932871938015239) (lf 7674701315354766327856) (lf 204807)) (node (lf 12416589993) (lf 786516) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 792710503452590092) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 936831191234068502) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 810734802398773278) (lf 8560262136579375169606) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1022425976594284558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8560172032700990390284) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 972865486348091418) (lf 3260681) (lf 3260681))) (node (node (lf 10268893333) (lf 6862999539014284247086) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1022435873407041568) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 6789149494732342476814) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195205) (lf 6789149504627947126816) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884619280) (lf 102262634922038) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548449) (lf 1022431477776384068) (lf 1548449) (lf 1548449)) (node (lf 15638257833) (lf 6789122476433113088020) (lf 15638257833) (lf 15638257833)) (node (lf 3506547) (lf 6789194542823244169252) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187973) (lf 1089620) (lf 7969840217733447778360) (lf 1187973)) (node (lf 12550758539) (lf 14630518874) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 7305631306099873546252) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7010501420816051503126) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 86867056377886) (lf 11879587985) (lf 11879587985)) (node (lf 1450157) (lf 1022424877485293588) (lf 1450157) (lf 1450157)) (node (lf 119311441748119) (lf 7010429358823966933006) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 122056931065882) (lf 3277079) (lf 3277079))) (node (node (lf 6107127827) (lf 102266258800686) (lf 6107127827) (lf 6107127827)) (node (lf 34638710399003) (lf 1022418281623388198) (lf 34638710399003) (lf 34638710399003)) (node (lf 843875) (lf 7010591488410552565774) (lf 843875) (lf 843875)) (node (lf 3178833) (lf 8560081971703559094304) (lf 3178833) (lf 3178833))) (node (node (lf 88255274378863047984037892) (lf 983094) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 124809469689944) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 999889287162134548) (lf 1941675) (lf 1941675)) (node (lf 3473791) (lf 8560136017098110894116) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 86870479323166) (lf 7969849215037097885734) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 963882476215369804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 999877191997177868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 7010609506107596963860) (lf 1957999) (lf 1957999))) (node (node (lf 909820592747806859) (lf 15435874311) (lf 8560145037491505184828) (lf 909820592747806859)) (node (lf 6936768500368374268044) (lf 1022398488668962828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 7969741114352389636108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 7969840199041750106134) (lf 7986798647) (lf 7986798647))) (node (node (lf 98966046916740) (lf 6862972516317008347180) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 124809334931478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 720654007852548110) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 1044938474622779418) (lf 3309863) (lf 3309863))) (node (node (lf 18144022421519) (lf 1035923580263383086) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 1044959919931719728) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 990910674807488526) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 7969849211738563002400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1351813) (lf 5234933767) (lf 990893084902883376) (lf 1351813)) (node (lf 3825541157) (lf 126451891093582) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 5903633720499123699724) (lf 13490512069) (lf 13490512069)) (node (lf 1941713) (lf 990910675210141716) (lf 1941713) (lf 1941713))) (node (node (lf 81605370651179753903570950) (lf 783713200205316126) (lf 990910678028714046) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 124809469067276) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 999900281741705228) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1720444884832141374) (lf 990910675344359446) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 963857191810515078) (lf 963864886311043116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759956) (lf 16846127130) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 6789122473134578204686) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227961) (lf 14899970074) (lf 3227961) (lf 3227961))) (node (node (lf 122606218043535) (lf 963869284760207412) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015844126878) (lf 1044959920737026108) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 846758097832853524) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 990906277968871456) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598021) (lf 13691314252) (lf 7969876242132420296752) (lf 598021)) (node (lf 1400875) (lf 983124) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 891789696731136012) (lf 5302214667) (lf 5302214667)) (node (lf 2056437) (lf 6125039690877872898070) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 963857187447685150) (lf 122060556337232) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 138003474399246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 999913475881435148) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 828752495148040218) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 918829986595913774) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136297) (lf 1044959918857977888) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810636) (lf 7969741115451901263886) (lf 1810636) (lf 1810636)) (node (lf 3162439) (lf 990883188224344096) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 639030) (lf 2617548835) (lf 2617548835)) (node (lf 1450145) (lf 1044959921273897028) (lf 1450145) (lf 1450145)) (node (lf 892971) (lf 7674566191972782178324) (lf 892971) (lf 892971)) (node (lf 3408249) (lf 990888686051000356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 14630469637) (lf 7674701319752812838968) (lf 1253521)) (node (lf 26941055082509) (lf 14630715482) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 999887087601975308) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131093) (lf 7305658333195195957270) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812111379) (lf 86867861733406) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 124809334915092) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 990873291411587086) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 855780690384781338) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 11677581358) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124557991190806554) (lf 1022425978204897318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 7010609502809062080526) (lf 1859747) (lf 1859747)) (node (lf 3342675) (lf 7674674284960909033504) (lf 3342675) (lf 3342675))) (node (node (lf 125906229436579) (lf 12482887738) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 16846143708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958059) (lf 7010510426915794632724) (lf 1958059) (lf 1958059)) (node (lf 8926511111) (lf 990910676283883556) (lf 8926511111) (lf 8926511111)))))) (node (node (node (node (node (lf 155655) (lf 918821190502694919) (lf 8560081975002093977638) (lf 155655)) (node (lf 6641602578041397330052) (lf 117660227125306) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878448541828) (lf 639588114645499916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1663147) (lf 7674638249566820237332) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 8456503303) (lf 990906279579484216) (lf 1646761)) (node (lf 97318390292621) (lf 8456700000) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 7010501415318493364236) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443547829) (lf 6936768487716607623190) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 119857371365406) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 1022405086409916438) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 6124994650483552600078) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211553) (lf 846777889042399258) (lf 3211553) (lf 3211553))) (node (node (lf 4093861909) (lf 963865984212058158) (lf 4093861909) (lf 4093861909)) (node (lf 1126004372998078634) (lf 1022420481317765168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678058756990325784612) (lf 8560136005003482988558) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424599) (lf 7010609512704666730528) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 11543830572) (lf 990906278371524646) (lf 1597579)) (node (lf 783718705347707014) (lf 125358016593996) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 6493920523659648335884) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 8560136008302017871892) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 983047) (lf 999907981544439868) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 1022408384273760268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322785372643846045710) (lf 7010555458514021908492) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13872496543863466164312) (lf 7969849206241004863510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84022336846697872777953286) (lf 837764092583657516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 124805307432986) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769429) (lf 855761998686928910) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 972885277557686298) (lf 3178801) (lf 3178801))) (node (node (lf 34636696870927) (lf 1035926877187260468) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 1022435875017654328) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 7674728328156437577760) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 1105974) (lf 7674692308155511570480) (lf 319495)) (node (lf 11342766245) (lf 117654187327572) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 7010438364923710062604) (lf 14564270277) (lf 14564270277)) (node (lf 15638077617) (lf 747680004065935382) (lf 15638077617) (lf 15638077617))) (node (node (lf 6420178585566483398790) (lf 783713203023888414) (lf 990900782826569796) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 1022405085873045518) (lf 105015105904807) (lf 105015105904807)) (node (lf 5839167571) (lf 999902480764993548) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 792721498568917018) (lf 3260675) (lf 3260675))) (node (node (lf 5972893719) (lf 1026915281496997932) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930791) (lf 1022413883174158368) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547386998810) (lf 7674566188674247294990) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3440955) (lf 6789140497428692369440) (lf 3440955) (lf 3440955))) (node (node (lf 999903581619609750) (lf 126455917625396) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819243169) (lf 1022435875420307518) (lf 12819243169) (lf 12819243169)) (node (lf 66527500754985) (lf 972858889278275604) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 122060555943968) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598041) (lf 1105998) (lf 8560226095687728234544) (lf 598041)) (node (lf 11611234467) (lf 14362083414) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1044912086343434252) (lf 14698504331) (lf 14698504331)) (node (lf 2023651) (lf 7231844335302459260950) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 7527109338470707314718) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1022405086275698708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 666610811921399822) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195157) (lf 792724797103849498) (lf 3195157) (lf 3195157))) (node (node (lf 14564139161) (lf 95663954509870) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750364184) (lf 1022424878559035428) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14967029918) (lf 7010555459613533536270) (lf 14967029918) (lf 14967029918)) (node (lf 3375433) (lf 7010555469509138186272) (lf 3375433) (lf 3375433))) (node (node (lf 12013854883) (lf 14362001462) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1044959921408114758) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 6493992585651732906004) (lf 811051) (lf 811051)) (node (lf 3187075) (lf 7674674287159932289060) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 86870478979102) (lf 990893084231794726) (lf 286731)) (node (lf 8412526040113757855876) (lf 125356808634426) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 6936615359831718608908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315497005) (lf 6936804515414115024916) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812045835) (lf 125352379449351) (lf 122060556140600) (lf 1812045835)) (node (lf 103915728511141) (lf 1035953267077333092) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 990882087370522636) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788350218387) (lf 125354929586206) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 837768498751226002) (lf 1022418280549646358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 7010438366023221690382) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 120958627545114) (lf 3227941) (lf 3227941))) (node (node (lf 4093911053) (lf 981880384734838830) (lf 4093911053) (lf 4093911053)) (node (lf 4094124077) (lf 1022425978875985968) (lf 4094124077) (lf 4094124077)) (node (lf 134705812644005) (lf 999903580410855438) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277145) (lf 7969840204539308245024) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 11678048302) (lf 122060555993126) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 688206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 7231790286609372577804) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 990896381558767636) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 1106046) (lf 999917877149237308) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 1022421578413490188) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 999895883695128588) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 999906879482658838) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546408279781031942) (lf 102266124582956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 124807186710554) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 972855590743392270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326257) (lf 122059078811674) (lf 3326257) (lf 3326257))) (node (node (lf 88521357582479) (lf 837768495193604148) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 1022421581634715708) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407143297191) (lf 7010438369321756573716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 8560172043696106668064) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 12483338298) (lf 8560136023695180660784) (lf 1368199)) (node (lf 11879653541) (lf 14362001492) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 720652908340920332) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 855766396733440022) (lf 974947) (lf 974947))) (node (node (lf 783713206178758790) (lf 810734797969588254) (lf 8560226106682844512324) (lf 783713206178758790)) (node (lf 131403384938639) (lf 1022418280012775438) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 990896381021896716) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3178761) (lf 882793492458504218) (lf 3178761) (lf 3178761))) (node (node (lf 3825475609) (lf 94566456688684) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 1022424878290599968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 8560009904213916385294) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 990882088712699936) (lf 3350935) (lf 3350935))) (node (node (lf 6509830175) (lf 12080627764) (lf 6509830175) (lf 6509830175)) (node (lf 1548473) (lf 122058542178366) (lf 1548473) (lf 1548473)) (node (lf 13282196222757233557544) (lf 6051252713483388846100) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359091) (lf 6936723459416915230756) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 6443139079) (lf 1044957171152650288) (lf 1253511)) (node (lf 12550791339) (lf 14362280022) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386436) (lf 6789122472035066576908) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056371) (lf 990879889018322966) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 837756400565698590) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1022418280415428628) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788998) (lf 6493920524759159963662) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 936839987327189018) (lf 3162391) (lf 3162391))) (node (node (lf 3959676955) (lf 837765193437495342) (lf 3959676955) (lf 3959676955)) (node (lf 12416622745) (lf 138003608797220) (lf 12416622745) (lf 12416622745)) (node (lf 193520556769312) (lf 990888684574605326) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490125) (lf 7969786161343779700768) (lf 3490125) (lf 3490125))) (node (node (lf 55528894308389) (lf 1035953265466703926) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 120960775381080) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 7231862348601457147924) (lf 1941731) (lf 1941731)) (node (lf 3383707) (lf 7674692301558441803812) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 10603446277) (lf 7969840207837843128358) (lf 1204357)) (node (lf 30239724199971) (lf 102263038083130) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023060679) (lf 7674485122781442850828) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 990893083023835156) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 15301927012) (lf 7969849227131725791292) (lf 13624254603)) (node (lf 130304812884133) (lf 15436071014) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 6936723446222775697420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800663) (lf 999900282412793878) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190675) (lf 86869875294238) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 1022425977131155478) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 7969669057857863204878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 972880879511109658) (lf 3211559) (lf 3211559))) (node (node (lf 18144022454295) (lf 125356003328046) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399665325) (lf 138003474677808) (lf 103916399665325) (lf 103916399665325)) (node (lf 8707908163813707907236) (lf 8560181040999756775438) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391835) (lf 7231979448788838760480) (lf 3391835) (lf 3391835)))) (node (node (node (lf 565253) (lf 12080701492) (lf 7231952435987167510576) (lf 565253)) (node (lf 3825541159) (lf 786510) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 999880490532110348) (lf 7047094345) (lf 7047094345)) (node (lf 1941737) (lf 990906277163565076) (lf 1941737) (lf 1941737))) (node (node (lf 43432789811215) (lf 94568603549726) (lf 999907981678657598) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 1022435872064864268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 7674674273965792755724) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056379) (lf 999907978994302998) (lf 2056379) (lf 2056379))) (node (node (lf 7895918115861830975622) (lf 963864884029325356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 124808529051674) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374549144) (lf 6051252710184853962766) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473719) (lf 1044949469739221018) (lf 3473719) (lf 3473719))) (node (node (lf 122606352326799) (lf 1026919677798547508) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 972880880249536572) (lf 12819325087) (lf 12819325087)) (node (lf 8781695141208057757862) (lf 747678904554307604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 999907979665391648) (lf 3359079) (lf 3359079)))) (node (node (node (lf 335879) (lf 13690830853) (lf 7969849220534656024624) (lf 335879)) (node (lf 15637815465) (lf 8456503380) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 828739301008424972) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 972859988789903382) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 98966650126366) (lf 122060556255302) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1022431474152505358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 999907978323214348) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 120957016735770) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 98967723868206) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 124809335013408) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868874) (lf 6936723447322287325198) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227973) (lf 6936723457217891975200) (lf 3227973) (lf 3227973))) (node (node (lf 10805829785) (lf 12482723894) (lf 10805829785) (lf 10805829785)) (node (lf 12416589985) (lf 1022435875822960708) (lf 12416589985) (lf 12416589985)) (node (lf 15638241481) (lf 6936696429023057936404) (lf 15638241481) (lf 15638241481)) (node (lf 3539315) (lf 6936768495413189017636) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253509) (lf 688135) (lf 990895284463042616) (lf 1253509)) (node (lf 6862972516324592599178) (lf 8486529214475047567450) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301387) (lf 7674566187574735667212) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 7231862349700968775702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 10603839518) (lf 14027071633) (lf 14027071633)) (node (lf 1450153) (lf 1130511268542185492) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 7231790287708884205582) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293463) (lf 1044926379994693658) (lf 3293463) (lf 3293463))) (node (node (lf 6107127819) (lf 837765196658720814) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550665770) (lf 1022420480646676518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 7305739393590442262542) (lf 1876195) (lf 1876195)) (node (lf 3211601) (lf 6936804522011184791584) (lf 3211601) (lf 3211601))) (node (node (lf 88255274414891845003001860) (lf 8456699958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 138003609223256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 6494001592850987663380) (lf 1958115) (lf 1958115)) (node (lf 3506559) (lf 990896382632509476) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 918828887084204039) (lf 990896382766727206) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 112158239785036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 666609712409772044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 7674692292762348781588) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 15436144742) (lf 7674728343549600366652) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1022399588180606988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139655) (lf 990883186882166796) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 990895282181341206) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966248267908) (lf 783720901215895596) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 138003474464790) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 747675606019424270) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 936853181466918938) (lf 3375405) (lf 3375405))) (node (node (lf 34636831121431) (lf 11677925422) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148527) (lf 1022420481854636088) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 999917874062229518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 990896382364074016) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1613957) (lf 8053506055) (lf 8560118009296671146032) (lf 1613957)) (node (lf 7046766629) (lf 15435874382) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 6051207673089068548108) (lf 14027399367) (lf 14027399367)) (node (lf 1941681) (lf 999917874464882708) (lf 1941681) (lf 1941681))) (node (node (lf 81605370723237347941498886) (lf 6862972508620426952734) (lf 999917877283455038) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 138003608600588) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 7010609501709550452748) (lf 14027432137) (lf 14027432137)) (node (lf 1720444884832075838) (lf 999917874599100438) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1253401) (lf 117659287601196) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 16846143514) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564262040) (lf 6936696425724523053070) (lf 14564262040) (lf 14564262040)) (node (lf 3277113) (lf 127558113624090) (lf 3277113) (lf 3277113))) (node (node (lf 122608365592727) (lf 119858847760436) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341473) (lf 1022424880303865918) (lf 12819341473) (lf 12819341473)) (node (lf 66527500755045) (lf 855765297221812244) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 8560226086891635212320) (lf 3228009) (lf 3228009)))) (node (node (node (lf 204817) (lf 112159246762060) (lf 7674737344151785357360) (lf 204817)) (node (lf 3154485291) (lf 8456699988) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 936825693675929612) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 6493974572352735019030) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 86867861487646) (lf 122060556402776) (lf 5435957261)) (node (lf 1450033) (lf 124809469083662) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 990910674673270796) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244303) (lf 846766893925957658) (lf 3244303) (lf 3244303))) (node (node (lf 12416393365) (lf 95662746550318) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136281) (lf 1022408385884373028) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245099679) (lf 990883187016384526) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211591) (lf 999890387479085088) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 8456355894) (lf 11208532131) (lf 11208532131)) (node (lf 855787295642878112) (lf 1022435875957178438) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 909411) (lf 7969714097152671875092) (lf 909411) (lf 909411)) (node (lf 3424633) (lf 999895885305741348) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 786437) (lf 7969849224932702535736) (lf 1384593)) (node (lf 33538393350157) (lf 14630764634) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 8560009903114404757516) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121131061) (lf 7674593214670058078230) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812127763) (lf 86869472346142) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 138003474448404) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 999880490666328078) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 936845484885409818) (lf 3277083) (lf 3277083))) (node (node (lf 2214813717) (lf 95665967972398) (lf 2214813717) (lf 2214813717)) (node (lf 9224227824150620029098) (lf 124809335062566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 7674692289463813898254) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 7969822190140798730272) (lf 3375445) (lf 3375445))) (node (node (lf 99517413531813) (lf 102263037739066) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 127558584336488) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 999890386673778708) (lf 1859787) (lf 1859787)) (node (lf 783713199668314117) (lf 6789194543922755797030) (lf 783713199668314117) (lf 783713199668314117)))))))
set_option maxRecDepth 524288 in
private def p28802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x441e01d9106826f013409b4139809a04e209ec04d027904ee026813a819b012c06640c78096031a064c04b019102be01c80ae816700e4059411b8076046a09ac04d0269047e01d811e8b2b15dc2ca45998aee16622dcc5790b7116de2bc85b68b6b15e42da45b38af216ca103c03d040d083e01e820e841700f4105420d807a0832201c03f0805100601f8400880f00fc2034405807e10121bfc6b706fd0e0e35b8382870b1adc1c245978aee165a2cdc5770b3547a602591e8a3b300f48ec51938d6a464a3e2c04f0f891b0e3618014a3e3031c04c91ef813618228f6cc3d1b4e061472251eb8c0209d4139867709a7134c26a802ea1d318042ff809d22d11dce800903306963a1a360c6af0c4a12a436090e90ee547a607691e4a3cf0fac20e51e5813603228f1c04b009e0b5a8f0c6b10d6628228efc627017244448aa82b8850718340f88282a3bb15f4300820b054129b622a84b309511a5634a869714d9476e0bf818b18c54766038801f041542de6c790bb094642da767cf991a82128c7cd4e679a3a30240c28ce89a87350c73381a31d9d475e76b8e6f0346352a2d1c5750c461a7410c85a2a3ab0bd415351d385ea09a415051d188b643aa8e7c185164d3b167638dd3030a31b26e8cec518d606146e851cd9dd237e40bf8f54a38f00ec01c803d238d1dc63e68770a397472463881851d9547260bf818b18b1471e6f68f4b0316321a8e2c2331705470e15e82c3070d470631585b48f2b1e543f787a30ad91ece3e687b28da71f64369806a8ef31de403551bf82b2022215fc2bf04511e263c486ef8fce1bba3e8c7eb0fa21962373c7e90dcd46f607d8128a3771cf439451b5875a25d23e9c9d7236a27e239ac7e10e691e363f087d30cb11cc63f587308dbb1f9c36e47098f1a1f643844777873e27e236dc7770fd21b6a8dcc16501ea02228dbc3a3236b0e9c4b551b381ee02228d8c3f109bd1b5603586d50f1d46be03584bd0ef31b4c3ec8778a35b010c018808d01a602ec0fb86df0e1f1f6438751ab82ce02228d4c2ef234f18b416c51a589a20fb420d51a3a326155430484d909ae09ac133802ea343073c2b8516d861a0c2c8b6519f8d660e8c3d55103a2061e523c3c7e10f0d46763a8874a8f7b1f343de51598d660e8c8ac519b8d660c0c1d08376a3331e942b7515b8aea456a8cbc6950c3e1ae28cac0eb0191464e2ff86710aa9464630780a308e1463e2248088a1cf1adc872838521ce0c2c1869170a31b1b5403550e58d6e181c139827521c91cf63ec873c8e831e843a047c98b5a176a2f5c7c90bd5462e31682d4a31318b4304516f8d6e19d4185830d22de155a8c3c6b704de0ed41c1518584de18228c1c67306160c348b68608a3031fbc3ca46bf8d5e1afa8bfc6b704ea0e128bec081010a076a8bdc3cb218145e631286be8f571a6435e46cb8d961eaa29cc51f09e114d629a80850a71459e35b91668a331adc8b245138a3219a428946bb8c4e1abc34c83ad0d7545de10c901ea2eb1abc34a861f0d7516962ba85a4a2e7093412385948f8b15e42be82288d9b1b343e285ea8f2f1fac3cb517188ce45be232802ea2db118c22f802ea2d71ae4364c6c90f2d1eee3dd87f2a2d315ec2be802ea2cf0edc1c3516589a2157c2ab51638d2e1ae23b6c7cd0ed9458630d912ea2bf1abc35d515d83ce08ba3ddc7e10f75456e20585a4a2b30c0c1bb515784c60c0c1be46b98d5e1ae2392c7cd0e49455639287cd0fe9454e113862f0455454602782270c5e445a36ac7cb0da90d0e1f3841c867300f412381df04150a4e19c8663068502ae01c82930155453e2688550a29b04240838676a2970c141bf5149829e054c6a4514789e613e433b51459f623ecc2148fba9f6310ac21a8fb0a28716b42219122a28315e42d78608a27f077c10482070d0e0cf289ec1df041144ee19e83390d0e094c2ed513580a244d289cc04f04ca099c11451379f3210b47d14fb98492091c14f4fa59f4a10a42138fa69f4b3ec42178fa49f5f44dc7dc84271f5d44de21684331f4944d61f5841aa267079413b5131887a10fc249512f8d6e09a43044f43846a08ec7a1512d846a090c7b05123809e448a895c04f04960222894c24106c9449e132861b224b11843045123845600b420f45038a12140c33b512180a2110c044511f852a446a88ed11b015a186c14f511b807202aa386c7e90e19445e1239116a2330f0c1eb83cd2081445e02781df0455445615f804f049208b23aec7e70eb9444e1d280b9035544463578699075e1b02887c3b70f39441e082811c86f71abc1d4910706f5443603e8536a217131c28f84ee8e871fbc3a151098d5e0c0c34c837d220f43d435d5105a1f215b2881c7ef0f451b2636487f088e312cc22a8470a1c7438c2ab5101896615c23cec6b704d20e541c147458d5e1d143a486c90d961fc43ce86b90bc2151a142c60f050943c62b986830c1a43c287fc305068143f6259851f0ad9164e2bb8592a1f71ad4230855486f71abc1d4816f071e09841bd50f98fda1e8a87bc3ff005d43d63f890f38fd61d12142c0a3050943c60f88588a1df12cc2b647c78d5e189c12f86bb0bd61fc43f587c6a1db0c2c11550eb8d6213242a147ed8fde1fb21c0c6b7070143a636587f6a1cf155433a8384a1cb1554871c4d709b200ba870c3eb0845) (q (ReplayFast.packedGroup 6 0x10dc7cc8fa307ce0d0c20285ad0afe16447ac8f4b0696077418b812b03ee1c4c37b51378c864adc89b52bb80de01dc041826504e2081c184802e817f023405f52b9885e3e6c21986431f454ade27b8fa0a56b163420252b38126039c064464f8c9e195487ad15f21ea0dda958c095255f03cc05652ad849e082a955c19d02864a8c07f86df25531bcc094518f807e463a57bc033006e2bda953c6d70fb54a9606b80d51ed94a8e04880bca543038c06c8d3aa0bb10d4217905ca53f00cc01b80351bdd33de019803719ed4a7611a822097db10d45f647678ece173a834cf7120d215ac831529b89a6145294cc66b0cea145294bc10f005d43ae21e90eaa52b07740f9529385220822948c6bf21f215c2947c2190fa9438e10b90e2a51b058408f431f84d20e0a180c08103b507b618081ed063d4a2e1868384a513147c08984c709c54a1e07780b2a50b055c09d528381d20332940c0e7016549fe313915ea4fb068c6a0527b82260c7292ac4c724a949e63058588a4ef09bc1c3445788ae11ca36dc68d0d79029636d80a4a4eb01f408c468383e21a0c2c25273875e1eaa938c2fd0f1949be1d886bca4db0ec431386bea43b0e5490e526b84ca0a8a934c26505b1499e1328608a4cb13242a2458987ea16228f5c2050681452e18291eb2295498e3c087f0a4c347ac1c2525f8d4219da92ec61724b71a1c2c952598bca150a92bc093005d491e1da9246a22318948885255824a1484278525382aa04d2928c3050709493e1028594a49b1eec2d1524b860a0e02884c6292211492613a8382a48f09bc90842b5817218a415a5245832e066c7535243810e020c29f5241842216ea29cc4c70a7148fe30382a2a47b0c0c1bc523b82b604ea91cc0ef092d48de125822ca46b01fc04181daa467058c0ed807f06e148c60b78378a45f0c1419e522d87a60b52915c4af0ae13afe75f819d1b3d0a5e14b8608a453055c09a52278dce1b3a912c2050c32166a911c6cb0add488634b851f0d7a487e87c856ea43b09a41bf521b886e09143bcc7790975486604c80cea42f09a49085215812a446a909c1f9053d48461c9914aa3f70ed48fd45e18fda150c2f086b8a41f16f420485b2a41716cc2dc85ed0c5e45cc9058226a41b18bc2d9520b83be1652904c3e70835481e12682268eb70fdc3ad806a8f631ec43ed52058fa21fc2901c355067548060ac8134a3ff19ec2df86a8a3fb0b6416d826d045547ee137837ea3f3453408d51f78da247d639682e8a3e716fc8abc60b22ad440e0e78171220547c637786c6a2071514881856ea3bf160c26f87850f69477607680cca3ab149c2b651d381ee076a8e4c4f70a79470e22d8542a37b19f429386a6a3471b4439682eaa2af0fd42c1513f8a461a9a88ec0eb0199442612f85eaa1d70f9c20f50e38d861b1a3f7c5210d4d1fae22b90ea8fd31ad48d147e7809647c23f0c57723b91f7e35a90e28fb300f489f47d7807244723eac3ab23bd1f3e1d191088f9b1adc8e147cb831a47223e1c04523791f0630a91d48f7f18548e942bf809e0afa3dbc39f22ad1eae35787aa8b0715cc2c145a18aea16820fac03503e907de01a81f683e700d40f943f9806e0fe21fbc03707ed0fee01b83fa814b00c4052412b808a04aa094c045025104be022812e825b01140964127808a049a08ac033022902ee02180ba817f010c05f40bd808602f2060c04301810876023821c843f011c10f421b808e086a1fec03707f908860238220881f0124207441180921042206c0490819104e02484128d7b1abc35e47018fd61c023c0c7eb0f011b5e3f786d68f631fbc3db40158f9600523acc7cb0eb11c6e3e5871a8e231f2c388472b8f961caa370c7cb0dc11d8e3e587628f5b1f643df47578fb21d5a38cc7d90e311bce3ec86f28dd31f6437447618fb21d823c2c7ad0f091dbe3d6876e8e0b1eb438245eb8f9a17aa3d0c7e10fbd1cce3f087328f071f843c1474f8fc21ec2267c74f099d1d6e3a7875a8f271d3c3e1477d8e9e1e4a3bdc74f0ef51d963a787648ecf1e843e0474d8f421d32396c7a10e591c763d0871c8e271e8438946c58fd21b123aac7e90ea91bee3f486fa8d871f9c36147158fce1c5232cc7d70cb11b663ea86588daf1f3c32c44cf8efa133a21dc767087501ae36c806a8da31b5c03546cf8da201aa363c6cf00d5005636380148d8b1b1400a475187ea182c3408473013e0a940f585888e971d2c3a887f922bd45e6357917886ef1acc1bb437d8d660df21bcc6b306f1151e35885468a871ac42a145458d6215122a4c6b10a9116162b985848b0f15cc2c345898ae616228f3c05123cd479602591e4a32b012c8ca51c18af247028d2c051234946a613291a8a2bb013c8ae5151848e45428a9c04f22a502ae07880aaa2e715dc8b9434380a20d0a8b1c62522c5459635a9164a29f1ad48a7514b8d6e452a89ec2472279450e1269142844f013c1134229809e08a2115c04f045508be027822e883f014420f442380a2108a20ec0510839106e028841a8843014421050e180a24382116c04f0459082601e8208a1db013c87645538d6a154a2a8c6b50aa10e1e35b83868aaf1ad42ab454f8d6a153a2aac6b50aa902c601c80b0815b00e405643ef8af60fba08ec03b0239046601d81188197012c06540cf8096033a2ddc5790b75) (ReplayFast.packedGroup 6 0x380c0348065046203e40118b871712501c973868725a2176aa04c0c91ac9501e0828e031df6042c32d833d280b05fca01c3db1ec95006034806501f2008c968c081088611342278449208a411c824904309ba0454375875925a24ffe234846d015a32929fec10d00524b9c19092b8a7f708ac80053f989ba100482153f787ce10f420053f58906130a9f9c6a527e30f6c81953ef885210329f6c25901114fae0a28245024e0da49f4c7410ded4f9e1669040a7cb06540ce93e3a56635929f0c09301ce02b29efc25322414f76225853ca7b708dc1199033065e3f5a966c04925994f6600b801d01114f5e8a6811886430cc41908676a7ab01f4040853ea76f4b9c9db53d3889613dc20d53d180920f8c3ad53cf84b2176a9e6c095012e18229e5c44b02b613ec29b52c188924b029e4c2b101754c9e1239326a78f128c05e53c5835e4aca9e1c0e7223512ee01c80ef0111029621780d908da023405284baa783109c1f1840d07ee0b163aa875e857b0af41628608a77f1094040875325a211a405653bd89da04a2057c0f308f2025c057537f846e4dfa9ddc4430b5a479a384c7090a5d4ee62c78338a76f056c27d8136a76b011c9d9c6d10e820d929d8c02d00521014042811aa75f020403f8405005a082a9d6c23d06920d929d5c16102314436040910ca753130c9d3c61309354e9604c82bd0195482621e9208a74700dc218918ca74311142408400a73f024405d4c1f86664d0a3e5c7cb183e060c6155395a72a063c0c18aa097872f1c2b58bc2a5570354955539d967215ac59b4aef96c62d845cf831915dd2b5e06a8ad6a7371fb435e5399828203ec093537f868e0d928e2d37f238a2dc2008c01103e54e5e0738093018d4e56597818115594e4e0118118a7234634352873f06d52cb65cf818316592cd65d9818316694ab62bb857d25594e3e0b0853ea71b0624593538b964e061c573538981ca035c56b53878aee15ec526538582aa041408c4b6396c62bc41898ae896c70c5418b8b62a707020c0ff811ea703121c056537f847e08e45af537da6fa06340c18ae4a6fb2bc40bf8b2ea6f7036c0718ab4949b12342034a49949229329bcc033006e2bd29bbc01b00da02b29bac32f26794dce9b08118a6e3024c065536f9f7208aa5ced36f173a08d45c1536f848608e45b9536d831a2ef29a5c44126954dae5a7817f16652b8e57c84ed15c54da60ae811ea6cf04a43c4852ea6cb1b7405d533d8aee15f499e536397521a945f85361804602b29afc581169d4d760a18128a6b71d6437a53598092011458b535781c2468a525c0ad0046046a524c5770af2292c2df8a48a6ab199c33885790af6107428b53538af215f411553518bd215229a7c5770afa094c10551df8c160fd48ef534d8aee15ec202534b8af215ec27b841ea6930ab4173534789021114201534596e22c0c18b8baca687057c08f53418fe243cc1bc533f81e6130a99ec25104152fd63f9917497c72f8c5fa84ed16414cee22d8546a49f1a1c92747c988861f2236ac6d50a5d4ce6368874122514cde21583e309ba104429887630f1d4cd60f3830ea6670ce499393318c32164a7ccc15b1f311f2612687c8911f1a942c0888ea65f0f9c202532d8b6208aa995c24b04554ca6082815502714c9e0ef8206a64b03c488d532385624002990c30b04e60dfa2ddc5bb240e16ca98fc59b04a6164a76fc1350a3204e26f5cedf190a06146f5531d998e3fcc13e904ca47303dc91c531b8c920f7a978c5270d1a4bc42b75319809a012c0e55317a2de4c541c3516f8cea45ba98ac60704e609d43ef420f84a2083a989c6130c954c461db924aa61f055c09b50e58cea152c8728386a61b00a4113530b82b204ea984c385260f0f041c3516f8aae119c8b7530588c24592981c3990675168635387b10b411cc639887dca603457c2f1837689b71ccc3d0878d063a136c35552ff8d4216ca97ec7b30f351dbe3b787b4a5f7094c10742f38d1a1ae2152c29f054a0bcc05652038fea1fcc3d987a10b0a1aa40f59202a5f319ac19d52f7840a186414f52f58fda457a979c2a7054607e4135802ea5e343e435c524f8c32493a8a5c6b722954bbe8a692e0a5db0ac410d52eb862e07ca974c13925cf043408586768dc71d94371449d89ba03ec08a4495893a17cc24a52e5892211fc30452e3861609cc1c252e182ba046296fc59f04394b760ac824b06e14b6e1a6859f043d4b6601880df0d8d4b5e2d484fd083d07be0f783faa5ab1a1c2cd52b788864ada969c7650df14b4626e83e307ed3ade02480451d6d0b9e368872d05cd24f60938011043524e62f685fb093124de49c85270a4624da49cc9390a3e24f2933c61b24cd4b3e0b2853ca59b10b436952cb8be6181c14f52c986da0f7a963c47909121822962c14d01f613b409552c386120dc2960c59108094afe015841aa57b094c014914d066e4ae62c7820a9f2f091c11340679f2e3e7403384250a7d4ade2d6841c9f3313fc09c4f9788623e5c21a8f9b1f3e120421c8fa308623e5c2158f9907ce109420181f78ba21072033c0671f3a10c47cb842b1f320f9c212840100ce3e742188f97086a07da89bc34b03ba087a033c0670a693d2e03e84c283ef3e6c2408f9e80cf4ae47cb84eb02b639940b08dd901f6059c7bc806700d2109489b8f9b0852))) (q (q (ReplayFast.packedGroup 6 0x7be0b280f727b10296052904503ee07ba190c07d06e107de221802b03ed07be0529045024200a41058309258600a4105844300562e1c5c485db0b520c8426a841a814b380c01583f9014a41240f780b789da0504022803300ca03e4011802907c613742c5849d0622082c2bf83fb0ea61d543ae86ef016e1b3a2c5c4ed008a019407c80230dca1bac3ae86ef231a02de20693bd01a202dc198c195281102961fc80a51c060504022803300ca00a45c38b89089e0d8482183e3258a1b1c95e875d04160c24198913b0b3a162c20852c58242007400b802901a202240b3816520661dcc7b28349044e03549f352bd889e00a429f812102ce1dcc2e8822a87f3109c1b09042814b380c0a08033014a41241b0904307f214d229dc48720950fe61f1844f008a019407c801d002e13ac095853b0de21bd42ce8755231a034404481651eca176c06d80e30afe329482383f908d24cfa373c6ef0255162e27585348a7704ac297d2d308210cc6184844f0046007400b802927720cc42ed84d324bd0d8601592c0814b00a401580a503df4b0482140a5a58a1bc4373814106c212742bf8311041501a60a0804500ca008c2268449208e410c96c93bf19490196014823100d2029474381ef206608f41228fd7209e0194221844f0892411482490430a76380c297831106ae082c2bf83608a7707bc8198245209e08f47eb8237200208c40148b87171214ea032c1ef20660914827823d1fae08dc800823100522e1c5c480650a771bb495e406583de40cc11b9001046200a4032822a86c313741f192c526b60fea032c02b03de40cc11e8fd7048a413c96090431c0608dc80080a51d0e01942ce85ad208a14ec824852f09da0d8499b453b805607bc819823d1fae091482792c1208608dc80085ad208a0f8c9ed859d1c06162c29d816525773d943b2c17f1df5162e0f79033048a413c11e8fd7005208c4105858b040e08dc80080a51d0e01a403280f9003a13ac20892bb0eca0a8c37c8efb0252065c7b293e582ca12ea9edc1ef014a0c24961c33d0cc2043a95dc02904ca089a383c5910bb507be0528e8700562e1c5c48707208a07bc188830925764b0c70193db06824b04821852f20924ee48a3904c8a5f0f8c03480650a5e127426e857f0dd61d641fd53dba586380c95d81ef06221c1c82280a51d0e00ac3439413208614bc8248167265b113c29f52c3a57607bc184823100522e1c5c4810906664f6c33b90010ddb16ac115452f89da01a4032849d09ba1b9437586ed0eba1d643be94170a5d4aee0f783090e0e0294014904f257608fc3348fd7065e043a95cd2b324d11d7e65282c5891a412a10ac023223507be118802900562e1c5c482c503de413c11f82391fae4004103820b2662089c8a9861904ca0dc41518609010a11f420041ef858a1c1c82280a51d0e01a411880290056163482484ed03de15fc2e8822b200208cc7eb92c120860f8c3af8e0309ba0fec3a9875d0dde104410a92c48ebf057c1b841ef814a3a1c118802900562e1c5c4820b1fae08cc800822b0b3a16ac8a68e0303de50522c6c16706e107be1f1806909da10443af86e70eaa07ba162c707208a02947438069046200a432d92bb06e2059c0af90491c0613b495c8fd704664004115859d0d1215fc2c6904307c6137420882c507f54aee118904f0472400411591530b651f262d6822a8e1313ac20d47078f921c24701870728051c261188029170e2e240af914d06e24f6c99690008e0f1f24a0c90490462008c00e8017005200ac5c38b890e0e134ca038709200208ac11385ad0d42413c33b823f25860c247eb820704164cc495d861908020a8c23e91408e135064824870709d60294743806900ca018401582390466413c7eb92c120861374384856b0c86411a384c70927c9501e1188443082e501a383c0a51d0e01940308231005650749f287070dce4afc042843d06e2410c188849ca83b15ac823843f08351f2605282310cc2198c3e4837102be043aa0dc22720014f960ea818b27ca32923e4c6610cb62e1c5c483210d0e3f5c119823f20021f24827541982ce110429d84f72099505e034823107c6103420883f70b3a12cc2ed844d208d07be0348065093a13740f75415a086504e2248404a823110c20f5331840e4cc41055405830a32940779401891a02b29dcc1670787113c29d40a584620294819815907854b4600e8017088a46ca2d3c0ef015902960828e031df602940ab940c814b09148278231005208dc800822b0b5a4114015823d1fae2e1c5c485ab25ce4ee4960904307c60c442ce822706aa041408587d90b4e380c034806501f2029482484dd022a1b943ae841109d604ec82681bf037a49a2052c02b047a3f5c122904f046200a411b900104564b048218355020a042c3ec82790b5a41147018efb089e0294a0643c387860dc2052c01d002e022425d80e901ee32946b29047094602921e1c159280a413c9688311020a380c77d810d0462007400b8b8717120f0c80082331fae0c84350813b280205fc04481d91ec90f0e0828e031df60f0ca06c17f1ec94f9e9f38d64878708c40149153044e008c1e1940d035e503e07480c8a81b04147018efb004649a40c28ca5281703bc88d5405820a380c77d8245280a40ca968c23100524b44a03d04f04724fea968c311020a) (ReplayFast.packedGroup 6 0x410c015843d0802075401b90431df602dc7b281810ebd07560158013020e042405e80b71eca038c0828e8702863bec0cb804500ca03e4363918d0dde1c2c09484eb06c2411420d8441209215ac0ea43f7888202221b0c013020a3a1c07c80b71eca050c77d81970dde04a427593bd0a6a4122153c091278d07be0158013020e042405e80b71eca038c0828e8702863bec0cb804500ca03e415386c70dde07bc094904509d64ef4824816107850a9e0158037006a410c9608fd683df110c07c80131df6041474380b71eca00ac0a181970e1102f621284370852413c8228b87171210bc21a9043054e412205bc0130212041c00e802b170e2e240ae80b7208e02f49ec84bb194a07bc21b842f086a10a4827904320924114153d2b525ae19da0f7cefb020a3a1c0748d650346023c01880d1008a01940f79045278e1b7c3698147271e41220f7cefb020a3a1c0d18031008a019407c802b271e41240a38752817b004c0828e87017a05149f840bd817a41242209045088e410c01b844f209e020405b9047002605740ed80650e22413205ec425010202dc823801302ba041474380451df6019401180290056051c0f79045087a410c01b8331017a13ac82682a70d8e1b740ed81b703723594820939f0552089c04893c9200102f601b81051d0e051c022806501f204a437a80bd231907be00981051d0e051c04080b7208e3bec07c802303de1bbc9de8331832a068ca0441ef83de410c0828e87028e1094040804500ca008c96c877283df041474384ed028e109404080f900460f8c0f7875d0dde0cc420641ef806e04147438147008a019436380bd8df2413205bc01302ba041474380f9003a005c01481ef01ee4b4482480892086051c212844d087e413c82284ed07c6076c0ca93bd0dea1d8c3ac40138046380c77d8413017a412400984dd20865014825401388260fe405b8efb0026413c05e904908720fdc701803300ca03e4011802906c206140408ca52096169c9e2940108d235948218043231a1b3c375875507fa0452209cefb281a380a1fcc0d1016e007400b83f90112055c7b280d501b63594652841320990fe604283f88eb302fc20843f9804602dc1fc8ca501a241342098d6501aa3d9424ec1b303b5104e0de92b287f3034406d80d31eca35940d780c8854f106c21f8759208d02fe2ce859f27f502de74380450026413c05e904908720fdc701803300ca00a41fc904509da1d947b280b720860a9c06880ef01d203dc96686c7194a359482386df0eba128c05f84130552167ca0d40b7817a41242768013209e10e41fb8e0309ba0f8c05b8fd70b020fec3aa878b27e614c2153c013209e02f4824843907ee380c032802b054e411c968844502c640cc352904b09024fe420185310afe1d9c3c842a78026413c05e904907ee380c011849d054e1dce652847ba802412a153c013209e02f4824816320661a94042804508720fdc701803300ca03e4014802b170e2e2406f92d9231a412c377878f025614c4153834927f2454c113904108f6122c1638608893b011421c80650046412ca008ca525b21bbc3e1819503b50fe6743802307f2020421f843d208e410c9ff904d093a1d6607186f91ec9127605e90491c0613740228013209e10e41fb803300ca00a48c686cf0dd61d5424e83fd87fa0c442bf858104163f5a37cc0df01b232946b281b725650fe670187651eca4afc2758e87008a004c82780bd209210e41fb8e030066019407c801d002e0fe409486f70dea1be43a0918d0efa0344044816320661a94298811306d50fe67438e03032a3bec0c281a307f11d4e36387098dde1b963848128860303cc9c042c581da032205ece0325760fdc009904f1c0600cc032801d002e05940f79047086e0b1474380450dca41148268711060212ec0448ca501a203a496c8d650dba128c04680bd03520f2c820430182ca0c02388c195036e3bec6b280d90122128c96686df01791b96826844102ca4722162c165058a411422084ff0a790b16009904f03de411c1fb8e031df60b140c28ca4858b3bec0b2803300ca008c07782c503b64f140ca8d6501b24b3436f92a283df112c0f743f79c06052c819814928050b16251904d1aca06f406442a782ae058c3b9406988364112009ce0300264aec03480a5994a061477d40698046007407780ad00d2412426e82c5208501a622793e48027380c95d8e0300d202947eb80131df50a7614e85f5054d004e1b08e8702820194011801d030a329482584bb01de446c0568487280a05940b1827908d2411c82190492066417418b849d0dd61c443ac81f300260fda1b0c01d1df605fc0c28f65194a055c25d406981021094221844d089e112482290472092410c0a680691d0e0d8495d4069889e41240a684492086110c82283e3089a411c212808101f2008c27680690eba1bbc9f78331a77a128c1984361806601940118efb030a32949e280ad1aca11a495e40a59c0600cc0328023003a02947438efb06c21b947b281570ea644ec0c28ca5209612ec07793c5015a121ca0284431aca11a48239043208a4af606c93d0a277055c01592c12086137499690488ea72e1c5c4814d0296412481993fd0a024ee2372c7651c050fe69f18ca486c30294743802b084a0fe48228361208610c4824858b89fe106a0fbd3d32099)) (q (ReplayFast.packedGroup 6 0x1d1c2a485e50f194f6e132932fa65e4c7c800829ea7a715d434790f6a7a3148427153c98d661e643cf878d233a179c1be44db8cfa136a224d045249e112420051eb8d0e47aa9e3c69313f144963099124a4e31a4c93853c3a7ee165a9dfc6a123813a5e7028efd030a329a307c60f0bd535ee7c18d7b1d2d4ef60c38ec8872f09a4182839707094c561378382a2df4c548b7838483fb1a1c0fe4e0b9226238c10c88ca891f382c7818185195911f623e848f0c1132de7858cb703023df29dccf0f1f02060465d53ada79a02b23bec6dd0ef94e9607880b287d30fa420341fd8c2e164c0fe859486c30d847b253a3a5d64bb420053a19d8e0624636436186c232929cfc5950b3210f41f3861708014e0634885210d554dc67b88e0b02fe3c0a9b2ce171e1e061465d535b80a210640175337a116385c26e9082a65f0a8c9f082d2a63f0a8c9f09268a61719d42aa519585aa465416e45aba64e16ac2ca52f986160e1a976d2eb010e11249765173a2e608a2976c2070b2907de01581f6a1ef1ac426487d083fb07f487b52eb8b364c7c10343bb84de0eec1c3473784320d3c15987250e6d4b7e32d92f8a427099c90952db819e02641c24137820a04da96bd30b0276055419e51718cea0c248b88556a2c311848b052d1a1e60df2962c61504d20a7a961c5bf0b454b06316826505de185416a8339053d4afe13286150c1106ae31380b90356457a152c02504ce0a9295ec2ff071a48c295dc35b0d261aa2930c6b724c14ad60e08566a54b109c9e8474b8d321d2a951c1432759494e08292528c9f177c32752558d3e49523f0c5ef0fc11f6612387d89df70c0c77d4765828e1d92372c04d0dc912262438488854f036415352a181b24f1a94ac1472779103e232840ea52711e499f526b84724b7a92dc23d25d547fe34791fe8a03056c280470784a61c1a912c16527b90fe623183f8a3df09642c647c9849a1f228d9c233252946ae1279292a2ab0364952515181ca4a823e1c1410f850afe12482be8f6f1acc3db513d81ae0ba49b28726a277024c9e1511981d64e92886c43d265d43660739370a0bb111c9a650458d0e4892821c43f23cd40060ef9150868710f41a14f97807a44f23a5c3a30e96456277dc26107460dda6bdc19d1af51c2e184870a9d0f45e48aa82b49b3f0bbc9354b89a7ee16ca2a3c5470d92457a3c8c0b90c520ec48af87f50e4a1dc415c85e909591e3e23086690aa9095612a91aa8a03140409c478ba5c60e1413782268667057c08f833327ad07de20081f708091df621a80e50d8d1dce07980b28ecf10fc210470788921c1a3b2c4ed01fe04aa2dcc6a10b711d860de91dc8ebf01140a386d28ebb081c92d82088a6303ac06593a523dd017613882cf23dd016e001805b00ba14c43c481288eb3054c36947558c2a192a3a9c5ed0bfa0a7a388c0ed01951c2e183802e8e13077c7cb46f981da130a375c6130c111b960ab91b2857b0af407587e688df115423746cf8ca2137a16dc43f08390b4e16d85fd05a5169e3fc86be8aa7154c2aa84d10acd162e1ea833c89131ad42449193279906ae0d587050fed14ee17891a688f7057408c81090aa9103e26b855487fb0f7432543f9814e09ac04e433184c61f3a10fcd9f21b2128c86941ef8c5616ca097c62b0c95004e8c6878f0a65001682680131d0e04147018efb000a05fc7b281b3246901a6015858a80cb4fa409340138026001404384eb0106019429e904880cb004c2758005010e00ac27680688027004c7b28065025e40ca032c21f2092051c07c8065025207bc77d40658dee0fe43a0821f2092051c0098f6502420014041807f00ca0cc46b281db036a41041a4836506d20c44352904f04a63f5c18b811f1c050cc605a8005010601fc19881da87f31d0438e821f2092051c0098f65000a020c03f806503b606dc0dc8d6520820d241b486a5209e093412990011fae077497643318796072a10fd243000904be88c8005049640041288fd703ba0964827808700ca00ac1a6812f0dee1c7410f92db0b3a1074822412f81f204bc0d28efa83ef185c2ca41ef800a01fc011833083ab0a2c30440139df6050c02280f9032e4d7400986f4817f077410d40bda58e02b205bc037085e4632009c00500fe0194011802b02fe06047018ca52096041c084847b015a410c2438037208e038c05e918c800b019407c802b0026041477d8e87008a02dc7b281970286001482383f91aca03540ea904903de03cc652803103ee41141fe935d0dea463421380bf20850ff6275910c83ef001482381d5209200ac0fb41d587fa02dc7b283f91aca035400290470026041474381431df6065c022806501f200ac0ea904520964e8482193a30dea1b920eac0b71eca0fe46b280d50026041474381431df6065c022806501f24ef437a93a303aa410a1fec0b71eca0fe46b280d5000a411c00981051d0e050c77d8197008a019407c843f08961114822904920864ef49d186f487f3001482383f9194a14ec9f043f9816e3d941b0c1811df507be00e801702c2112c04441d5800a411c01580bfa742412a002c0b71eca3bec0118181194a075401b9043000a039c23d400583aa00140f7904f0056004c0838109017a02dc7b280e3020a3a1c77d8197005235941b09045054e128c36f8761017e103a1b0c1d5006e) (ReplayFast.packedGroup 6 0x1d2419c5d10c5618442dd8833238122163a39249264218441c08663061a50a49f88885005d136e99086110aee1adc137918523f6501c9f784650cc64e8a03ac6110ba247ca00bc74700ea0fa454484db002d20ce38493c289b70e24349867d132646c43f989c106b60bf45e240178e8e492426d855d040220cc00b801d21cd0806308826905ea0a7c1518201015a01f4077837107bd20ce3a3932100ea184434983810cc619ac9d1846513263b7c8d844db8e8e4924990807509a218443ce8383070217f4331866b061a50a497592ed27e250ac1a1802f009a01bc29f851680eb18442bb86b704de0bc431682d9230a44942ae944700e90c2e53a84db06162a241f486af0d2619f44c983ad236229943f98a67098e49c21f4c9910e8d0c2e26d874705e24fbc2ae826f0c5a491c34491e30a6a1adc9fb83cf23260e1c335830d06164c2c9fe846708ca0fa4017933706b620ca9f7c61308c24fba9fbd1870e8d136e26d8a8893230e4c92544db8e8e136c2ae899107260f3c9fb8993075a4204a1dc35b13814fde26d899107a615743a3944704de18b416c93f700eb479403a9194a7ef1574a23855293231d1c2ae94470aa6181c1c144db8d5e1a4c3a3861308c226441c4839327de264c8d887f3150227042b9835b09b54fbe35b826f230a49fe33983869323118430986930e8e19f44c8927f13260eb48d887f50fe61ef439a87a115022704961835b05fa4aec541834f0b7a1a849f7527f8d6e47ec33991849323492c3a349878cc60bec29a86930d5e261c1d6927f2361261e4c38991098e15d496a527f8fe650ec53351b1875a49fa76fd2eb27ee134433e87f30f4227041ad92bb236216f428e85950a2e081c0418edea5ab148433e92d4a3c30bb48f0541d89920c0c35985dea4bf134492f53db871a193e1ad83a306061a3435993010c9e136a997c38f1df549ee17693da978b1ccc93d4a658a6a15cc5e2852114c947cea0e85b68e8f1d1c8baca0b13d60e8c544514fa5ce04f25fac4d10aae51948a74bc989e25194a31474794161d1c5e486b313d61a4c18191750a6a2a245338a8328762fd28bacbc906062a2454185750c3e45d43fa87f10f6643cca348a250aba47cca318a81146e1f3c3db83790c22516412e89930712250c178932ea8d32a0c8ba87f121e6187c18184610c2613c43e787b706f2097413089930712250c178862d05aa519e88b829ea8cb11842ae4bc98d6627ac5448693179214d45338345146d2f264f5830328c228942ae8bc9146e18948af87f50fe2516487989430c2a0bd4a3187b706f2264c1c493daa8c705bca238908a4b31ad430484f124b1518631585790d6a1184892825d09e21f3c3128a3689e305bc8b28908868b1484263869322c61fcc3c387a128760d14278528f84be4a3aa2fc159027150ee33e943aa4b309743e751e184ca4bda3a3d1e10cfa15645e4925914ea13244f586930f1a1d1c3cc8a0b26a305e49a8837ca4b327ac1818a0a8bbf467c92c87f30bbe1e32a2ec11d28b70c341c04345868a4e02a2cc6b304c2183e22a860ea877131c2908bc50f1947ce33e91f2a80f18b4893943aa4b31ac435c87f324b21fc2953c67d098e4a9a9a0c7a10f0619f427494070d4d4b5636b877f0fb64b52364c6250d911fbe29084c70cfa1e0c3d087ef09c943d61d3862704c643d23f7d4070fdd1b260b783a92682457a2a2c6c90a89515e30382d88c5318a422a86cca8ab17f415145298c22164a1b1c67d0a520d8c35554538c4a1ae2a28c61505454ce61209338a41f1a4429084c70f0e1e84277920f0fdd513e32f85771f2e0ceaa26c7f30f55512e305943e8e471e1439154498162025c2aa54478abe453aa22c3250ced506e2af84d10d6a506c8b2544382fe3882a20c03d00760d02a1fc35507ea19f43a787830b12455c0f586a505260444274413782aa04da239c76908e52e263158b88a4c31a849304b898ba22e242c9543d84ca1854a1dc2ef263d169610c85a4a4b31e343cb92588cb31abc32c54158d6643cca0a53fba3264fec2aa49798c4e25e2a1cc6b50c5a449aa1bc6c923854c063a393008cb3193c32c878d233a4c063f99300a7a745d49e987f08c9f179c3275435a1ee1fc24bcc62512f146163169184a57f18b495f5433888e14fa938c9c124e227aaa0ad4150fa150c62e8864aa7f7135c26c93fb0c1150be8f88128a85b0644627542ba6b616ea953c691254e1fba00ac01502511fae8a385348f2b12cc3ca87eaa85300fc01e859aa84f03a43f351b18cfa1e0c3d086ad0d5616f432891b10b254f4626393d0a84b118424c542382fe3c029f7c21123814b563f7940709bd47ae10292d527de47aaa10c5bd0c95507e9e680b0a83b4fdc2c9541ba2e250662ff8676a2e30c1c8b854178e1619daa0ac5e70caa0dda8cac26f070e0c2c186930b0bf6119c2329195009e00baa06c4370da550260c28c7aa80f16f41f885928e37086c38d86f4a80b021c11444db8d260bf426d540383be08a29ffc6170b25139e019803709cd4ff68a6811ca7f709c4136802e8b0718342c14015802a1bd23b7c62b0ea9115e3b784568db3137c3c286d8a7f31d4c32547d98fb20a4a9f9c4d10ced4fc601683ff25d51fbe33e87eea70319f49c053d38cfa4f4a9f7c3f10222139a3f7c6910fdd4f9e0bf8f0ea7c7)))) (q (q (q (ReplayFast.packedGroup 6 0x18b48af87f50f7a289652d92c31309261e1bd8a5492f3114c2aa48c78d2619f4a0e48858d66189c13185ea9107149ca1f86aa863b19fc95d41f58fe243cc99787f30f421cd439983a30d260c0c1ad867f071a220c18e92bd069e0d4487a831b0a461f0c0fa86f68e8b0c0c2a3c1790e8a151a1b1c17906c5220e1d1869306060d6c33f838d0d561e8498048818fee073c911487fa57e0ef23eac62525e10d8e359867d09920d8a3a8d4370ee9151e1be85e30bd2151a3a3c30306fa1edc13089208d93099498f46598cf6182c2c2465584ca0a7a327c4b30cb1058e32a838907460c0c349874726021e8439a873321ea058c3a8919f06b619fc95d831d0fe20c6c1a8834f0d5608e4879852303ea1bdc95e87c283eb07740fa416387120c0c349864f02c628bc36489008cb3196423841638caa0e241d183030d261d1c98087a10e6a43d4327898512760ee41cc82ed04ca26e41ad867f069e1aac108852305aa058c5274655871219523a8c389074621fc312915f0fe243cc91e87d50ea121fe4d98399126920ce132862d05de0b523eac38907321f523fcc3b905a91d460bc89be8e8f193c52a46b1a44e045232cc1810ae107d638e8713043a47fc0fa46559df646743fc919e8c9f0e2432783990d2619f41d183030cb2132432a8941146a0984312874a8cab19f43498303233e1fc487987471df62fd42af86548c9f005c349867d0a4e0e241d1830326021e8435385bd0c9e1ac431682f10ea21d5425783c1235202d44d983a30c4a1d2c2f486c08fab0e8c91e8efb02f225023bac62522bd1d461b9839a8e8f0e8c18190f3282a3bec263893e8db319f418188328d631a4c18190f50c9e255a32ac8b70d9224d22e2c6270b89187e6588f7703023c1a307c38d12ad177e9f082d6864301fc19045c78d42105c28845c58c4a25f22a7c62b0b6d15162e986a10c56105c2d944f1a65e250225ac57307ea1b62258c1c5038e12b61dc90d889530e3449243318c4e0cc21bdc01713d50d8e9e493e326a1005e00b8a8885f715e492f42b7840a4114246829c856b18bc97f41638bf6459200bc017056a0edc1da81630d260e74441887f144a264c48485450c4e46c43fa87f30f661c943b887bd0e6a28dc05c8455095a12a420484b1096a0d8c540861105f60dec54182190b464a3c1a782b70b8e0d7c8d1437b8c561a842e885b285f71e0c00b83b51326189c51286af0cfa195c32a82fb24e20e4c8f5894304be183a1b1c67d2586455c54185bd0c564bfa15ac36302c61a4c00b8a0b14ea0c0c15a83b91326098c31391b121ea1f3c3f9818717921e0c1a28a66856b1ac44e08a0b060628942ae8693002e0e74207890902de153c3fa87f1146e1ecc3b690f30c4a1154364837b06fa0e244a1825d0c2a11243a88a8082c71a4c00b82b509e20ed41db816302e22422278c2b506c7132435786930cfa282c18185de856b0ad400b84f1076e0ed435b8693073a220c43f8993121229d42a28a810c4e46c43fa87f30e4a1dc43de87a10c3e2a0c10c85a30b7a17142e38a3701724a3c3ea82b7128617a492784a9138203941b191a28c3f15dc31586a10ba2449451b91c104ba08443ea45e58af218ac89244ab8ce618041c242b5802e13c41db83b5078215cc35b861308d21a4c00b839d0cfa220c43f88811326242453a85450c4e46c423087f50f661c943b887bd25862a0c2bc862b0d4244bc8928a3712864b8c12e827501721f5415a860d0f8e16eca158211042e0b8422c845d081203e48e086c3095616f43ba858307e612f2278c0170782179430f8a750c261a4c2308a0b13261ac4540830304c6189c8d890f513821f3c3f9868709e2061c3f78a668c3f179400b83b914ea18b430984611416151454094610aee2a0c30f92588bcb1a4c00b867d0bca1d1c1de483386b6044c1c6831c8e8f29d423085730d5e0e748b2897922be1fcc5058a670606131c3c645e5802e0ee448485e50d634f6c50545e594ea2704316801707720e7433e85e50a8a118430986930d7a1fc48798a0b146e13c4a3083030c4a2a0c1be92590b7e177433992028bcb118435a862d0d26005c1ce865f224a097435e87f30fe21e1c87992551416299c27885b986060df22a4c6a10ba24702185c01d0615042e085813c8a8b005c1ce85450a9116ae16b8211069d153e35e8a888a93242492a8a668a8b1e1ca2644db8d0e4b521f4c62b241d005e00b89ea868b19f49e8430b80de046a100c797099215242f290f6802f2a2400b83e904020d14349867d06150d1610083e9002e132435886930cfa27044c9835b05fa0eb48d893d30fe62a0c39a87a10f1a18ac2e8834f27022f3c1088a670b6a14242dc430b9382264c54082fd236215cca1a4201802e1d1c13783e905e218b410082d927c24fdc2a08559079e0f544e0835b277108063a3826f0d6e0bc431686131102478c8c1838682c713240b185450d79058e1d783ad118d01d60b181da802f0c2c53a8747002e0fa45448075072a080435785351326299c51b83ad0689080630885770d6e09bc8c293ef25f2119413793a30cc60e1a03ac01707d218442bb87470d6e492403a8269221e487417a82a30402449433186750152159c23086310b2650042a740758e8e005c1f484db26422a24308888500ea261c1c040758c2218ac419865b0b56) (ReplayFast.packedGroup 6 0x5c2638376802f0d4c00b867d02021a4c18186b306ee28b41008351096a179c2ba89cf15262a5c34386110ba2493c2ca859312a207ac1f8838f050a1c8c26f4201820219f434986b30a420c0c00b8a2d096a2a4c30887d125aa1f74343831a802f0ddc1a9861304020404349830306a2273c00b853507ce15cc2ba8bef15262a5c34385d11792493c1e98951071e2eda1f3c6130cfa1acc3c686d7254e1e643d3877f0b7a137c1f883e714fe1ad42308bc5092e11bc54b85bf09b62a4a237c5790c56192c9e682f526490f9e0bc926486ef08040808a7286a7149c1bd42b7a8720ef2100c101002e149c1a889cf04020adc2ae801702021a4c5168a4506ee25441c791910ed21d0c1a9944712310dde516839906ee2a4c207844886ef182c1bb42b7802e149c1008101056e2544130838f260a24640e7919b24461d2215bc20102020dcc17a8399260a24641d083e7249e478497b82b70bb217444d183bd227245dc54b43e7802e040410093051232073c0b785270d262a4c2b787a70f4a1e8487991bd0f6e16fc4d1862f152d0f961fa836286f317442cb43778cfa0fd4441876b148a0d8e259846e840304041008a7e86a70c0c1d0923086a319f4349835b0db21cc435542018202005c2938201145a1e5452242018cfa040434983030c260d8c0bc839f0402268c3d287dd05e218b432c4345873e2562198c7b123790c6e355835b139d0ace131837683eb099c113416387ce100a081c523149d04068cf81030fe2040487984f1118e29d2081c3a30d26040c76f81030202261c34987f121e64cbc1d187470606248487a818314ea48841594103a33e040c3f986930fee1b2c3f890f30f4204044c38a750a4e46f42b685bd095e18b4178931282070c0c1d18101130e058c18181030fe243cc3fa876d0202261c1d1837d22b24cbc49981890c1607d2081c7f121e61fcc3d08101130e1a4c08191bd14e9058e2ee826112660de449a41038fe243cc35a81010c5a040c0b18101130e0e8c181837d22b229d4997893503061f52081c1030fe243cc3f98101130e0e8c349830306fa456453a932f0a4e251425481870c221a1c9a042b3927e05bc5fa855f116d07d6238893482c7097413091250aee2512081c2f10c5a16f43fb86cb0fe61cd43fa87710202261c1d18693060609742f18261128a24cc308864b126a12bc536856d016a1a942d54101930e0e8c34983030d6609e40fa8163068a467c18d8a670fea1fcc3fb862704c643d419885730cf61ecc39287350f421e34365810306a6040495d91bd0d521a9c1af835d0a56148c2a3818310fa28d42b884b900d6468c36884cf05661c4c1f291b30b0d040618186930746261c0b18345063607d4533919f0fea1ef496186b30cf615cc3f9878d05ea151c53d862b10fa172c2e48100868b058c1d186931dbe058c4c386930fe61e841a88461068a19ec2f291bd0d4e26142918331149e05bc8b289008bcb1acc18187f3068a19ec34985730f1a0d4430d87f70d961fc48798163130e0e8c2de85bf0b96172417a85e50c9e189c87a81830ae24bc42578a650c95193e415864f1335179635a83a306060cc41be899b04ba17921a2c35108c21fcc3c1816303ea1a4c181899721ea0cc40b78187121e29648b2834514d50d463f987a10fea058c4c3869306061acc2ae88570ae619ec3c684c506a225e48de8985110a288242bc7f70d96058c0fa89870d2626321a8c6b306061fcc349898703ea058c3fb86cb131a15cc33d878d05ea0e8c2df85cb0b920d4442b8a290c9f18ac08043518d26261c0fa81630fee1b2c4c685bf0b7a0bd432741018b7a1d5425786930fe61cd41a987f70d9629e42b8856d06a207440e781d30a460404a17464f86060e8c30583790fee1b2c4be8a3f21ea0cc4315818324561d521bcc7f50eda11c425987f70d961fc4879864f0ae2063c1bc498d8606289c4cb90f50662060c8808a3a82c7467c18186930746261c4c682ed0fe61fdc3d086cb02c6186c316854714a619662938bc5284246f20b1c3030d260e8c3f987350fee1b2c3d087f50f66261c0fa898d14ce0bb413281630c2a18b4151829f27c207ac16b8211069e29e48de865894f316f43528bc50ea9299e2a38a78931b467c0b182ed04ca263430d862f05460a7c88b80a9014e18b453382d71df70ee4064498d8c2a07d43f987a10fea1ecc35a82ed04ca261c0b18693053e07ac4c691bd14b2196632c8a20931b0bb413282a3053e16f44c6462f8d6a15e43179126931b4f84316864b05ae03cc88b80ad0af24f3218dc547131907d618d8efb0fe61e843fa87bd130e1a4c0fa9045249e16f48de89850b46174452d5045930e1a4c18189571372189c87a833103064bc277dc3a30d263b7e2e2915e83eb19fc1ad898707461a4c18187f30e6a1e841a792bb047207d218dc16307461a4c18191e11dbe0c6c2a389be9dbf058c8f086190aee261c1d18693063626cc312915f0fee1b2ca1c927b13620ee425991a111ad0c6e30c826502c60bb414f81eb07461a4c181835b0cfe3b7c399838d06353b7e1c69300979f18aca184bc98c5617442c984810c952f16257856c91071e844414a83897e0222540c14726cd0d4e023804506a529d6997893a94cf099430a86b51066501c2bc9116910b15cc305888494cb0e8c349861d0c56)) (q (ReplayFast.packedGroup 6 0x298452284c90cb6470431586790cc647443ca8799230212543c187a30c26138c2b68111095e192c1ec83d305ea1f621c5c5bf152e18ac1c54495835628b222bc3a711950fce2df85a0842f280408089e083570fcc0d581230cc6085a1f9c3f308ad11765048459820227a222bc1ab0cc61b5c4fe845902450fce1f981230d1a1a0c312837b06a61ae43f987f70f421b2c8de85bd0b7e117422b866303561b5c091856d095e0aec509810113e50aee309865f0cb618ac8e085210576192a22ec1230356198c4f481010dae28221f9c45d0992150422b846902461a3434186790cba184c1bd83530ab211cc3bf87a30fb6139c27184df23aa15bc5e291bd07e20fcc0718149092a16f42df85cb08de22743bc4473a302178222ec62502461a348b591d088af06ac091866308ae085e36b821688af06ac33186d702460dec1a98683062219e422b845b93fa116608089dc88af1a3431286b90fe61fdc3c187a10d961d0c8de86ab21de17242e5885b13f60404389443b8202276a0d6c60d221106ae09181ab06f606b21b1c7ed28a50b861c78928842f280c109c10113c506b652a81ab835a491c09181ab035a085c4c2926d0fea1ef434183b113c628941c9868d0ae6198c32d8397070a4b8c49d85fd04ea18343e381cf0b7610244f1898524da1fdc365887310ea21dc346856f0ae214ac291852d149e50ac51780f909721e4422c845d0426438a10bc1230356085c0d692470d5225aa10bc1ab0246149c4409272835b06ac091868d0d06196c0d6927302021fcc3fb87a10d96085c29391bd0b7a16fc509862b238216cc10889fd08121e444ba82f10ada43bc25786550c95085e09181ad0202280a0d6c9e3035606b43fb86cb0fe6048c34187a10d1a46f42e585c90cf2149c355878306221d0c4228712835b048c34686bd28a60ea44e841ab82461a3410b81ad0356048c34686b90c4e098210bc1ab02461a3410b86b90d761894460924711d1098647692471195085e0d581230d1a1a0c2b986790cbe196c3fa87f30fe21fdc39287a10f2e1b2c4808527237a1aac2de85bf11da244c92383930c564704465944b0422189c1d688f111ee4744483852122c2097445b82b90c1a1f1c250856c835b1fcc3fb86cb0f42048c34183110cf2240440b88190a4e46f435585c90b961c4a0d5c12302db0404471416b92d20e8c4b9412395320d8c4cf8123075a27d2091c12314fa115c50a8363133e189c1308a5d0d062904357857308b605ac2f5860d072e25320b5c45b09921e6c2a1412388ae28541b1899f04c21abc52e86830ae6048c51583f50c160e5c4a68a410146115431484728247118422b8a1506c6267c31382610d5e297434185730cb629040918519072e2a14537894d0a3e1a5c26384db0c1a1fd43f985eb0e4a1e1c27784090816129454a82b90c564902091ca4106c6267c1308661122a15d45378e87150a1da40e78363133e02e422b8a150c4e09843578a5d114e228c34185730cc6196c93781ab0fea1fdc3f6816d02d61c943828397057206b44a68211046a183417085eb08b20e4c4fa838525c64a3c10b81230bfa2a5436185bb277e1b1c20485bd0a4a0fcc25b843a8aeb118427585670aad115e130836308ae24544cf816f150a29040e781ab2226194c968870288af27d452083030d321abc52e86830ae619e422b8a6f098e481426d445786c6267c52e86830cf21aec18186990ae61fd43f890f714fa45942298461110a28aa1b1ca4106c6115c8bc43638fe243cc923836314ba098450a857514fa197ca1c894d265e27d22baca4123a21e7c8ce89f502f20e8c2dc43639456115c4fa86830c1629741fa8a850f561fd43b683631481115e92387751429098622b894d04c21ebc50a44578732178c4cf82ef0cba197c95f862d0c2a29742ba8a7d099217a42ee825d0d0619e414f82a303d6027c22b8a2b08f21d542de854325fa161222bc3f508ae133a2f1c9f50d32098c50a9217073a29742ba8a7d09921d4452045758aea28541c985e28f5f097c923899e8bc715d450a866304ba0e122bac5e30bba2974341865f0cba098c130899f129a50e495f82ef145627d434c83a30f624b2c0f5857525ea1eba3d8c261073225323c6c51f14dd1dd61d189f48ed31a644fa47498c5a14823a3c4610aad1d0e019803709d11cc605c8d388e4713241bd852722051c4e2b7856d029e038c9d946d98c26161a359c62d05e2192a358c4fb0a691a0e3438a930d0e1a0c4cb862715221a3452c837b0a4e224444a83110cf2198c358890f0d661ae43f987f70f421b2c8de86ab0ada09140a780e3086e463439f8365002e283c36bc3b707260e02359c7d514751ac63438a9114b20dec34189970d53189c0e792f08d071a1c5488a5913e2005c9238a0e8d030bd4a284659889a4fb232ac61313f50aee12481e50576089a327c6f30e3224f22f3c28f264d03f60a680fd0d6117968bf80b08bbf008c03e811a8b5718d49e645958996470a2c9c62d04ca0bbc2ef82a28b1319cca2745878d6e46122bac6810b11151e13992f88a431ad489244f18c222f3a26dc6970ee90bee35a82fa899f1a0493c44b58d02455a254c60d0d0511c633d920287cf00d49da438b8b7a16fc2d98a9686ef0bb432a43518742233218dc3a1073e2332142c38b12a10806384939e802f) (ReplayFast.packedGroup 6 0x2cc43618aa1077e0cd435645a38af20ee42df8b8b155e445c13e8b64883f2c1c0d18ac684c70b5c1e082630e4618043398ba1070e0d661ad8a1686af17dc30083c105b1098e26482d704c60f042fb860105aa12ac5e8426386e60b5c188839b04f2132413187230bee18042bc857d0af60f041ea8ba105aa2e2c5a6835706b208ac88b80e1010e020c3488b6505c6441c08d80350e522cc458980f90de64b340cb8129178213ac20f44c984c6268a255c5790afa093411542d784c61eac2648baf09561c8c5cf85a30cce17dc33886010ce615e432f85c116221ed419d833d222e494c0dd81bf165e150c33c82d712ee05e44c747b58f6a273a33cc6730aee15f432f849506760cf48d586788b831ed43918b9f0ce615dc2bc857d0cbe01141a5814516ee08ac11782cd222a445c118824d15a22e1c19d8bbd01ae20e44e285c123ed1ed63918b9f0af215f418883570f6e2ddc115822f059a445488b808315a22e1c57787b516222cbc04881a322791ed608287b48f6f1c8c5cf83110aee15f41a58b110f6e1ed4041815504162d8a3dbc3110e462e7c2bb85790afa15ec0828b63269e082c5de80870b3e10745d947b5826a06c45a5811b26f9168e026804f0b45132626482630ce6268c8fd87b1939e0e3450c47058ce60a148fd892307222562142ca19050a273a264c26309921c141c789508e0b268c33991fb0e0a24c23d7cb0b164a167c58b45bf8bee18043fc44c98af2197c39186730676445c2fb86010bde0bd415189a305ae0b5404980e71df50df60f88b6084c7098c2bc857d055208bc1be821916f20f042558a1886fb098c2bc86010ce6284c1be84c88b472c441a58b76899315e42bb8a8f0c0219cc2be9211243a27244a5820d09910df61e0838484c71eac2df8263060615e42be82a9045e08642d18b790f720f2c1e090f3168a2ddc0c1837c8b7f15dc3d58a990b7e2a4a3d5c579152d1c8e3bf87228f4f26744cc85bf13411e962df8a168f3f0e7c3cdca13043225da252c4a514c11e668838b248f031e045a847958f2a10e421b8be88f2b2fb45fc47918aee15ec9a34781968a167c5ae477f8af215f499547758af215ec20e476b96d613745744769a7b204623a8c849114208644184743865a4d0a341c68316b90d161a289ae8e4717dc30083d9078a0b54198c6510aee15e45498a9713f22a644d1833114c11c4e4a88705871e2862356c6ad0e07062c0c08ae48d0f15dc2bc8687128d093e2bb857d049d1c0699e829e8daf18042f782f5053d1b3e5518b4704fa2d0a361cb29165609f455046ada39e2b9a354c08100fe146234dcb8516c209f4555469196ca2e8418b8af28d1f120c2014687929e16fc4a54683a6be2d0a15dc5790af60aea33cc10521d10a3e2bb857d051e093e12782088cbb2db42c08bd88cb717fc2bb85ef0af6111432bc499080d19463288a848cab27344e285bf1391194e0919441229519461bd8a568c53112c29f46219e9e3dc413e8c7a8c170dec54245eb872220d22f4c3530d55178e86e8da10946435a179c62505e517860ce8fb509463ef22eec4a31a31172e01e93de80d311040348f988b930c1436b45bb815a02cc30a93cc87ef01441fb45b98b720ebc1d688c88b7325a41d888e08b6709049ab45a1a492031a2c2c1991b1d160e21f841e8aeb1a5c8af44c78d36131a2abc1230d6a17fc23394168a871ad4a0c85568a3315e42bb85da89df094c10444e7a79a02aa271ccb303023de226fc27d1ce913260f88b64898f18848ad44b9a516047225ac6b527e512861a98a870a3e29c224ac123007a00ec19f433382460cec19983408403174490582010b690cc634985bf06624b0a1f9c9e7002e281a0f9c23b05c61ca438786d3001207ca0d5c691081618841f941238356048c53044198d2244fa1f2c62b0b750aee221841c835b15cc0d641938c2a367a091c1ab024619e434182bb032628b41f2837a87d301fc06343e5896a1ecc3f18527237a19448ef4193832606ac091837b095e0d4c15d856d0f4e1e849e391bc8717078413b419383560e2c48c812307d20fc41a9837b07ca181c30982bb0d0619e424b81cf03261a9c91187e483270dec0e783530ca215bc3d487a70f4a1ecc3c187a10e02138c356811106aa064c14981eb0516161430689508327027c1c4819302de0e4c50c43e982460d4c1bd83e507160aec0d586830cf20fa44a885830f6a1ecc3c287e30d9e46f21f4c91904ba09a41328a1913460e940e7816f233243cc3c0837d0cae137a1f2c65f03560f94290862b0c5a2a5c4d18a890356048c34782bb0d0646f43f187bd258627e21f2c1ab07162464091872314fd0e2e0d589f90356048c33180170dae286219bc01713bd0aee09181ab14c20d4c1bd865b0d0616f42df8a97094229fc52283e5092a0cdc53983e90f4e15b425782ba866f19840d58683024616fc54b865b071629841bd85bd0d0e44341a984a114fe29141f2849508c2470433c865d08324c1448c874709ee142c87d81cf0ade1e9c3c184b9090e0cdc2c084e91e4e061466944b98c2611bc24b43378c2606ac45688af0d0e1924243833712a23e5c7ed8f4d191a09fc1ea8ff0866f198c33083990f824bcc19b810e87cb06ac53081230d0619e430583f507ca1dac3c184df0ca2220c1c984a59432005c4fc44a18356))) (q (q (ReplayFast.packedGroup 6 0x3ec2bc834301f61bf439180fb0dfe03bc33386710aee15ec382905d091a100c042849d0a2e05545198a370af228fc8cb87f70d9615bc2918a408e0b41743a8870516762fc43ba917d26991dd60ca81b3054e2c7436f80ff0de64a523a8c5770af6101a391c0fb0aee15ec5268bfa8dff1a3c2bb857b0dfe29345f547058d1e12345f546ff8af20d0c25186fd8aee15ec5268be08d1f15dc2bd84450d1d1bee3c88b568dcf05940ed46c3887a1dd2343c0ef03b5170e2bb857b282510262bb8579147a28e42e1877886634d34042811884b7012c92b40fb81f62bd42fb85ff0bde1a1c5a78409150a096c5ea856b17ae2f649c793ab089e15740118b33092e060c32580ab1761096e2048a850d0e2d3c0e7825b17460cc45ec8b33030606043248bb115622e341e0848706024f845df808b15a6162e157913c84b72ccc343825b169d10263438b4f0d862f4c204858b17b6157c29a8bd706a62f6459980fb15ea4e1458a84ed148e06042b58ab117aa1b86243855c88131a1c5a786c317a61024599818125662ac2361cbdb0bee17bc3ba934b088610fc5eb8bdd0d4a192c1ec8ba288131024569469182c24f720bec6fb02f910262048bdb01f62bd42b3869117aa1b0c9298b148d8703ec57a86670ce2048418d85168d232f6c2b384eb0d0e2d3c25180fb15ea4e1458a92ab16651a1e2c580fb15ea17dc2bb85ef0af20574343854117b615e42bd8195036e06e40d9855f08462b4c5998bbf162a2f4c04880ff07aa2ec41ba817d0dfa1bfc37986e1252a0a9c5eb922517a91a1e0ed917d246a03d407b85db0c9519e608291688b834e4c88d458b8ab22f6212dc18304b5162624387728b0703bc88d849580464b821acc5790af6160a18dc44b271d03ee9b58359156203bc24a8589171a0c6c5d1814b0bee18041e58bbf0b1648d40ed935302ae05945bd82d5162a2f5c155834726fe03ec4b089670e72147c373458b87960d6455880390b1204442fb86710c0219cc2bc857d0af6162c027822f05b2024c0d792968b1716245c6831b17460f2c5df83591562125408886730cbe2dec2df82ab068e162c4a9435983162d3c0c883588b130f749b5449586362e8c2bb857d06220c5c18a8b6717620a54106441f84920b043e2437d85520ba21acc3d517610cc6122824117ba191c5c6431b96664dac0c383cd17610b76339865f051e0cf49564285852a44ea131c0930155096e1e78bb0849f03540708acc8423107c0cb81991585055618d83310422098c0aa825b09560d5c1ac415586620aa4127815507121c12131c211049e05544fc8263073a18043398347070e0df2108c331049e05544fc8263073a1c8c2fb860106e60a1416e8211068e0b541e98b9e85bb0c6c0aa824f06e61c8c13189f9050a096c26485f7066218041ce82d907360e741ef8b9f035e0d24588425b8662098c1ce85f70c02162416a424f82aa27e4131839d0e4619cc2bc857d243a096c117834505ba25dc3cd8b7506922c2c24a824f16be0c4c2c4c3d316ed0b7613189f904b60e7c4d1425b84c60e7418d81550bee18042bb85ef0af215f42bd825b05ba0bb493482d50542031411584ab00724f840178087083a17042c48a928b830c6c0aa89f904c61c8c2bc89c9136a17045d68be70692102c5928133137917060aa85770af219522c4c5f704c60e7430082d50956055412d872304c627e40aa86790bee17bc3258483090e19721acc263073a055412d89f90e4615dc2bc89af142628443d28678863715dc13189f90b821a1c0aa839d0e460d6446c88ef0636096c2c48263073a05544fc85c106b223bc18d825b0bee18042f7869086b3098c4fc85c102aa0e742fb86010bde0e841d5897704b60d64348c2ed25720a821acc26302aa17044fc83a1135e0d641be468794220e8448845c184c60e74300927e8b4717dc30084ab2459162645c81f116c20d6c48b42dd8bee1804025804f05b9096e2fb86010af2445c95682d482ab15e42be8589045e27e4131839d0c0248440aa825b06920d1c585824f134612565b989f904c60e7c1d582af11de2b2c0de8b80849f0bd4127425b8af216242be822f0e462dd43008263073a48444fc879f134505562bc85890afa08bc391825b16ea1d4433984950cbe0cfc13189f9069a2c3c082916901160cec300839d24221e6c1d083990f3e248c0aa85bd0b4608cc1e98b850d3644f489d8ace84b71c8c13189f90cbe19cc19f85790afa16241178349068e4e1458541558c02098c1ce92110b120554391826313f215e42be822f0b8215dc5ba879f0f4d055632f87230ce60cec1cc833f0af215f42c4822f092a27e413185f70bde0d241a38b0b16be01340aa83d304b6192c3438aa70ee603cc54146878e46098c4fc85c116e609f4343458984c60e7439185f70c0219cc2bc865f0b120b5416c911709560cec19f839922760f5434889f904c61c8c34386cf0d8606045558349270a2a7a348cb41158206045ae458984c60e7439182ed07a6162233ccbad268a0d243cc437d926215dc50887230afa08341be89ae8b1317dc30086730cbe162419d824f05a917065d683471705168e5b08b71068e12ac5af42d797862d32131c9f905ae0f4c13144c98af215f4124822a86af19cc1dd426384c6132416b89cf248e0e6450c895106ae44ec2d1891902de) (ReplayFast.packedGroup 6 0x93e127825481f7199c33880fb0a2d0b0e00985770ed613741a98b0315c61604534425580be037c0308b5301ba0f745c8424f87ba017c06e80610c922d1a07dc43f26a9017e02f8ab300c22a8c16d80fa80bf0184551805f0e0a2a8202fca9f00be018455182c301f72ad407283dd1551017e02f8ab501ca2aa403083dd1545018e0ae81da80bf0184551801307c62a7c02f8063049e2a6c06b8aa90c8e2b0455080ff078e04a437a87630822167c07d424f80c22a8c0688abd02f705740db81da80c3018c00980db01aa093c030937b1536191c20f8ac1154e0b6c55983e30b3e05ec54f8aa101fe065c12a82c308224b4c9ae42c385b62acc27584ed0d222ada12ac06101b605ec54f806326f6035454d824f083e2a9c3238ac105b62acc2cf8aa1032e0b0c00983e30096034433985790cbe2a7420384ed156e112c12a82dd15560cfc55283170696269a203c52f0f850b0e00985770af200f44458581154905ee06d80611542093c06a8a9b26f605ec147806101b6093c06a8a9b083e2a9c552801326f6191c560858105b62acc2cf85770af20b0c557819b121a06f455e417b9542107c5538647158218043398aad070a05ec55782c385861d8455e417b8af20dd4509859f05b62aca030c0e300c2093c2048263176a060c59b40ab85864362030c24f0992035403080ab05b62b54009824f0c8e2b842be857723562b242c08acb0b3e0f6456c8ae10aee15e456786a5151502ae06a806105b62b54009824f0c8e2b842be857723562b242c0803901a215e422580ab15861324565859f111a0954567834b13dd02ae06a806127962b7a030c04b0072024c8b4824f083e191c2be85772356014c068867300c2032c15487cd080e0b6c05580f9002617fc3388579160a2c245858b170f5e0c040ee83e324d6284c2aa817b0e2d0b6e2bc857b05b502ae049824f0072170c055937c880f093c04980610072191c5928b410b8605fc581417b802600dc2bb857903ba1604362817b14ed01861278093009600e48b4857d0aee46ac07c830100c10cc61f1840c80c3093c20f805f00c203445b68b7f167607740cb80cb05520b0c5e5834d06571c6c093424f81c2038c12787ab1722024c1808b9481f713245534013802603ea0dac42d2319004e82e80fb0aee15eca09801280d74c1c1cd401380d6004c32b806b065608e42038013036a1dfc575818b154d0cae203806b002606d45818331267a0cac9b64657866215dc2be91ab0efe2e72203c06b00264dd4198c77f238901ae203806b156e1f1c0da406b836a01ac2b580fb06621e442bb857b149a2cdc0c08ab480d703ec2bb857b0f4a03ec1988791036a1e7c19880fb0f221e5400986570f4e06d40a883550f721bfc3db806b0ef606043c884bd166d1ede3d381b502a20d5437f806b0ef61eda3dcd38701f51ede07d8791097a2ad237fc033006a00c437f8a9c8f4f1dfc3d3479f81a210249bd80932801101e07d93870661004e07d83310aee15ec3dc87b700262934560401381f60cc43dc87b7036a1e7c3c887950aee15ec203910d08d212345598ab7156a2aac02486a50ad6038c0099385153a00cc8d740139566012455b86670ce2145c54f84ed10f2004a3dcc6010aee17bc2bc857d04621ee41218245047e08e45c28b6116ea0824147936e8f7308c42bc857d175a08dc1158b828f6f1edc0da879f01f60cc43c887950f721f123e3c18116711f160da80db006203ec2bb8181221a1e442bb857b080e11a459b91af00924d649c28af88f73062c0da47b7836a03ec198879103024e723dac243047609045b8937517591bf6007821a866303ec37e83308d8709648c746578d8603ea198c0fb0aee15ec2f783310bfe195a37fcaa526ea2aaa198c331036a1a3e59d817f15f90cc637f811f066206d419686799676060c5dc45c3809a19e2198c7b50b8603ec34785f70ce615dc2f7857d0cbe192c8d5833b0156008c19847b5823e1bfe37f80fa8f57038406d8aa88f4f01240238b7c8f3f054437dc14f174d10260718ad6836b03ec37d85c308121e7c0da437f810e08220dad05d0dfe03a40ed83d50cce17fc33885790aaa06d40d781b70a2a43ac5f183db0ce618041bf87a714c628140bc8b3a8f4f4d8c5ff479f8df6170c07d879107f91e6e30085770bde15f4105820d246a1d6415144098df6102407d8adb0aee15ec5268a9b158a06241ea8ad08e8703fc54045c38b8603ea37dc0fb08122b1c2bd857728261bec3ba8b530aee15ec3a180df154629345ab47438f36107c3a18b45008e2d745a98437168608fc01a879f0da21c741ec8b49168a2d7411f8577221a4e143c09137160d1e7e82e8b55028e4e1458347438e861e7a3d2c469080d1e7e3568aa28e871d0c9f0479b8df615dc2be877523560a3c3cccaa3271a2d2a3bac5f70bde192a3acc57d0af6012c049802f0ce219cc0d7810e8ea3023489e4743891a2d5a1e3c1a7078e2aba391c42b0eb11bf6222934c8cb72fc42768b1c881303ec32d8409270e2d5a204cb27008615dc2bd8aa300621ab4069818920ba2d5c5a58b550f221b0c3a18fb116a62d4420394131692128c2348b5d02a61a94204465b81f615dc2bd86fd0cb61e44a0983fc8e0b0f543828187030a2ab2382ca9d03122bc232dc65b26990ff62fb85ef07f91bfe042934c8dfb)) (q (ReplayFast.packedGroup 6 0x134436285170d42211c1b8889f075e0d6c18e82fd069e167c84246c58cfe1474355835b108d087e0378051009601cc2b3887b0a7a148c10f460b8c1621c232fc151029e1aaa2f1c5650bc6012c026880d0cb73684760819d035245ec7e345e380a2012c2f1433f82460cfa32cc4fb2475195e32b8353150a147c482465791fa23ec29188fe8c9b056409a813b0a1a4b9a323d1e9019a032426180990c5a1baa320c0190cb118ee2c084dd136d18e60a5831706c917ae01880df0da116fe0b094328b5f42d46c684a3217115ce21784372191150e019803118410a1e0b0828689d30da4270d3e90259129e15782ad203d11ae6b78d5f05563632229c2ed24d20b4c8008752883f051c0a2908a86f3242c46f83a311d50bfe0a38128850713a432684e0844b3df469e84a31ef5084600c804d237d030606c84a3018107c61a4939882c733bc6fb82b11c09044e6a782ad1ec101ee303849680f335d4156900a80ef0c5c7a24019803222b201fc18b02fe315201ec21120f60c6470d403b871a0a0a01cc319062e32c200cc573083e00ec01c801900f216bc01f81630a8620d401e807704fa07c4449837910ea08a40898c2505560f046164077807a15cc1e083d5238e0eb4421403d82c600fc2d78077007201ec452803d04fa21d429f8353198500f60b1854300ee00f403c8371044a3f8a0b1c5af007600f41c488a502c620d409190ff094d00fe01f8389007600f417f8835024643fc421884f0202229217fc03f0b5e058e18885ea807f15cc2d7825f0a8600fc449837902c6226a141c2ff21e9058e452868d106a189c4218225075a0bf439b403f8a8620d42b985af04be189c357860d03e20a0c0b187210e9e43c401f803b007200f41ea83d31e8a379c0c58c80807f114c01c803d007e3f5c64286490c7e11ac24b88588a8715cc2d7825f0c4e150c421874b109d16be2d78039007a1f0441145af9046229401c803d0b5e1efc42745af8d1a0e242b990f505fe0e6441a4573883e20b2108c31304210de630883788a8700ec01e8123072643fa1bcc03d007e0de229bc5f5092d14be6f18e390ad638fa20fc8a5115a107c3f9852e883f1e8443a88a5083e22b4346867d044a17a2297c2f310c513262ae8cde883f107c45644a7909e0404421441f90860404923884e882343bc87c82f2881b09fc7ef44099bbe31e40c28ed4880f068c73843eb9e8e0c647bb43e39d9a49f473243cd9bc2502476b43c79856375c0c08dbc8777053c70a43599daa13746da4225908620d41ad88a482c715cc366871f05050106020861300823adc308822502c63aec0238e83077601043088f971cf20d64626846d103e215413e85811d1a18ec7614163808e3a0c1dd80410c223e5c73c8359189a3adc21f86410c72058c7468ec31d5e09f42c0882087771854020435986b2010c86c8d1a86b3011c7418359222e39e40218d1b05823a3402085f316462c8495f86132502313413e882486b3011c74180431a360b0474680410be63adc5918b210b5a3b0c95f86130c223e5c9408e79189a09f44108581044b3abc21e81628083010c68d80471d063adc5918b21008203ac076822505920b3c30493bb0c9508960218d1b008203b4075807f008e3a0c75b822d0b5e16b432540418086346c0238e831d6e2c8c02080cb004e009404c809b2282501420e40418086346c0238e831d6e01040248b2316420b2416082cd059e017475586090192114c9dd83eb0c9612bc21f9043083616c4112835910d21ff4253929b0ee214743d4856d110d0d6675b83bb107a1fec1d1935b06b2212a1ddc0430092129c31287710fea1ae41798699107d0d6618683ba85c7026430442dd855a0b8a161c43723ed0afe8a99269044d02de06c80b6850f4a3409193d683ef020c043811f0232048c0fb4255850e4852108c3171c4d02ae2ae87470ab1017e03080ab160e017c58c80e507ba2c3202fc06101562c1c02f8211090e4a1c9f08ac301ae0bd45864211963a02ae02f821101561dcc243913b04aa096a131c34b27d502ae05580d104c605940ed821108960afc33386710a6e0f7412d82db036e146a131c2bf04c60844055805f0ce615dc2be865f01f60d6416e8bf117c2196c1e391ab0c8e0cec5ff9369058629221e3c0ab057e0b74131805f01a2096c2f78601053e00e4339865f078e0cf43cd43c782ba4e0c0ed93530b7e436216ec3d501550afe10886e100bd098e1ed80aa84b72e5406b8ada8423084412ac3dd0155084610880ab00be00e412a875925650846055805f01a219cc32f821104b6008c88d93692606017c055821104b6034401185ef0bfe004c1f880ad092605742bb857d2356095433386710ce6197c2ac81db036e150a12dc15d0ce615dc2be865f049e046c12a91ab07a20cea108c0ab00be084412783d704ab4e2456680d9172108469ba80ab00be03443008023079a0f5c3eb40ab80be018400983f10aee15f40558255049e2b1c06b8b472356191c341864705b6084212ac0ab00c2017c011830116ad02ae0308b2700be18043398b5301b203945638b47083e098c5a28b4b070a02ac5a6834d06ea275a108cb27042215dc2bc857d121e2a340e182bf0f01093e01c857d0af6096a02fc05f049e03740698acd00c22d1c068825502ba076c0db8b9884ab037457681851655) (ReplayFast.packedGroup 6 0x224e0a781431b5522468aa91511ad5223606d80d51819222e18383090e161c7c1f747df828a1f7a435c14910d522266738db5033a3692443c0d71a8d221621490d4887b014421e80889107008c09c4881833a395243ec1e7222e0d0243cc6a1222d21de0218d1290eb035c06e8c0890e706747614871833a3132435c14d028239b2434c14302a236c2431c57d0bde19cc3ae833e90bf1c5494e41b5809206d242ec0e101ba31ba42dc4392721216615582af19d9215e285813c8b8703fc2e1415b82b614f242ac3bd07bd0f5e1eb833b23560a44012940a816f02dc37a484f909e2ff2429c2810ec9213e35a855890971ad42b146e38bde17fc24b433189460a9c3718330909331e40c48ed4908b31f476c81891f25210e09183290ced20fe02380431a7120f641e903d04763faa41ec23d04823f7211cc8390472090c11a9010847320e47ff8239207d20e611b82450482401a41ac31506323f92418c5050d091cee122940c87ef0fdc227920c8e1b09241134011847a0d2495187390e761bbc3868011024d20b60a0834903e220ae9f48364904b1a348de939b0fb51f2e1e3818f0f95208e3508516869f0d6c10c834e904334fc76581a31cc5207e0c3818918410f1e8e583c6903b393c766819d1a4d206640c81a703360694681481987c606640cb8d0e801b0ab400644079026101c0cb8d1a90273b642038d4c901f354c6b4827d1829203609c81c28c3315dc30c86089013048ca224805a49a1aea3a1c1e1040d14ce07f84350e860d4c2994801829a05440a98dd48ffb03cc22293f48ff74b9c987432b8ada0cac2b744078332101a3fccd211d8e067472447e98052008c13b47e39b7e3b340c58c5a8f133e7c717817f1e450c3e012830e8ecb1d943c441e783ce08aa3f0c12123ae065c0ce8d308fbf052c0a78da68fbb00a408d47898f1224c23ecc185030237623eac0dd01c2035c63b81b7182d1f466718f3d030a39023e6c2bb0a2d0c3e011830e8f7f013c1268088841b078c10644db89b61efa206c191031e378a140d31d081a09ec1408cae881b103464843a1998e38940c58f9286f30de41d483a08f8f16044a247c5916605c449647bf9fde09f466043a193da0e8450647bb8f76254c1d888ce8f770eb41d788ba8f1324741d689268ecb1d943c447b9806e00d40188c888f6f1edc50689ed073e26523dbc7b712e20eb44e947b7874e0e8c4b347af874a27641d888da8f5725dc45f83af12b50d461d18350874b0e9c1cf83a511c90d3e34c834e8f53396c0ce8d328f4f0b2c8f486088f1324ac1cf89228ecb0e9c1d1891a8d570c1c1044623819e0334012807f044d155e23285568b4b188c2d245e98cfa17a2349c35b0d261aaa36fc3c506751a9e7cb91170cbf17442944345868a0e8c1d6895483eb09940fa464f86760c1c11340bd81e60a2c9e680bc8c1701143b2842b23e114ce0a385330f120bfa195c0e30d561a9c32f921a85870e4c305400f84860b0a006c2350c9e1b7c05d800d001e0caa3d2c19f0f3f0d24096479b887e1be23cac1d903ae02223c9c45f07dd1e4601581188f0302c4059802324e91dfe018803719aa32d43528cd28ed700c401a8037006637cc611848d1bdd1d8e3c9872e898f0eb426345c3834a05141a4820327d244a200cc0190b851d6600c87588aaf00642ab43f780320fda3b0c01928551d3e00c93168e9700648b747478032498239bc01928351c8e00c93fa8e4300648ca471f80324d6a0fec01903f91c6e00c91708dcb0064372470b80321c2a38bc01921c91c1600c92f289a7006426946ff80321f82376c01922d91bae00c87e88d9b006487346c5803245a2360c0190fbd1a2e00c912a8d130064890402f803200ba044c0190111131e10c84c689b709fc13d8c8a82d705ac1d683a713a9131e26387bb09b51a1633886690cda19848a7467b8c4a1a5c35c90f921f9080e0a2812683ef07dc04180870232047c015820308090806315820085bb035c16e465380921c8a305c3050ca506ae33d81aa842f0dec10b45938c2a164a2f3c66d050d02de02180b6893b055c24e4331884e0cc22f1c24d0dd902fe11980be8bc3048c917433b82460cea1a0c12306810cf6091833c8bbb048c3444041808a01022d7c2f5072a4b12238c12308e10f9e11d83e68807048c96b43f58c222e2218ec0372549095e00c844f04ae46e2039c3350bcd01c634292888043066468c401b8036008418e885e8043006c435881d0bc6222200dc01b0c16008403985e100e2204c18e8809080612cc40783f5219901c62f085af00e20144025804d0bba3ad2038c60b0bc201bc036804b03b6073c0388d4a8b5f16bc2f045e3896616be025804d0b5d178600d860b004201cc18e840310a62034037806d03b64ddc0e78c7b1f7a11b47d5431d863a178a2d7ceb900e2366222ac4d121f501c602880710bc10c76230855280e30144025804d063a128c0388eb4863b0144025804d1d7201c60d483cb0b5d006e2bb860b0bc6012c038812310ce206c10f8305003621742598455248e20bc1d880b91b361b042b3868b0969006e2f1806d0036185ca1283972235087e4288847020222a2038c8a910ce01c4400867f05e61fcc3d0868d043e1aac1ad8804843f0d4c40740718c160bcc3f987a10e6a1a342f1806f00a201340388837043e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c1568e5c94eb05fc7094a71a3e229ae3e1812901fe36d2409c2c714091ea63d48d2b033a394a3d4c199032e344a203c4070f52204a534cbf50ab1299e89d81ca94cb3efc0bf8f3686734c142ac423f847e091411c83391fa923f6542837b11f928e691b8a38877705241dd47d581ca1f523d2c1430f4918e611e863885bb08d416e42c981320b224e4c0ef139124f621b893c918f090446340e38732038a343c15d0d0d21a60a488688bcf19a42f341f3806a07ca07ec03301f9003e072800e8ec31a843b0473782461cda391c6b50e45298e6fa827d186d29666b38d09034a3482529caff14a62d6226fc4df188d295e1d883a90f5526869e689a0933701240218d94919b01244cd4651838613ec0e44217950a085c328481f919a207a50bc349068e3a024fbc2ad19312686500911a91b7515c391439f91b63d1411e8f6285930b24899416b82d6268450b839f13ed26860b589a094ab0a5488f807f041117b62f685f505a9294e0bf8b3c949b42c479e81831f8d26d652689b51bc2060c6e449b5949a06344da4a4d9c463e440bf8f189493053c0a18e94948f3cf4720817f1f8d28fe6718f3d03023f1a51ec27b04fe31a251dcbbb03062cf251cc709045e28de183833a9453052470b49478e160e6c2a38946944f516c4c8811a944b33f460d81851a61079601281e50fad28863ce92150705284669a82ad1ded277e4ef8fc693934d84970499994160e344e0487390e63f2a446c7a70fcd21d643a888c801b31bc6048c3d001a31aa4acc999030205fc614494b929637144e48ed29297252c4e481811861252e4ac8ddc841f0cbc10743198632252a3a1c7430c11283e05386c5140128160f282269403186c1468608807f00fc7624319863238041898de6934f0e644d3487581c221d24f8c185030e3312355c6ab07f21c2a4f7cdcd0322319a443c61b0545206640c888683eb07d438482a09267381c499903b105a41524f6c34b069a40d24e8c3171059220683189d101ae36623e5c7cb13da066444049ed9a5a065c68a44a7894e395469681a91e3d129e4f684a71a2927b60d381a31d4927464e8906293c3060c0bf8e26936f060466d48cfa652070a453c0ad05364f323fccd43114e06640cb8d108fc31fe43f08199032e34223f0cd3b0346397a3e5ce6b1a8e068c76943cd8f960f32010c8cf0fc200848eb44a7834a3622235c4a708d626dc82c49df9e7a065c76049d99f3639ac0d28ed2836b381c01981b493ab1c2419f49d19d72421c8138d99132b0514006407b8bea01ea4c6c98d132a33140c08f18932b060c4ca41e7a22e079c19f499b808a3ad2381c70313a2373201fc99b007e060461349d18316319a4e6cf1d1c4e061466449c982fe062c62f49c58bde17fc249449b8bde17fc24d46ed8d560cf229bc3810dda14dc1c146ab8d560a4a4dec5c3209526de15890028d8b19cc33886c4936b061c76b49af8e160cf218cc94b06320c547ea49a7867a0a4c33981d4801b0d2c0064877808a21da4cec307067d236602480451cd1233e3f08e58903f233c46c8fd5047e40fa3e5d1db1b92060461a43c78f960f1c40f942d1b69266e01f8db89333315c0c58dba932f0e344eb470382fe060461c46ad8d5a2a8c3818a9d02fe2a824cac18f18c526367c88c7b03123b5a4bece6f1f3e069476b44a7894e11aa4bcc5ef0c020a8a4bbce1f02fe3c524b9c5f3247d25c62f6945492ab3ef44aa8f3291273f2479f817f1c850506449814092db09ac06549619bca31fc0c28eda852f0a2414b4959830a31da4aac17f1c6d253e132921892973f5c81983171c05251e186802e85333a3c838834d2011075614c81d4928b359c82982a71df924f6219842d21850fae1f58dcf1baa0c4c6eb4931927a24c470f83171fdd01de6e980771ec524f64988315062637c2499ce0720760c5c7ec49319fce384c18c9072925b012402380431ab124460198037006230ba06fc0df122121de0248876925710a42178eac924f090411d8de8828305046d381451ba9248e491819b032e3a22491cefd033e392248ec049008a3ac2439c8731b4508c6118822d0471233e46c88ce81bf038406f491181be039406e8c768d9f00cc01a803118451a0e34186cf1289243622091c88ae710a42b9490b921641f4752834b2035242e4858e93068e39fa485c349069a4032482c349069a403a40ec349069a3d521f1c81d07c51b1608786c491ff069476548fb806e00d473b48a5808a2292453cd29033a3942448c045114d2066070889087c70f8c40c8d1d03523912443c8871121237e0cb819f1e49224e0a4889291b708ec1208f46910f039444348d9848608ec12088cd1fd9233e46688c684c703fc13148cd84624ccc11c48c7847a09147f048ad84f62512453c049008e39f2452c0470086341a450c04511410fae1f58315062e3d22451c8a31dfa06a472448a3834e068c744489b8ad641aa444c89b111122860218d0290b7091442d43bb90020eea44ece57033e3c820f8c1a503e105060a581490282398244dc89b0332065c672489b9b4e068c674481d903220740d0819f1a010d461a8896c81c707fc1b6829281bf037c06d80e31951037e63680df1ed922364468d3b01a631b244ac8951136037c06c8c08913731dc0698d46912b036c07180d5182d06d683381b520bd) (ReplayFast.packedGroup 6 0x9045484ad99e0a32bc0c28e0c807b00f484e4ad79e2638740c28cbe807b00f478e4ad391be1552568cd73152240ca01ed07b209e3a8c7fa803d0b85098e78990711d3242741319012959f32c470781851e0d231e50691a6847f231c11f8fed047640fa453cacf114e02ca567c49113412b2e5538e9691bf1ad42f985fb08c24eb2364c6c911be3e82562c86910d6377a54ec123229d230e4618dd8847f090c11f46e380260fc43714a9b84ea027238bc7170aa91e367c08de1062e3d3a081c1030a4e1e3254bcf15212a069474d4a9392f2210c14e410382062972511c033006230aa50ec241048641ea4ecc3eb0ad624c228fc51f143900e66158039190927064e089d8943b28742938a22919323246c68ea903463c8a464ca9b1a62069468c48c399d2069c6da45a1a62a168244ec89d1daa3e740d28e6c835306a44618ea70346362a461c1a5034e345a2ecc8c31191175e2ec85d7011127ce4f98d3c931326247ce89891daa069c6a441a99a5e3c840d48e56952302440d3858a81a72a4406b80d318a92a4669080dd180d2a062f985fb0c951b2646f86c894a3363c79281a31d5524e630989388f5f0eac3d74a3b808e010c6b049ab855608d41734585909e4b920d0c1a1033616120d0cf25034234ca46fc9ab11be396a50fc9710ea928362fa85fd0c95131601884c51131147e291851f143d27e64dc851f137527ce76481a71ef1276e02480431a89274e35a854d223218224e0c9c10336065c75249c19e3e067c72a49ab8336065c75549a58332065c68649978692080a44ed245113926264c48f210332362a4c4c19b034234ba0d5c1ab131215845fd4989a32606ae0d58a4c930709a4340487198fa21c460e49818e360cf20d5c1ab042e1b342b0494392860e3c50548eb8c7e0f7a1bcc379141a23ac1d789d292930f6419d493b92860e444e041ab835629323f7c1470fdd1eae07987ab0ee5216e5288c708fdf054c73040e181c23dbc6a48f7f1cda26547ad46bd8d7a36723d5d215258d1b6e51d8b588d933b640d28e7089430a0c1d684a0835706ac2b046bd9b3215ac6a544c598d6131463f44898912446a34ac531038519f61c689fc8cf727e44cb867b074e254a33dc997134914ee2b58a3c89af32e4624834b1939038626b80e101aa35b226bcf6f01ae35221a8c3510f55133e3dd8345135513162cf8c748667054c42d42838506149c28f89888507260c291898083f71a5435e41ab8d9a06aa0f5c26f076a14ea0d5c333157a2b140f584610c26509424983f121f627cc33084c509ae07ec89d8567136a04449c281ab03860e7426784a50db61fcc3c187ef0f1a0a0a2d5c5ab264907ee0f590fb09ae1364334867508c2184c1998493284a1ad417a86eb014e1d4c01781fb153a4ec44da44cf92760e3c50141eb86662af40f5867b099e26d233dc62d05e2185436483b90acd07ae19989b503d6133e3c0898c83d726d49c28abd158a0bd433e856727c206540e1839d078a12944a486db071a1fd43d9867b148a07ac1028709099e2204080845b0966276a33dc9b1137626e433d89b293e718b4391433393e643ec26c86690cea130430986b5150226d408c811d01060ccc321898d2236120c012875c950327cc23086130c661baa4f9cac1136a046401192af131919f630a82f512e625c437544e5888a10fc1f741ab82220fc430994132652070c1e4864b0c5606ac2e286950d721fcc3c189f309ca290453789f5152a131c4cf44e58a4e19f427247ef8fde0fca4f9ca2f13e62612522c33b25be19d42ab855493f718249e6838a93e7293c4f184c714b5005e00b89f2899f28ac54884cf14b912962528a989293281c50a8523150110ee4fd843b145524864908929100a252222bd0bd217215ac7cf43a9875223b41d8897487530ea422b46db8d7a1b6c34b8a6e8c1f183c4ba416d82da24520d5ca9914e62a4c54b8a450a4606aa564c69313f1297e293841094a309f47a444a189422944291851f14bd29261368748883f292420f8e6e958b42b47c8856b21512af655e8fc69587130425f8088958302147a5426784ce00ba55ed0dd0ad6437a54ec1f90665261e4c38a84922f27f425989fa920718cc54e48e5922e23bc47280171205230e46188bd002e22fa0b6c16d11d92ad6300867322cd1dde4d1877714312ace90f82f295632d640c08aba955f38bc7918185199d2ab635083e495472a8c6f18c7d030a3b62555d0831af23c3c19890849553337471c81851e692a9e55389f793ee0aac1578c0a93ef27dc6084aa790b20614552caa505560abc68f4aa59a4e0ab4776485990b237f41568cf495472a8c6e58181186d2a8e0c5817f18c927aea1d89ea9543185c9754a9f876e071a24cc4990c661822323c0ed0c8d2a7631e86089537069c0d48e58885b10b421990c6951f3b5c7da8d4b1f560cc47de4a8d9c96348c0ce8ec89517113c225864a92fb25f4545819f032e3c8a545ce5903363aa2544c429085e431a543c0e101b632ba541ca831ee2037463d4a8381c2036c656445d94fa117453f428f8bee15dc2f7857d051e13bc3254a8193f610444fe45a7a33a169a53dcda103323cf249cc9390c9529e63f691788ea30abc3a84a5983ba46b2451cf851ec20d1c7d1433986721572301c8a314b117c62f88603092d07a60f4802e94ef)) (q (ReplayFast.packedGroup 6 0x106478c4ac9a0ee385c0c38f0e958b39646988f03132a3bca54cd0591b1a42047548995203d13a61a484e8936f3c8c4c2cf9f0302333a437c86d10de15ac4db486f9dae31ec7da8e6f00622612436cf390b8b337c0c08fc086f72a141bd886d10de171253ac78912aa1df47e08de1029a2af40ca81c30a1603064aa899b0d7a0abc060877d8ad638f40bf8f3881833ed46f08fc1018200cc3be49d19c7a422c7fe89d11d79264e169846b132529ce6a58f5d1cde3e044ca8f70905b00cc01a8dce8f1b39bc3c68f811bc220b47cf486b90d62b140a38da693c7279c4f190db0866432a536c3cf06422882530c04900861a4c6c98d531b22223c6cb472b8e560ba2527ca4f186606046e34a4f831605fc6304a41948230940c08db69483062c0bf8c52946b08d48e64977806600dc6ed47858f0a3b1a378c6f112ed28ce5198fbb08623e9a519c435085e3ea24f3c43513cd18ee7a280771eea18ec7b44a039e1629d47be48019ede1a947ba43bb877620045014a2f900227e24ffc22f045a009403f80ca926724cc74549bb93763e3a3f7c1510fdd255e7c789571e2d098e0b58262866f0cdc4ff4a2b84c6425c8388a1b8d4a4272501cf7f13f3052c0a78dde93cf10bc21b90d0885710ac21890c293cb496c6a949e3886210e4867495b92b641224f0c431213d273e02280431a19272e7c38f1302fe38724e3cf171986061471041498292375c0a68f8e938710d421790a0937f011c0218d56829305440a48e2092ef25dc7c649bba8863c5a26bc4d703023c84778834d1cad26e66d68e4d030a31124d8d395169526b672a8d2d1e163bfc4ca8eee8e8741cc74d90470e8635fa3cfc1450f3d26161a4860a92ff1a940b54783800a256c3c18e9b1afe1d0c83947838ad61e0a4add0751d3a36044ca901692af0604661492599823c540c08f8c90cb393469289951dd521866dd81831ba917c637185f122990e361c68709062a242c4ad4315862a1c2441acaa5030e216218ac315055e20d46f683131c210c564308315062633aa430cd23030e33c23f2cd7d1d32265480947db85ce26ac3c3c2af1aad083678a8e1f030a33020f1c20d03c62a8201cc03904fa37aa3c2c1871ba51e0e7658d3f1f120cc47c5477183be07923b6c253040d13b64ec84ec8a6736f46d68e211bae15ac2994743932a4052378c6f1030606346e246f19da6061c6ee46d59b062c3474f46af95d2278234bd10713691a4e02480431aed171621a86d48b4f3c1c707817f1eed1656679817f1a4915b680c89951d3d14e65488f1889db388418b8ff089973c1c5689070899342bc2768ea0893f4c8c6b244739e3638940c28cc684ab03c412a92e48833061471144119f82352c1578282881705748fc40a5814a380a1abd2fb04a6185c3a142f39ece35047ac912d26910bbe316943c8547158485841ad8c5a099417782a282fb05f43784177823a136487d40b5a15615ac7c9403b807626ec01d8987136602d40bb89ad12fe273a0bbc9cf106e2ad41db86970d5e458c3fa87f30fe21fdc3c387970d9616544df8461221e2c44492871713f226e42b6856f221614e425781cd0816127c09086130db2271c0e189570c56274c0d684f1138502d601d89cf130e26cc4d891630fee1b2c8778523139500ee01d8987146629cc53782f30fe61e84537867f02061a4c4f340718c4a279201dc9870b4e05dc22d91630fe61e0c3d08071016a297433f8523083216f4309898722c61fcc3c180710fee1b2c2b684af0d6600ec4c242138426280a05ad1630fea1dc43b680b50a46104421d40b58c4a1a5c57c8a2b07724644536894d016a46a20bbc9870b4e05dc8b187f30f0601c452e867f22c61fcc3d085230d261e0c03889e282ef261c34b8a4110ca218433f8523099211a41ab8a35099611cc0bb43578d2e0d5c2e28a2f0d72498c03844c9876e286c8878935149e028c29a84c88b4f2a644c385230cfe298403887850fca2b22159c3a70b4e0aca195c4290ef105de3d187db065500560ba8177002925ee4bd897495f32be450a403b8d2e189c35c87f30f0600ec0388a02949f4a1c52749a9962626a44d64b1387220e344974b11876e2562151c61b0b0a0a8a587cd831d3e41dc586d04b132a4062585d107079927964f286b8961302c42ef80b288c748242498463226a020488d4b079ee23c0c0c08cac960b3e049f38e1696074e840c1818f18a92bfe6518ef903023d8a4f2c69713c929fe4e7839112a129f64d983911269293e05880b32276008c03e880c927f26ec1c8893e93cb1a3434c89e49487060466443f394de0fcc5274a31a36e1dda4d4c38d071e249222cca7d08b229fa4cfc15925d125fe4d481011395084e1098a5c92f725ac080899e866f290c19b8a3092bf25fc4bd810112bd116e22d8a4095f3272c01d899e95eb186c0ea849686af0d5c137874892b34c643a7455181561542206c95908192bce31586a295e34cc410586310c312bbe23b8902948f15845234aeba3ea1bda29ec161151614f2574cae90306061c6f24ae99b9a063476d49e19e3a27847ca490d82c22432573cfbd136f26dc799468f8d1e2d5a572d37d16951f8e33592e88fb31f8c3ec8c7302fe30b2206cdd518de061476443a18742103463e818d186d2b8e42c818b13ed265606b899495c30abc158900495bf) (ReplayFast.packedGroup 6 0xf540968a2714421f42096c133002a0f541e583db164e0654127812d220e06bc557848f144a0904548858b011a318a096cb27002a0f6c1ea8133049e0f2c002803b09d606540f682a9032626a48258e9f198a42641208349028a0374575812c849f41dc7878189197504ce00a83cb03b204cc0d781e5164e04cc883801507b60f5456483cb000a07b68588345218104ce002801507964c641ea81d903ae072c53393e121b218543168833258209942eb8fb915861d5200ac005164e00541db910f153e072489d8b0a802b0014593803b002a071c0e481330262441c4da83cd26e20f3c1cd824f160a09041e693e108d2185413c80e7136a0a349b88a5321b20aa43168833257e0b94963847d08be2a043978955256e1efc3bd80e515122a2c55e84bc802b001459383c1054a26d488384b0800b2c9c01d8195000a0edc00a81d703b20f6c1ea81b70366289c510918707064d942fe8787155e123c5128adf1589005600283b706e600ec59384eb032a0d8c1e6898d220e0f3c9dc8b07048226341c483cd02222a0c4db845d0ada01141a4814509d204b437b872d0e821d3417483650766189c33f868d0d721fcc3f887330f2e07b44f4884113ba4cec8e184cd00290d8e00283b7156a151c88786b700762c9c89d81c303d6441c2858a6d26e22ab45828241045e03e4094d3710ca229d44c940f98c661eaa002cb27032a001407c81d907b60f2c1ea81b7036604a49b2836303260b4c4d4932711f602921b1caaf091e28941a282410a7104a609481e5a35248548d34129839a0d8c2578ac902521c2458b81e5045e10b43159313250d10b630a93f881f3001401d8b2709d606544da83cd26e20f041e7839b052a2c1413c824101f20aa48d482e5037a1ca43799371160a09043c4878d0f4a36cc0bf8e5881f32c9c0029371136a0f3c5828241073609e41e68295078200ec0ca90d90386194441687890a160eec3db899b018212bc32187fd0d76224c2169356800b2c9c88380f9054a1e7c0e681d703b20f6c1ea81b7023600a400e87d703260b4c4d49327000a23ee6c18f19213220f454847d786c612bc3eb89a92096360c78c909915be41da3ebc7c1143e094c2eb820a8f3f2c9c152803b09d606544c683cf07364ee413c856d960e090454189b705d61ca4379879f08bb39bc62581811cb10a961e581758782263207cd10701f24f8458481750386075c0ec8a4a82eb18549f08b27032a0f2c1dc83c5078205d4384829f054a4ac49038a0c82eb05d422e86d481f3441c59381950c2603e40e681d703b20f6c1e583d5036e046c011940b08a60d8c25787d709ab04a454c903d1e1e35e4807823515210d8e1b186bb213104a654c8a170fa503e6883803b164e04a41e083cf0736070c146928d21b220cc3168613220e065408e811f005203e426a808326a608ac41185ad0c964b1c58f8bf3179a30045d583490d4a4faa094d107164e06549a1811d023e4a341ef81750052020c1dc81c10252089c002856d1b051176562818314e505d683b8f8103063c3a06ac41f215a2c944e7904b1b063e4406a88fa825307041e283b9073a00ec59384eb032a1ec433e89a922f209e43f8879708ba4cec09481830dee3dc46a583630e5a090406c82ea82534cec20f8175030604a473749e193862782282cb450a0a31ba006cb03030606240064b458306063c62b4b439efe3c340bf8e14968336b46fd8cf3132a380a59bcdab1bf20d34708486190c206349de49f793ee328a282c1891d9107a602685050a1a142c3c981e90ced2cce519842f030606346e0412f8c2612040978342965303f48d1856b030600dc79347e5a3ee037406b8c0e8f8f42cc7f990a305021f1a35dc7b70d7615c23c3d2e328b60e0c11782750ec101ee3e086810e0e01ea23bc2ab0f0d0b8e23b82e30e210d8e4cc87b10cfa0d8c312868d02d64a421b1c9990f6219f42b883630f451f5e58b8a0d0eaa1f5c7dc862b280519ee83887e520810d160b583450cf528ae1558d5490670b4c419913a868b0d6c1a2452d82a6051c29644cb82a6052c710426392b6132c51582630d4a3c74594904e966300cc01b8cf71c522a446e04b2f81ae03946bf49b3829626ca53cc9990f6219f42b78ab30f4605ac53c4b299522361a296c52d02d63a42593c33900752c9621c843121492c8e6548eff03023db2590c60b163315ac78081811955182e7b58c6d1ece3d8c7b78e5f1d8e3d4c0188347046e1fbc30540b5816a42ba58bd2070e12079247dc2eb23461ca400192a911f52bde2b581831e0107463f781d101c128d69a781d492ef4de43b58af703a924ae1208a3481fb24ac3c28977234501de76380771ede03f46e9480190023d8a416c033006a00046f38ded0b1633aa179c92d077620b48a291a305e63d8c400816a92573d944958dd6962b010c5894afb8ad610bc21490c4925700cc8d147c385d6468c3948429085e24ac37987c31c6121ae02f801305d6468c394842f0e7a242c57d8ba50c722da2434c86910d508ce7a18f5304663d1235dc7a30fda1f4c51887770d7625d2589c2af23ed2c360198031000230b4601858b184d2be61e483dd07a6071c88383c6936705146d6467d8cfa26ca574cd3f1cc63d947ab89951eed2b469508e30948329046e8429b851a0a6c304410f89aa0c340874419998a))) (q (q (ReplayFast.packedGroup 6 0x15342ae80fd1352485457281f58e920ef207ec5a7025e09044da83c7091a11a443b9151028209e407e863102d225dc15b823f085e1fe207ed151025e0bac397877b0ae603f425e41698c6228d207ed151025e0bac39386dd234603f40198037000233dc0e78ad0825f104c3c28183031a36e205bc0050ace041c3ee86b5016e0f041cd82790c2a04bc0b492b3129e0f343568409007e103406f894b054215342ae9439086a090414b8497019a0bac31893af0e521c0c2bf87ad0d4a173a0b4c50b073609e41dd8819130e05a4204803f081a252c21a856b04820cc20b4c39b130e206428582790776134414a816907f208b42ae840f232615544aa88df0102100494f81f5047d08b614a861504f20eec35a846108aa1234054929f045a08fe17591a30e521c3c004422d93c607d4318842b17d22682004c0490086002434989e519f107d657d8a3282d30e6c14682952352261c40c850d0a16185413c83bb09a21ad4002906910ca15342ae8a01091a1e4c3b586310c56165c22885dd047e298497384b512be4cd40e782f2825f0e6c30a82790776001435a81692566253c1e686ad081200fc20680df12960a842a6855d086a090414b8497130e0bac318856b0e5204bc2a188d90da505a613c83bb000a20641f188fd02d2102401f840d129610d42b582410a8607d20b4c00507c623f414a8169160a4dc44aa845704821e320b4c295103205a430a827907761ad42a6855d091a02a43b5822d06f60fe61cf8241124e08ec0bf8edc86f70bac394870f06f6468c21289e30c621efc43589a086f70114021800919ca341492d8d0a856f21dc3e1422d87c6206443289a10c62278c2cb823f126605dc6e988a11ede01de7b484dd00ed02de08383bb0fba00142b384eb07be169c1e389b50de24acc2ae915108d2123405b850b045a26a44dd841304820dec2b58d3f1f163e246eb84a309ba4f02116c2b70bee1b5a05bc9b5078e157424686f122a2169c1dd84eb000a08b412083f9135226ec1bd856b0dfe398c69f8f89016e29aa1fcc4d1000a0fe445c851700a21b1415b422d8fc223f40bb87851ec905de2b5817680771f64206824109d6050443b83e3045a00ec5208ae3068e22f2198c54313b6468a185c437086a2212165ca651c7507d645091a282ef508c7044109877a180c1984107859605dc88387dd0d6a00149b4811d023e0c2c2ae80290212041c042808300fa155415293b9131a17cc30385fb23ca0e6c46d82a10ace130c13c820b09d607d4540858f22e616324afc2790d6a240c2b3841d13c613ac8d183309247090411d8fe28c17248c30546bd8bba0bea165c177220e4da435e839b13520f7c4d889a907361f7400283bd0e92085c16589578c5e1bfe0e788208d7b1f7408f807d01060474011936902ee441c00286ff2872031c35e41f585f607d42a485dc902b1dfc40a46bd8dfe50e442a83c110fd05de3ee8005042a05dc1e089570d7922ee03e811e8d7b001410a93e12352441c34388ba86631af4198816b099e0d6c4714957842a1a1c883811f010622ec4199353287122ee9cb887f87c618be0b688e482ef05dc2c9c083023d05de30a868707be1ad40bb85790c56164c9d6807d01e6046c278802904164b2c43f45938c5e0ef20bbc68707be05dc1de86150b260994a334177a20e05dc08e811f251a152c0158085083a159c28b88b9877a199ca1c40f581ea018a26bc4d71efd21264ab8849031e060c63048b59c123c040c28caa862f001474b8317154e22ea3f4c7e9023922ce5aa8b3903022ada458c8b3117222c408088b48b1b1174010858d01fe2b1247dd1310839224e077807490cb2bb45a3817f16551a3e2ac868e90c34f5437347fd86c642623f8c46b0bb115b613b92e48a7315b4567403d8a7200f236bc755269e1b5a341d3950d051e364be878d13a215ac47e47dd800a159224fc477093d1f5e65e8f11030a38623e8cf091c22061c83845a790c2169a3d2c62b0ec113a61349214853313a414c8e990696404a3cfcc5d1b86062c7684409949e10223cbc22d045e020c3ee47038e0625823c3c6610cda19a433893fc8edf3a9c6c5907f203a265482b475192be25ba3a6cff720b209f46674733810e130a35ec6bd20750cc682990551dfa359c19890508d7b40e477c8d63066240da050c697014209f42c58d048d2f30145488c3a8cff02945a08865030a31146078995192d0c5e33f83171aa239d44ca8fd08cff36bc67a89951bf91636583824115061174175814525521ca2247c02522a50bfe7b888a11cde3f047d58d4b1dae03fc17f843101ae47c201dc91123da3ebc5384005800a0bd41ee83c90076072489d8af8807700ec247800507ba0f4c4c6456d8ada06240c88dba8adb30a40c38c568a7327bc0c38189187113a614c8349068e39ea247c00507ba00ec247800507a60bc486c8697038500ee01d855f0ab11336266818f030630ea266cc3d03123912258c037006a3fe2247c3c90009085608f811d00fa0852172c88105ca29ca002cb270076511c002447d920a285c74a43b39c8206446714363a0ee412c6c18cc5068b09043a8414b8296053c514414b9f02052c6f042e5a0d21af42b58ebd2056265484541eda40e1dbc1174133a3de1634128842c825b25ec4d14015958a3c3a002cb27000a00540eb81d90796) (ReplayFast.packedGroup 6 0xec1e3945d021e0f1c002803b230e0c6497185650416260c1ce83c9078a0bcc15a8005078e042488392e30fc20c4c49d8a7f14fa073c3129291095e0c8450684b8864316f43b68a3d1241082e35b86a104150c4e37f8312863300142b343158c224baa189c9eb15090c3e49f8a7f0a4616e2179c5050c3d0b8e0a281531cd9043e002803b07821594087826f0e421d242ae42cb9016204425988068337066c0d2819f1d91066e730819b1c9507467328c470302393a087c03b021e441c00285670aca0f042a383cf07a60f5435b810907c64a3448a88e3056a24241058263220e0f8c43a80050d4214243cb887709ae074429582b70ad632dc321823905c60b2c7ff89ed1d090b8e01889f70ffd0b2e5898a2b23ed0ade40e8e60841713441058593044d0ad648a88e306b6235a132cc951eaa0604774426389c63c22087c03b0782151c1e783d3000a0f541e687d9007e10342b285670a9a043c28582510c5a09bc16a8587070e18dc18682b5026a020c876425184662ab41178a40821f00ec00283d5079a15942b3854d079e10341e9803f07821f642a3810f04a21b642ae425184662904311822f15361e92119c2ab068e25aa0adca8b02b508a63e4882284232a9c301420ba51a441c9fe8517023a177408f802b010a152420e41a3846a0b2a099ca8d026634f40d18e60826706640cb8d0a81eb08a413188ff1cc500ee00287dd0076082c09980f5042208544c6854d000a03d410a86b505e218d431f89a913621fa4304421185ea00ea105c03b07ba1f7401d8133078e1ad417a93a50c2626a457285aa82670f4c01dc0050076082c4499343041600ec0028321026644ec88d802324020f3c4d4814992ae085a099c7dd00760f3c4da854d025e0f1413c82b70642082c35a800504ca4e5c17186f1103204cc21686af04a21c24121843706e2084409f83e3114a468c01988590ffd04ce00286b504ca4e5c40c86f1026618544da812f04f20adc190863104b205a428c8b1706e208449e685bb027e0f8c452940112ee052459985d923460a5c11942e3856e07ba132c2650c2a1c0495f42b7810a021c1b8423b8b2a34fa057c589015e154a0a4d29f01ca272c0a489c3137e1f6c4d5823b1f9d0a5e552817f10b10a56552885905560abc0bf8d38833b39340ce8d24841700ec9a1820a84c7067c0cd8e4c84533e1c74c81971e25082e1e783db078d05b666c81811e61042606785df0199041e0198858815b109c2188bde80f7208c2b3403b800a00ec8be9235039a041c3ee86b500f603bc24e86e703b64acc09f820b07aa08342a580ad250e502c4d48613091a009c01289cf040e1dac1e581e50ace13ac1148295061e278405b841d02120adc4918b2f08ee47da056c61504f21f74002807b007603bc0ed820d0a96153408383d5041604fc35a849d25661b9c8be9235039a159c1e581e504520a54171846f085a08e4056848d13c605b4301862e82db229400282b71662133c8d18b2f01ca0e32056c239000a02b4013841d052e180c131816d0f610a5e11c8005052e05ac26783790a560bcc13183150c1d0bce4528005094e1ebc072860f0ea2468c14c84b310750a5e14b860f0ea235f4849867b09462a5a171c6b5000a4acc0f282790c6205a428c85bb0ed6085c17186030632239446988d525e2189446842e3914a001415b816b099e14ac49880e5234626ac12082cb84763f3215bc005052e183c2ec82a19afa3a640d18f12852f2a9442c81871afa19ec0d18e98852b06a453c895a84531dc4114846f0b5a208a106d19311be154a105d17d2526154c0f7c487267d029645a81a9014a07bc046824104763fa2046c58b1522023463041ef9e4233340c28e2c814b34bc60c818519f501ee002803b020e07bc29c807b13520294511824104160834072829501d2127437389b3138e10d414b82a923ee01144dc4297800a033214ac9a9014a083407285390482288c14a82970086132c4e3843516260f2c56b4297800a218214accf3181e0614692420b80f607bc002803b22fa48d408387dd0d6a1b948e981650416159c07d8646841700144d491d302ca271c29c917d246a1b944d980a50482288c4e783cb0c86273421c829705521f9203dc1ef000a00ec91a87dd12e618544b8829d0d0207841058295143e13c403d855d00361baa14ac005007607bc0c981cd020e12bc8e98165052a190c14b87b11332183c31383a925210a5e29c8ad7138e25fc4e64295800a064c1de428d887628b20f7c3d5007503f61f585a709da27640c183131dc102de27886bc80771f74002856709a2041c35a80b70c7a190c31980fd07820e6c11683cd0d5a00fc20687d90e061574240943905c621d44bf840909f6490c27c84f703de00ea116c0f30dc20a5a07ec3c70dc226d205bc1070fba1ad400280b727aa03f41e0839b0c2a08b4959894f019a47943569188845b0e6c13c80050ace13ec0a084f710320f8c43b91a911fa08b401f840d12961f641208b0d234612dc47c88e9074e2302116c39b235200142b384fb07c6206413c814109ee4f5426884eb052a08b41fc882d047e109429f806f051a0a5e8c98ad2851b09e435a854d0aba123450782b7127a18c4165422d800a4dc42ae848d021103f60028567016e13dc9ea84fb09d6041c3ee86b507be0f1c4da86f12566)) (q (ReplayFast.packedGroup 6 0x1ee1e9800f079a0c9c1968035072600e40918311160e0f0415e8a83270a26dc9dc81c308ba0b2448285c300f60aac77942bd8c0a451c15e431780620cca15ec5fd0bea14f203dc1e3056900d62fe86050bea003c01c8123006a139c3d59215283e020415e8327066a494c0e8801b091a4e3c33b859b00fe020450685db0b5201ea18ac6050246006c33b42bd857a00e401a800f078217f430285f5283e123490a806d00fe02043d5913b09ce4f34303839302460f3c50682e3067e166c33a8307128e176c13b83ef0b5a0b4a171c6070bfa18142fa89fb0d4e0b4a15ec039006a17d42fe860503a2507a0c5c181193d05a6206824102d2062a035c38b133a09da01ac6070bfa18142fa800f072600e4035832d064e0cd41e082e3057a0264164862f0172003c09187eb24a60c442b380c90a0603b4305819b006a00c46438c51187e170c641419b9122182c4e0889d086a1fbc18a819b04c50c56084933885c70f04007806b24a60e4c43f42b584820ba48dd836484f70b1c1de42518902157211fc7f90862109c3d48fb283c7053c171406b801e0e4c2fe85f500720c441e087d9079e0f4c206803f048201ac04c82c914820aac05c82e90e521cf49bf87df077613ec0ad40b981a20322035c00f00d60f041e9803f079e103412087d90c0a0c4443a80b9055209b413882d305d2013c394873d031608ec0f1854b09a6158a11dc03f081a09042fe85f5001e0c4428685e302b61c0c103c40907761a941b541e3862200fc39e818b10ea103412083930246202454e93b70d9e0de428584090776194c1b5879f0a562a44407823e83171034120814122520d248f686970302062c6d240b98aca003c1c9806b07820f4c01f83cf081a1f6430280390a9602e407e866b0a1a0cfc1c58023027905a6395873e81fb048c33b8a9d060e142c12840b980d6152c00783c107a600fc1e7840d0fb2181401c812307c60284335833f03c2159c2818250814309041c988090eca238c1a480a080d71814007839302460c441e6832d064e494c9dc806b0ac613ac8a3845d083e0f041e9897d136e2c1c1a4807789c244a2035c605079a494c30385fd0bea155433493d7010601bc03e87230fce0f041e983e3140a1fc201cc399001d006e2a58558801f00ec00786730c020e1400d800f0c0219cc035401b872a00ea007c077007600e4007821504d212e2007c03900ee00ec00d800f01de0f2c510401b878a29b2007c03900761adc00292b30036081c2438169092216ac40c8077025e4b8c8c3830f130e11fc24683df0b4e0e7411d8a0d08de192c35783850c3a198c0f18aa10ed6003c07e865511ae1afc0e787f7107e1b2c199856e801f006c10381690072123403b803b0d6e12442d5848708fe001495992e3130e461c187812f103208ec50683850cc6078c3b586f10d5e10dc2b3892b0b4e11a432c84f70282229411f8779001e0ad40e786ff017209ec69b423b92561bc42348005256618c41ab82190ed6446c9ea83bb01fa235c0e7883f146647dc3bc80b9047633a40c38d1c8627073c44487f90dfe28cc0c383590eb50c3e117920708dd05a601d807704d20e1418686630f3a09e400d8039040e121c23f848d230e4b8c35b800525660bd42d781ed0ace13ac4c383c5079605a457885a7025e206437886af0472020c9218a2f05d6279c09a8729114a1cec59480330dfe14ca15bc39111ad08663188637279908467dd8f3102fe38d203bc03900760e5410a803b00721adc00292b303d60f4c1e083cf07aa0e5400d8207091a0adc972806b0ace18c431586630a52207c8ae81e300ee0ad446588e3239a0864489407780361dac4c38039000a4acc2438819091a11a41f18077039e1964285813f107e27cc4618a3313124634105873f042247dc31d42b7800a00ec01c801b040e11fc24386b7256607ac1e0854707a60f3c1ea83950bfa13a4506807d06ae481c03b8915056e196409d850b056a24245018b430a4e15ac11288f4856f001401d83950036081c1ea83cf07820f4c01c847f090e13a403e85fd0d6e28341ab8547256607ac903807711c6242c15a8909265a2d0c2b582b71ef101de00d876b0072001495984871032123423483e30cb204ec1dd89890a1624b44c381cf13e6230c519839f231a1cfc105821123ee01da108c8c307560a5431c8f4484173b3c3bc8f9a840f157400dc01b000a074200dc03b003600e49bb86cd0fb9006e01d839500721adc00283c101f2074400d80b1012e1c5c2b241d18aca11542b34039807219cc01d8601261104962b58ccb03023c7a087cf9d1e420604666410982120d241a38c411c8e060472e410983a20d2c64c8f5903023bb2052cb0306c100f6470852311b900e601d810f25c61adc0028983230e042491a83cb24660f74113820707020e0c331866b061a17d42fe840b284e14e49148039062e19fc53f87bb072222da01cc03b25c60e0c2fe827507020c340029235044e081c0928761246614e430386750cd6198c8be81cd0422180c01c893b14fe15942a98a7d0c4a2184052851700a20d0c18a855d0bb614dc01e84af0d4a16e494840398532254c01c891a824b0014919853922fa4b3c94280a5024a0c5c33f830f12750496108860304160a6449d893f14fe148c09283af09be247a105c96912c6148c4b34109821e) (ReplayFast.packedGroup 6 0xcd4196803901fa4e140078311012f070c89d809681fb074403c40cd85f20bc4066887e818307d42b24079801e00d419a832d00720f041e980790d6a156c5ac8b3d172e20f45e68a9103022b749408aba80f3157403c406781821ee403340c1808e010c41f8d5b0ad6357205cc0df27664ce41cf8b19164502c60248045123a23642b58eb2814328cc57d842b02d9025e58393b9136e25f404b845c80f30f4c1e0800f006a0cd4196803900f215943c08195001e0c4458393b9136e025c9c2845c812f05142e18ed718c63b8c13e801080f300d401c878100f2157c9948039006a1e0403c855f130e003c19693b907a62c1c12083c1066a0c440e1809708ce02840f180b108ae1174573886d0b8615ac76b40b1960e1e6c37c8711084a111415487b9150623348fb40a18bf617cc29e4097930e003c01a832d27720f4c58382410782002409189030aaa1f5433485e727ae078c22b8085234a21ba03cc03524a6003c1e983c1064e0cb41c9812306222c1c9dc855308ce159c8a381e3012e01e406780b905520ad4050845706921172050c379136d025e1f189b708ba0d244714079a3d2154a01ac3d3006900fe2ad80b10abe220a01ac097007e0ce401c8035227600fc1e081c30012469c1e78097020e1234234858910320654007839302460c444c386b10776158435a854b0a4218ac31882310d46278c9748677101202148ae876b084224b403c80a1018205ac07e8177100103f614a91f68183206449686c70dba082c4a2829723ed028610884a1014101e64f1823907762064496807900024ecc5018b430ef215ac1124079925a278c11c83bb103201e407e80c102ee374c7b58f691ede137418e4107806a00e489d803f0ab602cc058855f00fa008c1e0880c81830a542c580c123ee00cc67840fd8472206450183650e7e06d414a82b480f308e41dd892d10320284185807902ee3d9a03cc0c100f244f46ba40c1856a041c9d940a19c563e6c0bf8f1e812f0f4c01c8009006a00fc04b913b001e0e4c30983c1079e469c9b88b050482028406087890f6e291c3288a7481832c14120913b038606542af898708c61ac43c4814b0181028652980f8812f44ec05980b10ee60094011807d00fe4dc41e083cf0386469c58282410272089c094403f87a60f3c01c80352276002400783930782469c01f8589012e12342b28819234e003c09183110d6a152c29085670c6218ac4c382310c5e0f8c0e7850d0a1613ec46189f31f4a276c33b83bb131200cc9d9915d0666228a04bc589227602cc058807f00fa00940118227026a0f8c47189151216242404b84b311ce0404479409791d2040447c403f83a20f040048039006a44ec8d380b301621dcc9b880970aca25542aa93d509a2261c22b877d082100d61e783cd0ab20f041e6803500120f4c2af86b5081a1f64007803f014206f48d3823314821c2419f8307021e020c11340a1807e10343ec81c30aba14843a4862b046627fc5204035806a022e35a8564806b003c1c983cd07821f64004803902460c441e783d3081a00fc12085650a9a00d448180df1296022c154862d05aa1d2417486090e521cb430886370e7a3e5c38186cf067e19ac1bc80a1276e081a050c4370e7a1034120814122521b441a491ed039e0b2a045c03f081a1f641198623148100d600783cd07820f4c00491a7007e0f3c20687d90a9600d407e850d0acd00d600783c107a621d400491a7007e0f3c20687d900720c441f1816901422a9c33589d48013003c04580390012485403e8605227600d409193d70782070c082850d0271022e01c8009006a003c04585fd0c0a17d4a0f848d242a01f489d84e7279a0e4c09183c1079e070c092830903d2043a092c5fd0c0a17d4a0f848d2276048c171833e821f048c3f1408b8c0a17d42fe800909ce4dc401c87ab0c0e507c249921500fa44ec9e68035001e0e4c50683c1079e4f545828241021e022c19f410f83860c2409c8a75042d022e0f0859114a900261e9800880cf019c9d9807b029e45240a98c791f523d347ad82b11f8a160452c407b848a08dc11e8fd2801301ec01a8605001e0e4c01c8123078200241968327066a006c3f586770672003c1888987119e06f416486a30b3a022c1318aff0346217413282ab05d21ca438c929d043a0d340ee8e728117167416480990bfa17d40f181090116043c2d4864b10721c441b282a90e721c541108ee71ea60604649410f8b6e190c06f8b211645022e164810903c6167404c808b0552032c13b807d00520462045c24106ca1ce438a82b5253a03740e98c6a80cf043c0a9812500ce4eca004c03500f60ce41e78035130e00e4007839300f60f0401f87d906221034120823b060e0c9400481bd01320b240a0827702120aa41b282b50e7203740e986ef1842313c0f891ec80131b3c01f840d0482261c3ec81950bfa17d443a81c302b610241dd808b05520b4c17487290e5a1cf4387865306d61a942958703162a1b443e4880f001108ee01f840d0482003c188833f047606f404c82c902820c541c5810914820aa435183650b3a217c39c423b801e0cfc0f0803f081a09044c387d9032a17f42fa831110ea070c586815b0812022c15482d305d20c54394873d0475022e12082770116162c733856b1296190c38183330d4a213441483a71155)))) (q (q (q (ReplayFast.packedGroup 6 0x19c00489b50002003c00e90d92276070495f92cb006b0cbc1ef401d80ce070c0078009136a007401e806f0c26065400083b9042e00d40368709061e0f1451b403580ce070c1dc800f001226d400e803d0c2613ac0ca800101e6120c25f84790296190c07c890304f2484c053828b006a134c258833b107a107c17f888b01aa060c51c801480df000400489b500ce007401e806f001e1e0430a921327c2070c0ca83b9042e0c3c036c06d00f101be0798ac126e5007600e806f023101ee3848a37061d01e61e282e480db13ac00489b5001e048c48685bf228e2a3c1918881002a2aac0c186d480cf0004004800f02460c4405b92b300f2019c1828397070a0e042f285f50bfa0254274826f08d21eac992807f00da03449ea864b0b7a074424685670a061d1c3c583c5130e01ec46588e312322014489407b8fc208fc3e581330ff2073c03d8a770482078c01b93b30ef20d2c39840b78d6a156436d40b181e209542dd4079800201e42ae80b101e20bd490a80c10199016e02d88b08163002400092b3016202dc1f188b100b6052205bc0b10012003c09180790ace085c27580010dc24acc40c855d091a11a403383c501820ef404a921505520b1c036807d27aa02dc9eb81190a1201ec458805b0f0501ee11f807a816f206409789af12560f84317886900ce22240198312816301e400092b301620ef443f4079800200244da807905ea07443c040798002159c007856508aa103c268807926ee11242aa822d041a155c540808100fe1a842ed40b1a57e02962a68564814303cc24385ba80f71f8409987f90482078c01b91f680cf011402189cf1142060c680403d8a6a06aa00dc123009e1a9c385833a800300041ec8009001e02844c6801b014a264400082f505e20bdc98d88eb05e618d432280b1109200f405b80670e12042419c911d07c6238a033c2f306220cec96f864f0cde16d428b810900f614c41a183e3112a278c03340b7950a1edc4a18a1a807b0024050898d014a4c6c0588849000218d417988eb05e20be405b87090212261c01e81c313a6158201ec84b007902de004800f014a000431a88eb05e20cec33786950acd00f63f383e3007902c600781230b7e14d49d584f90be21572052c3c900030284004800f02460c44052898d00020f7c4c892c90646057c19787c10aba156410b81190d6a00a400e80230fd62b0c42480df020e0ce405b850301ea4cac05884cd0226051c45883e31382073c06784351e860aa48d181f3006231a207ac0f5124a22c42b5885a822714ec26d405b871e23b2000c3c5001202844c6800f02461574309855908c2000424b85bf1092006c02d832902260ce417d8707141a0e140604113801226342ae86130ab211840008497014216fc006884880b71574309855908c2125c2df92df001a145c1a184f122190036081898680030024050898d001e048c2ac86b50aba0c4418d8481098212fc424814b0c86056c294832900020e5c92385c925b63e5c2b393bf09d6140c4c3805b114a21d432182f3014a0ccc0068113142204a45214001801e002405280a1131a006c2ac86b50aba120418d8849098212fc0a582f30fde2bbc0ad884304820c4410b814109d60ce41de864704f60aa40068037006200043fc913d1825050618d92b50281056e004898d001e048c2ae85590d6a028426084bf02962bbc18d884909020c443dc833b25be0c149eb8217020e020c275833910260ef432382a90019052e0af836d0ed100364528875014a0bcc3f78643048247dc592852508621fe400641078206085a02dc0370062226466a8c9b0b3e3342006c8a510ea1fbc266800d020e0ccc352805a828321d41208643078a003c18886a30ace0ee44c387090a9e229421f841b004e0e2c13c82eb0e521cf41b5852b0efe1b4a094c183031e319a092c52b06d5041e633818f1db502be0448545045502861e3800987aa002200cc349225100260048019015e157c05093850d1d02861e980090cce003c00c8673079e0e642fb86710bde0284147864b067e0aec28b80b995164e3a050c0090782003c00c80af073203ec22581c322760282057c009079e003c1cc8673017202bc1479253067d02be05c80090aca003c1cc80af24a61ab205cc00900320f3c00783990ce602e4147833f07a6199c2fb86710bde192c15d851701fb058499640b98012003c2b28019073203ec22580af01434e3c35640198012003c2b08567014206f41e783990ce600641479329067d00668c985ff0c02190c2c480fd013a0062050c3d3001215e42bd842326b20f040078567130e0f3c1c98399002600dc1f885f70bde0c44083828f0c9612ac2d181c3227614d405088b305ae1fbc3b2869b021202e2083c0090782003c2b389870ac20f3c1cc864301fa1a440e1913b020622ca07ec01307e217dc431808700fe130c24486ac812f18b48fe400987aa002203cc4d121f6512201ac123228e13dc279853f0f2600d201cc4a3065500d6037870a801300e401a807900121ad42ac800f066a0cb418881d1270a0f4c1e08096801301e40078035064e0cb4004839307820f4c07e800f0246006c33b8107067215845798520820f003c09187eb0622494c2b2856708c214843a482fb0a06085c48186310c5e0f8c0e792b30c46131406f819a81fb0f4c1e0800f006a) (ReplayFast.packedGroup 6 0x162c50e82351246175c7cb9008811b4a1c0028311032a02340518cbf188a31642e18ca4814700144c3924b0145023682490971b02090404640a3926e028c14640f18ab61ff204ec2af056900560008165000a06e492581b703b20f6c00a844f07861efc12b855f05a6156c00dc46b0259005692180050002059494381b3036e048c0ca8795088e112c29486ed022a15741ee8a81141a15543c8809d0ac21c2c00d824f01e2005436a81891575074e1c7882683871c2432741c184d6099a0dfcde319fe06646e5404386a20e9402188ee836b07e419d41ada6520cf20d1c09b01c105c626490a6825f4774168812e814305c40bc88ec8027004c05041a18026509a087c013021d067e0098aee8003004c000419b802606b20bbc013053505b600988a682d3004c2c2415b8026210a0aac0131491054600987488297004c2d5414980261eaa0a3c0131205050600984988277004c9d6413580262232099c013101104be00987a68253004c3fd40bd802602f208cc0130c8d045600985e68227004c143410b802616ea083c013257d0176009805c81fb004c9e640fb80264f5a07cc01325cd03de00992ee81eb004c93340f380261f9a078c013228d0386009860881bf004c33b40d9827a04ec011807d0191035615b88b6805b009c01684650d8103461e086c881830e4c2f040b982e205bc50440b7942a0e3c4a640b38b920012058d385023e047403e80230192101a056cebf1f85022e3a583c10e9d01ee03d81a11db2069c6a6407b83423e8203cc70d03d901be31382b280c30dcc518403785fa00da008c1430021017e0858402808706543d7401d810a007201fc15313f100f61ca8982806f0eb41a74011833e004200ec08707ed004e009806102ca14fc996844b07f9004e00e8bf100c2004c01b83f10bfe19cc2bb85ef0086126c91c803d17fe00fc9709369022e4e142e0831100be2c741cc804506660f5c05b9375175100fe00e8bff00260fc424d89c508d22fc403085ff0bde15e42bd8afd09ba053447d8be10c9200fc12d87590126503a01ec01307e2007401e4043803a2fc40308013006e010c5ff806f26d24e14188805f163a0114199807880df00745ff8bf100262bf426e806107b64d8c52e4043803a2fc403080130d52010c55c807b15fa018c9c28ab5042e01bc28f846d0c862faa03dc01d00862ae40c28b3a8087004c00e8bf10862018401b928727c2272413c82f515b6096c57e8b95008605348d1824100f30f6c5d44061803a2d5c5fd801d001219e201fc01d00260c743248243172900f632189c4803b007433880aa803b00f41ee800f001200f433985770afa00748d58948807b00f42fb86010ce615e401f81cd02ba018403c84af063603dc8e9849d03720e140db80fb05b2261c2b887a30fda055435d81fa80f31dd4030803d007e03f432180c10af215dc321808b07b6180433983850bee15f42bd80ef0d0e12740ca81b9036e01bc4c3805f05b25044255935900f213bc9a78279062202b403d852d17262ce45e38ba70b862c6a056c0b316e609045ba407b802600dc36391a30dba2e445c78b2b054e2b3203cc6010ce617bc14f833b042901861ea803f807a17dc2f780b90bde17dc030800901a2192c16d80ad007e00f403c8589003901e6009803704f225e4180809300f202c43da91a326ae01ea068c061001200f430085ef26ea0a7c3ba85890c0217bc14f857700260fc434140618012190c045806101a200fc2bc8577002600dc339857d001e0cec277825304f2176c221807901aa01248d18241165a2d2206acb3516a1034632180c10c0200f49ba80090aee15e49e780810bde0a7c0af85c0807b002401e867307b60cf4007403d801200f2066c1af24a50306371855c816f18042f7829f00260fc42bb8bb9172a2ffc5b6865d115902ce11b8235170901860308b5301ca2d1a056c0ad002500fe01f86fb16a902c6024804315a9022e009842f08622fa203dc0d7158d01e65c38b2b03062d1a037c6670ce21f32036c7d3146246d2033c3d50679013626e8114807f054c0a88b48807b2b949be938a803b4e543cc4001801202dc0268001001200749c28079136900760009385009a000400e81bf0012003c4da803d091a11fc243861302460f7c19c8159133e043c09c86a3068200a431584f108de2bd4277403d809a0024000801d136a06fc007812307be156c0ac854d0abe00fc087899f007a0d02026c00100124e141e3401d800200240078123003a1adc929864d0bc10076045800900020074007812324a61934149833d061204d403e804d01660a44033404d8012003c09180010c9a494c19e8309026a020c42b830710620a4c00e89b52566013424687930d5600bc2b282050a5202543a4806e80cf0024000801d001e048c3269253067a0c2409a807d0b7618b442a401da4a60f1a000c00f00ce172400480b70002007403680798c6a02c201cc0d9007101b600e8001019a11fc033806d257e44ec1dc81c280db019c03680c1000101b600e80670672007400080cd00ce261c29a84870c260654004800f07be07041dc807b00da01e400680e0819b157400e40c1a1b20f140e14079830626b42b58af71e1a34bc77889951cad01be31882190ad901b64ad87430ad62ba201ecaf303a90076000801d05ea4e9430985aa803b)) (q (ReplayFast.packedGroup 6 0x1405c8311006a06dc76083dd07b6089201ac00522764f8430d8034817344ec9f0861b278a00d64da90d905da00d41bb40a1a566004204fcb1f0b862eaa046c0b9014101ce00884ad256501162df8512802301cc008808d1319004600881b70199004604f80d300e6027c9298e5918c63b5c4c680ff06220cd41968ee31e1e011405f8b0704fa004479182cd0c4502fe160911c808b01cc04f898d01fe0cb478783351dc60c446318b3d24a63bcc05f8f390226077472c834b047a3b5c06d8143008a042c7998111085210bc7968f2909fa4822085cb3d0896046205fce591de60d2c11e8c631dae036c0a180450062046c79991dd055202fc38a86c7084a042a08dc1dd047a10d4088c21507ce0aa488e8f0281ff027c07f80230239042e59e811881ff027c45d80c8819b3cf4039c07302ea0f2c039c0cd07aa027c0399253037a28fa039c0cd07aa01cc2e283cf021600246714073822203341ea809f079e4ee40398111019a0f5404f8233130a0f4c5418b0702c203fc4be93b9132e170c37b83110e5a001408d837d00460fa4986410b819a0f4c08880cd07aa027c5588233008a4ee40a280ff12fa26144cb807303021bbc0858ae7023e1bdc3968b0715061884175411f866a4c9c002828923d2051a039c23d048208e40398b06819b027c4c680e9019a047c0028062823f0c4408f811103160b04047411f87b62632088c11107b6027c08f8111019a049c18883dd0317093c110821f031226f484c41218242407a093c3d50221048623e8ea906964202088c111013e26340909385046504860908009038d044604f811f131a0cb49dc8335047208f4188925312fa08cc084822b0221047e04f9107024e26340c5897d0466011c07f811f027e05840af85c52772042411b82030dee1bd43a083d3220e25f4002880327722a0c8c683690a5623f208fc11f013d049e04f800501a5044604f8ccf03023e7c0668ea9031242641969081028a0cd47fb823d062203fc088819107a20e641b2874d0e721f14377816f024d062e0c58f5c84733d3c0c08c8e8467312c0c08e6e845b337c0c490ac84430884625422b81fe0d240a2882b132d089683685c3211d08860c48e9e832303a48f2847a81430284483411181d205744c8811b00460c3493b80c6813f0f3404f83d5083227c40c48c34813f37246318111013e064420c83d50799087e6258cad18c6333c2e18cba843b0c2419d421b8782072210cc3db0679085e26c802e842b086c38e85ea8283050423a89388423072c0e380e9019508361d990b082fb061c7c9404f809e3e0a09ac0ed026903765438f7301ba31f200fc01f02f9082e00f87368383007c0e0402d803e00b2103c01f1301022e00f808a83fb007c16140af803e02ba0fdc01f0f2906ae00f81aa83f3007c56141f5803e26ba0f8c01f0d8507b600f93e483d7007c32041e9803e1d3a0f0c01f0e95075600f81fc83a7007c38d41c3803e12ea0dfc01f0e09068e00f918e8167007c26940a3803e1b02017c01f005d022600f808880a3226c832404f81464222025d0bf0ad642ea01bc3c107c5007e0df801f221e06fc00f8847009607ac41788af10ce16bc40d9111009e227c01b88a8809f068c1cb91d8806f1fcc39a8037072e20da00fc1bf016622bc02581bf03d620bc40d83b111521a34313882700a2013c00f81c30a9e068c55683e50b7a225c43d866b0c1a15d43fa87b3095220dc1c984708387211c40d8827105e227c9478866837f087c45741b985f615920dad1050d71068e028804f0ba2153a021c3a90085065e34e85a482fb048c38580de82cb295c021415b9d42065c7c94153880e494c0df41259db23c6c0c6818f1b96319492992b3080d0456184833c821710d496c40f1864e037a069c495281d033e28084f501bd02ee12c8688814715ac846409d87461a643a240918dba1c5437e80ba811f09240e1408d80123cf2037c0090029019690c81a3019d01860a2806506cd006618381b4802b00040dc80150c2a001492581b3036e06540ec82f52426006417a82ef011e0bd4177806107b6023414c87430ea2259c259895c80c30bd417781cd095e0f6c35d867a8033001400081b9002a0bbc30a82f524260244030924b025a076400c81b7013a1ad42af80a30a96023c03786a301a6056c41a8e05030e3bf2069c2f50f821d4c08540a385ea0bbc1ed846b0e12291204ec55b08b205e47914091800a00040dc801505de492c0e6812d141628640368627122e4a42047c2bf0e6601e2037c2f503b21854002862b02161f040ff87950ba6192c21f854e803300040dc8015036e073417a80190abe261c43d88af10ce22a42918ab2802b00041ee80050002005402781b9249606dc169806f105d023624f83db0cf501be4238851115e074c181806e8033013c169855b08d620ba00ac00107b600540008005037206cc0db8195011a492c4a1928706220f74047809100620624069809d048209fc17587290e7a00647908e4f02a604943af4019868a34bc6808153003102762ae8f028123023c04e8c55194e310c6068cad06ea024407f855b132e15040be409d8622023c04e855d199d027612086970b8605141a480d3013a301a047c55d049d023600081d903ae005494381b3036e06e40ca83dd01e2157c0468f07196235cc8389033011e) (ReplayFast.packedGroup 6 0xaa40be8223049a091c1a18fcb1ea23eb4352814b85d21d8c0a5417d9ee61a2421e8fcb1f5a1a9417487290f5a17340a581778b3a445c7a84165a1b201040d793851545011e023804102ca06bc77a8f5f02ee05fc9948dfe82ef010402480472046143c0b281bb02ee07f4002417b882a05e600f800482ef011c02081650376012481184ff205a40840d78f5f1dea060465093e1205e121c814856b22e9059602381652566328477a804703023d7a0b2c04102ca503a0bacb5b167e060455f416782ee44ea0b2c0232451058689d8cd682b704c40e341539cb631340c48ea0828325c40a0411384da09c4089414d904226940ce414b886605320a4ca7b1f8d05161d787128283070430c409d92522504497809d12a1018e0318473040e26a202ec05d281d04de2278167011104d60ad8f1a82271ad410b801e804300440104017952a005c50941019e7638fc0c28ce081fb00240e44027804e26d2078c0e104e209b405140d783824852067c0fd029502fe17487630b9902c600781cf1f2500a60148023014502be0f083bf03d102b634284068137378c1978f50810304140404091824603c2040c0cf265101460288f7280ef02d437880ad031a061c76c40739e0a41340c48cae808b4da40584027878e121c378401b800a0f541e58027249606dc2af83db003a0f740ca855900364b7c350911705a6135200dc3cb003a009c2af855907ba0f6c1ea924b036e075c0ec8195008a0a4c00d8089048e07fc05f80db161d006e19e8307010e035c057801a804f0f6c1ea801d03ae009c19e866b0cea145428d84410a7d009e00e8bf5004e0116091831107b60f2c1ee855900e603da013c3cb003a0f6c1ea83dd03ae076496f86a1222e020401388330326462c2f6826d00ee144c022932d24861d7203bd1170bda20cc2e583430d6610fc19c93a8804f07641ee801d07960f541ed92df0d42445c04081cb032a009c04c8210804f1a8496f866502460c4403f80770a26032c86c8343004e0094a28852906fe107203bc4eb028601da040c1cb0c0e026c8c5821080ef3b04860908f20da0d240a28076803b06bc0d883dd010200740d983d507b60b4c00285c9022e25d400281950202045c04883a3131e05e477a83471e2102464b28179012234ca080d385040d03f65528ee705623482048cef51e0a3c6c11a809081030f540808709003a06c40d983dd03ae0764089822f044e092c09a800502a60a4c3378675026e020410e92df15261d4c3b0861501f904de38482930eca160c14041358706516c2fe82750ec204e2089c7090ee2151c14e88528203075c0ec810101121a2c1238005270a0a4a080c1b1035e0f740eb83db000a035c04040b38166144206bc0870a8a025a00ec3db000a0f540eb801d0101024606b8091071e1c9c16e401d835e06c41ee801d036604d479280050b92082c169811312ea05e44b2898f0202262a09ac3d5000a19ac9c2833c803b00141ea8135003a21e496f401d826a00141ea81b3270a0cf41498675048e1c2488b81fb003a171a09ac3d503ae0014040c081035903767918ccf03124262056c4af0a5d01fe318863701c100f601e83cb249500f631e86430c9218cc923803d02c20c1418886b7035601fc2f0833b26360edc09a93290e1222940a085690ab6120424380dd015a04dc1798815066621220a0c08b00fe4c6c1db803d0acd01fe1e2924a807b0c141c2924b07964c441348305007a17d4139924b02ea050403f8164828317f435b8269029217d4139860703f20c1432183c5067605043ae82510aa505d6043844d088a1d7436f41658bfa1adc13481490c0e00f4044836d0bc2190c0fb816500022fd20b4c627036905962ac93a70283156c152411795c235841558d70807b0dbc04183050bc20cec08b8ac10c7a18cc35b80bd0c86192401e92e304121d740ea825104ea05020b0c30506360cf40b3862882a7092c123833a827703bc09d414d8b02173a0a5caa51df902b66bd8873015a0c5c4384137a12241bc7619031132a368a093c3cb063d047e13494508237184c24b411184261292047c3dd00020bd404783d3109e04444c6408f8236023c1ee8001023d046e17c82f5242a4e941ee80010c6a05a2047c11b011e00141ee928d11fa000417a80d50c920f4c05a408f824e052c09b811b07ba000417882f5109e0f4c1ec83c902220bcc047810882970f740008a6882130424471414394d214d2093c3dd00020f24090d385038d047e1e983a082370f74000811b079201ea08ec195024a054c0bf817c82370654178911c8097012c7d0407380e62f3208ac22d1e71044e810905b055a363a036c06d0eed044631f814a81ab001406a410f832a0592026c14d0099042e074817a810319bc087401d8102007207fc29d0f8d02f605e814881b70b844eb40cd966e03346fe834b1b5d03361a483471b5102fe23e81208173048c35a80f7040d028692981152451027e7508f1b034a426a01ac011167a00d436d8add006a2d640cc86b50c0a17e435b83c107a62f3416c8b97055e22fc0bc88c4806b1adc56e86050bf20f2c1ee83d5179a2e5c16c8bbb034e0abc1ba88be8023004401a92b280e72cf404f8b96806b004489d80350732001201ac0730022028401a90c1002201cc050803501723cf201ac1b7006902e600880730142))) (q (q (ReplayFast.packedGroup 6 0x15400280190d6a15940ba401980aa001401c803b003e28fc55191070d920f2400c855a80af01540168005007202c402a80050072282c0b7800f024901561e5800f005a0f5478d80050072426c04f81a7220e36149598472805b003c0028025001e0e240028039003e0234092401f800a00e4016855117ea02b401c92b3079a007c1e34053a56601361e0807a807b1e3c07d40398c5e0dcc48c88e30d32245402987f30f42240401e88d70072098201ec35b0bd100e648088e3009a23c402987f30f421fd43de89150c26023c48c8699007a00e448792c3122618ac32585bd237a23f201cc03d0726246447183ad0c4e0aa4480804d11e2014c3f987a10fea1ef43928915011e1a6440b839709e222dc47e83530bd2244c51c8e0b04be46f41aa835d06be065c15c85bd018200e492e85bf2049014e48c869928a623da026c901123223f448a8a5f11ed012642c8162807b0e4c01e404784b204da022c007147501060a785b28073012401c402f82e60182016c1950089005e00b8a5a805306dc9414025a2fa48d41ea802902ae4e140e183cb004a0832014c3cb07aa009400883db07ba2184014868701de079451080430057426471781871e4500a6008865b01ba04541b1865725320e0402d8453008500962ac80af01561984336866901ee15742308029005a0f7401280ef005611cc4d483db017100965348559015e02ac330866d0cd203dc09485350aba1184014802d0cea45f41ee8075067a00940f7802b1352271c04f8656805707044434025815619d4330866d0cd203dc03a833d14d204a42ac855d08c200940578535005200b491a917d07ba0104015861b005d010624880d701c2106c02389a92236123c020404788a60a7c38480410cfa183c08b90b6808305c404f829911b900be230802d22fa0f7424b8405028200ae03a80af00c50096057846107ba03a4959802500ea00bc4b88062804b02bc95980e922fa00ac91a80750dce034c33a861b0c2e122c4888041018e0094104833f0736018a020c675055201041da81e8808303a40ed813f246a0f7403a80d3281e00943eb800715b22aa4080820901ca090421a833f05ce0e6c140402f8cda03c4079402b8cda046200fc0ab032a156426c8a69078204f4364400ba56604d400583c68033034c00c925301a2007c0458558803f007c3c380aa803f006406992b307820f3c9298399003e067c959925301a600641e783c1028623f4188804b00a2013c534865700563cec0c08ce0805739b42e18ed4803f050c47e82c9003e0424027401f81320b1200cc00b24a64acc0698143005e04d447e80b501da09442ae8485025e0f7c0af8c1f03d64ffc10780fe8017494c1c480d300160064364801f005e03544c8805a803f1b241c480eb0b42016c176911c80330f2400580d325660e24017802b003e0062015c389127600ac06a402fa56625cc4b8855d01ea186c03240198016157406992b307120f1400580191286016c015c1cf1089006695989730032221c04c80a30ab1007e0f085588017034c1c492b31319001e003804124a64acc00592291545002e003804124a64acc011940f1545001e0238041009206bc0dd8165000e002c0028123003e4ca401780690a0e143c5fb80df012200aa017c165008201240038047035e06ec0058005003e048c5f290d301020c9c015c32300ad007e00f80691e5e05fc719401f9e7605fc71f400b800a011c0b280c50a3a010400f8105265200ac00580070552014c02a8059062200bc02681f31dca060c7f9404d805e010400f9329008e0594062851d020a00ac160827922760a02017c041003e4ca4188802f0a1e141c0238165018a1474082802b00160aa4029805500b202445b781f304fa0e6489d8abe805f011c0b280c50a3a010400f8105265200ac00582a900a6015402c80491ff607cc13e827902c100ae88b81df0d421c7c059401f808e01040d781bb02ca0314024802b160238cc0028123009a445c0ef85b101f21c7c017801f07da04cc02b404d8622002c0b282a900a6015402c8df503e609e489d8a628057001c024802b02fe3cba015c047008206bc0dd8165000e031402692092286021c00f802b027202140419123083616c41f68057000a048c099817f0b323d047958f11111e3b92015c04700820594062804d000e021c015810d084616c40bc401f8082092c0ac945f0056043421185b1003e0dc2026c0470082059400380c3018a141c098850f010e01340bd868a809b01040038047035e06ec0b280c3010e0b3c008804d00ad021e0bf8b3e80af0b041ef404d808204c40268089082e079c002404d810e088c8f3816d1545002e0238041035e06ec0b282c1000e030c024906117363c14034800b00ae141c28783df009a02448834057a65201360bf8e0c80170564345843f00a2261a003c041035e01247db80691f86011c0b282c11ee6030c154800b000e014c02c8057017e092c0ac80bb087a3f2c7d682e90e521ba43ab814b06a64b741fd83110b02013404d414b80a6015c17487290f5a01640a581770b9902fe02081af00923edc0348fc3008e05941608f73055206ec029805900ae3e0c0be80850106056c89191430b3a3f2c35280be82fb01040d780491f6e01a47e1804702ca0b04061805300b2015c0be414b80a6015c0a5417d9ee6) (ReplayFast.packedGroup 6 0xf1c005800f0ace261c1ed833d0cde051c02e8564802700e4007800524a2001c89d804f250e502c01192290026036c38983af079600ac2c484a700ae1562009c08f001e013ca058023245203bc89d800524a20f2c01c82a103ca010a002c00500b1004600280510031003e008800f0012005c303800707b60cf433a80130aaa0072009c55d000e00440078009002e0f6c19e866b0bc20f2c0098015011e007400f808300fa075c026887d004202640644021800e0b4c01b401f839a003c003800907b617844c3805f0ae20f2c010833923a6017200ec0790ac900460098017002a001c005800503ae006c00e85c9130e14d41ed83cb07aa072c0258011004a00fc2394017802e0f3c00b80010016001400980071546002c2e486070bfa18140b3809503920ee403540178002002c00285c90026001c1e3913b012a07241dc83c500d5004e04786070bfa1814003803b0066006400b89b5078e00044c38013134e157403b87550152011a00bc01901c61814303810704d600cc00181fb07b60f2c016833d03ea19d4272401581de4852003c00700160004003801502ba474c005810b24a600e41e584a7003e005c2b2401f8aba0052003c00707b6001c01e83c50241001e01e8007003a00540a183cb0092072c017815d003e009400285c9130e006c0ec808f062200c40398041007e064c4b68680807f0734389803f00ce2acc2918a0680833a8478d85c320f100c6003802f007a00142e48052805f0f54003402587aa006c53780050b92076400e808f0622065401280b702e20f2c024816b0aba48243168613005e046c325805521c100be3b381f9044601a414c81531e3600bc83c4025832600c200fc03d000e009400f403182d60f2c0244025803a0efc012401f807a0054003855d000a172400e83cb0092299c0cd806c800f00f400a8063000e44ec073809327c200cc0cd80ca800f00f400380651089001e002801f130e018c00a803d028601bc0c0818f1e223c6c0c083350062023c0038f3b1dca3c14295827d008101be01e806f18ca060c663406f807a01961e08120803f00f400285c9002a0ce42ac855d270a261c00b801f077229bc08189f5025a129434f816880c700f49c281c4807b000403781cd000a005400d85c9130e158400b85710043019403140158042016c343801b00e21584038805b00421a1c0028123007a0052038c05b00421a1c00e83cb0022072a00ac01500661e0202dc04f000200440e483c114990086010807100b50086010805b003601ec0028123007a0f5403a407b800a048c01e80798036158201ec15d0d6a00f202dc02103a2002a010c07924a600e401083cb00b501e60088079131a0a9407e4079803601bc0089329054a072a03ac2a319c6062479e4071931a00241e08011039101a614c89d680cf0e3c04e4027936a005c013405b80222322028c05b0071013e000800a806b1ad401a404b8016081c0024045802e157201fc03f1269005e00b805f000100fe1c789fc802f002c5fa805f095e261c29a8017011e014200bc4af00be261c03382df00d2039429a8b11000a0c4430980710c9618ac51c806d00960f140278231007e04b425283f308b6005c26384b7008a21049d94071895e017c4c3806705be01a429a80b51622118435a85bd00fe09740368111094a0fcc9108183104a27d450a812d0c4e1f3a034c00508c20ee41ef836f0c26066c0e486b3018644ec0f8811a80cf017c1e783c1000a071c99481d315460724142833e807f078c9c2803e80a7014c2a8405f80ae00142e4805f001b261c0e6806300ca00342b740658f461fb403884a480c7116c19b405780be015a030c3db03e9017e4c384af0796017600d86b50072016c00c805f07aa0f6c05083dd0c260184a07928300ba02648c5406189a2006c01c923507ba0f540d48061118e05541698229012d018601c805b021e000c1508713016e149c109405f8036218202dc3cb1322065402cc00f0015015e2b3800a80ab17542e98088809b013437640538cd202e400c404d8246080432f83f502a20ffc08940498016430400f804d0d6a256400c80ab0246074c33480f700320f6c03340258066299a005c00b0ab20124012925300720f349598148809b156486040358ab600d2024c00b007200942ac89de8017009435a80390092007c20383c1001501265fa80250116006401c805f01b2013201dc08f072e001401c8033001e049c08f92b3023900ce1cc8395003100b600181d903ae185404780190732038c19e81fb0cea0c240168973143e06fc22181a307dd00b600c83990006023c30a921300f2006c29a801d00da43640ca867b0ede261c14180cf030e0122001c019011e0e6430a921304f200e48be9235044e00b401d8893272e070c0f680a105260cf409f88a50cde014c1e58043094e06a452886030fa2039421a856704820bac8d184eb0e5200cc00186f31b5e033409540538c6602f201dc02d0032023c1cc8615242648d4113868112e218140d08037877a010c565812c805b00640478399246a45f401c812301a60574929868723a61f0450f820506520f2c02185db14a206e42b3401f8d92071c01c4019800a00e402a8019001e014c02b401980aa007c1e380090032015400f83c7000a013401c401fa20e015401680050072006401b814c8033)) (q (ReplayFast.packedGroup 3 0x2400080050c2a003c003862d020e00cc8c38681003204ec053845f00c1002635b80190cde0004002800700660862000c005001e0024000800b000e016c2ad80330d02012c9f083c503910026002805b000e00cc0138558800b00241ea80048013004c89d80050012086c0054013800e00045514005800a003c9288013002a003600d800c802b001c4da83c70b121bc402285588027001c00983c70796004c0058005003a005c30880a5002900760098039001e00149288007083200ac0a280da802f001c00983c7000a48d41ed86ec802b023c00383c70016003c9288015006a0384316862b005228e40104015800e) (ReplayFast.packedGroup 0 0x20044002800700020e5c0068002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28802 : (runProg 6 (evenMask 217) (s28802,get4 s28802 0) p28802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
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
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h46 h47 h56 h62 h64 h77 h78 h91 h96 h103 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s28802 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4060,Z7568,(R u1 Z4 1)⟩,⟨Z903,(R (R Z5544 u106 106) u112 112),Z903,Z903⟩,⟨(R Z1760 u106 106),(R Z6696 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2748 117),Z7107,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4666 u62 62) u112 112) u126 126),(R Z7701 u46 46),(R u68 Z170 68)⟩,⟨Z1093,(R (R (R Z5841 u62 62) u112 112) u126 126),Z1093,Z1093⟩,⟨Z1961,Z6794,Z1961,Z1961⟩,⟨(R u57 Z2954 57),(R Z7223 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5019 u62 62) u106 106) u126 126),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),(R Z6160 u47 47),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2225,(R Z6901 u77 77),Z2225,Z2225⟩,⟨Z3452,(R Z7338 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z654 14),(R Z5268 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1496 u77 77),(R Z6438 u47 47),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2576,Z6996,Z2576,Z2576⟩,⟨Z3708,(R Z7440 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4167,(R Z7602 u47 47),(R u65 Z27 65)⟩,⟨Z942,(R (R (R Z5670 u62 62) u106 106) u126 126),Z942,Z942⟩,⟨(R Z1816 u103 103),Z6733,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2818 53),Z7132,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z236 14),(R Z4708 u127 127),Z7743,(R u14 Z236 14)⟩,⟨Z1125,(R Z5966 u77 77),Z1125,Z1125⟩,⟨Z1981,(R Z6815 u47 47),Z1981,Z1981⟩,⟨(R u121 Z3039 121),(R Z7254 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R (R Z5071 u62 62) u126 126),Z493,Z493⟩,⟨Z1316,(R Z6222 u47 47),Z1316,Z1316⟩,⟨Z2245,(R Z6920 u77 77),Z2245,Z2245⟩,⟨Z3530,(R Z7365 u77 77),Z3530,Z3530⟩⟩,⟨⟨Z713,(R (R Z5311 u124 124) u127 127),Z713,Z713⟩,⟨Z1565,Z6498,Z1565,Z1565⟩,⟨Z2634,(R (R Z7031 u46 46) u47 47),Z2634,Z2634⟩,⟨Z3756,(R Z7458 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4361 u62 62) u91 91) u126 126),Z7643,Z88⟩,⟨(R u4 Z987 4),(R (R (R (R Z5750 u62 62) u103 103) u124 124) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6751,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2901 120),(R (R Z7167 u46 46) u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z306,(R Z4926 u103 103),(R (R Z7791 u46 46) u47 47),Z306⟩,⟨Z1161,Z6022,Z1161,Z1161⟩,⟨(R u120 Z2072 120),Z6842,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3237 u47 47),(R (R Z7287 u46 46) u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5170 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,(R Z6286 u77 77),Z1339,Z1339⟩,⟨Z2295,Z6937,Z2295,Z2295⟩,⟨Z3586,(R (R Z7395 u47 47) u77 77),Z3586,Z3586⟩⟩,⟨⟨Z751,(R (R (R Z5401 u62 62) u112 112) u126 126),Z751,Z751⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6574,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2669,(R Z7060 u77 77),Z2669,Z2669⟩,⟨Z3799,(R Z7479 u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4545 u62 62) u103 103) u126 126),(R Z7670 u47 47),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z5788 u62 62) u106 106) u126 126) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),(R Z6774 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2933 121),Z7191,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4963 u91 91) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1185,Z6094,Z1185,Z1185⟩,⟨(R Z2158 u46 46),(R Z6875 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3386,(R Z7315 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5212 u91 91) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1409,Z6358,Z1409,Z1409⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6968 u47 47),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3645,Z7421,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6638 u46 46),Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z7078 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3861,Z7510,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4076,Z7578,(R u1 Z10 1)⟩,⟨Z913,(R (R Z5564 u62 62) u126 126),Z913,Z913⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z7113,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4672 u112 112) u127 127),(R Z7720 u47 47),(R u68 Z174 68)⟩,⟨Z1107,(R (R (R (R Z5852 u62 62) u112 112) u126 126) u127 127),Z1107,Z1107⟩,⟨Z1966,Z6798,Z1966,Z1966⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7229,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5040 u62 62) u112 112) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z6178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z6905,Z2232,Z2232⟩,⟨Z3471,(R Z7344 u77 77),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z660 14),(R Z5282 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1500,Z6456,Z1500,Z1500⟩,⟨Z2585,Z7003,Z2585,Z2585⟩,⟨Z3725,Z7445,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4243 u124 124),(R Z7620 u47 47),(R u65 Z31 65)⟩,⟨Z966,(R (R Z5700 u62 62) u126 126),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6737,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2822 53),Z7137,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z270,(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z7755 u46 46),Z270⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z6823,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3074 u64 64),(R Z7261 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z515,(R (R (R Z5100 u62 62) u91 91) u126 126),Z515,Z515⟩,⟨Z1322,(R Z6238 u77 77),Z1322,Z1322⟩,⟨Z2258,(R Z6924 u77 77),Z2258,Z2258⟩,⟨Z3547,(R (R Z7373 u46 46) u77 77),Z3547,Z3547⟩⟩,⟨⟨Z722,(R (R (R Z5325 u62 62) u91 91) u126 126),Z722,Z722⟩,⟨Z1569,(R Z6518 u46 46),Z1569,Z1569⟩,⟨Z2647,Z7040,Z2647,Z2647⟩,⟨Z3761,Z7463,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4368 u91 91) u127 127),Z7647,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5755 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z6759,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z7176 u77 77),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4934 u124 124),Z7801,(R Z329 u103 103)⟩,⟨Z1167,Z6046,Z1167,Z1167⟩,⟨(R u57 Z2089 57),Z6846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,(R Z7296 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5185 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1347,Z6306,Z1347,Z1347⟩,⟨(R Z2320 u46 46),Z6941,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3595,Z7401,Z3595,Z3595⟩⟩,⟨⟨(R Z755 u77 77),(R Z5411 u127 127),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6585 u46 46),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2680,(R (R Z7064 u46 46) u77 77),Z2680,Z2680⟩,⟨Z3806,(R Z7484 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4551 u103 103) u127 127),(R Z7678 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5804 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨(R u121 Z2937 121),Z7195,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4968 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6114,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2162 u46 46),Z6886,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3415,(R Z7321 u77 77),Z3415,Z3415⟩⟩,⟨⟨Z595,(R (R Z5219 u91 91) u124 124),Z595,Z595⟩,⟨(R Z1419 u32 32),Z6378,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6975,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3671,Z7426,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),Z7084,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3868,Z7517,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4095 u112 112),Z7586,(R u1 Z15 1)⟩,⟨Z917,(R Z5576 u127 127),Z917,Z917⟩,⟨Z1789,Z6722,Z1789,Z1789⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7119,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4685 u62 62) u126 126),(R Z7730 u47 47),(R u1 Z186 1)⟩,⟨Z1114,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1114,Z1114⟩,⟨Z1970,(R Z6803 u47 47),Z1970,Z1970⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z440,(R Z5046 u127 127),Z440,Z440⟩,⟨Z1288,Z6194,Z1288,Z1288⟩,⟨Z2236,Z6909,Z2236,Z2236⟩,⟨Z3493,(R (R Z7350 u47 47) u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u14 Z669 14),(R Z5293 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1517 14),Z6470,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2602,Z7009,Z2602,Z2602⟩,⟨Z3730,(R Z7449 u46 46),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4252 u127 127),(R Z7630 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R (R Z5716 u103 103) u106 106) u127 127),Z970,Z970⟩,⟨(R u4 Z1833 4),Z6742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z7145,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4906 u91 91),(R (R Z7763 u46 46) u47 47),(R Z279 u78 78)⟩,⟨Z1146,Z5998,Z1146,Z1146⟩,⟨Z2031,Z6829,Z2031,Z2031⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7272,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z526,(R Z5114 u127 127),Z526,Z526⟩,⟨Z1329,(R Z6258 u77 77),Z1329,Z1329⟩,⟨Z2266,(R (R Z6928 u46 46) u77 77),Z2266,Z2266⟩,⟨Z3564,(R Z7383 u77 77),Z3564,Z3564⟩⟩,⟨⟨Z737,(R (R Z5361 u62 62) u126 126),Z737,Z737⟩,⟨Z1573,Z6538,Z1573,Z1573⟩,⟨Z2659,Z7048,Z2659,Z2659⟩,⟨Z3778,Z7468,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4416 u62 62) u126 126),Z7652,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5760 u106 106) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,(R Z6765 u77 77),Z1865,Z1865⟩,⟨(R u57 Z2921 57),(R Z7180 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R Z4941 u103 103),Z7810,Z334⟩,⟨Z1175,Z6062,Z1175,Z1175⟩,⟨(R u121 Z2121 121),Z6856,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,(R Z7300 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5192 u62 62) u126 126) u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,Z6322,Z1364,Z1364⟩,⟨(R Z2344 u77 77),Z6950,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3620,(R Z7408 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5420 u91 91) u103 103),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 Z1646 96),Z6594,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u120 Z2693 120),Z7069,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3835,Z7492,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4564 u106 106) u112 112),Z7688,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R (R Z5815 u124 124) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),Z6783,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7199 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5000 u62 62) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6130,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2212 u47 47),Z6890,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3424,(R Z7327 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z603 14),(R Z5228 u112 112),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6394,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6979 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3684,(R Z7430 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z882,(R (R (R Z5497 u62 62) u91 91) u126 126),Z882,Z882⟩,⟨Z1712,(R Z6674 u46 46),Z1712,Z1712⟩,⟨(R u117 Z2739 117),Z7089,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3882,Z7526,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4115 u62 62) u126 126),(R Z7593 u46 46),(R u65 Z22 65)⟩,⟨Z935,(R (R (R Z5586 u62 62) u126 126) u127 127),Z935,Z935⟩,⟨Z1805,Z6726,Z1805,Z1805⟩,⟨(R u117 Z2786 117),(R Z7125 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4701 u62 62) u126 126),(R Z7737 u46 46),(R u65 Z213 65)⟩,⟨Z1121,(R (R (R (R Z5872 u62 62) u124 124) u126 126) u127 127),Z1121,Z1121⟩,⟨Z1974,Z6809,Z1974,Z1974⟩,⟨(R u57 Z3012 57),Z7248,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5056 u62 62) u126 126) u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1305,Z6210,Z1305,Z1305⟩,⟨Z2240,(R Z6913 u46 46),Z2240,Z2240⟩,⟨Z3501,(R (R Z7358 u46 46) u77 77),Z3501,Z3501⟩⟩,⟨⟨Z707,(R Z5302 u127 127),Z707,Z707⟩,⟨(R u96 Z1537 96),(R Z6482 u47 47),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2610,(R Z7023 u46 46),Z2610,Z2610⟩,⟨Z3737,Z7454,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4309 u127 127),Z7636,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5740 u103 103) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6746,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2897 120),(R Z7160 u47 47),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z301,(R Z4920 u127 127),(R Z7783 u46 46),Z301⟩,⟨Z1155,(R Z6014 u46 46),Z1155,Z1155⟩,⟨Z2039,Z6834,Z2039,Z2039⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7279 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5154 u106 106) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1335,(R Z6274 u77 77),Z1335,Z1335⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6933,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3581,(R (R Z7388 u46 46) u77 77),Z3581,Z3581⟩⟩,⟨⟨Z741,(R (R (R Z5380 u62 62) u106 106) u126 126),Z741,Z741⟩,⟨(R u96 Z1587 96),(R Z6554 u46 46),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2663,(R Z7056 u77 77),Z2663,Z2663⟩,⟨Z3786,Z7472,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4506 u62 62) u126 126),(R Z7656 u46 46),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1883 53),(R Z6769 u77 77),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2929 57),(R (R Z7184 u46 46) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4951 u127 127),(R Z7834 u47 47),(R u4 Z341 4)⟩,⟨Z1179,Z6082,Z1179,Z1179⟩,⟨(R u121 Z2128 121),Z6869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R (R Z7304 u47 47) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z580 68),(R Z5207 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1397,(R Z6336 u46 46),Z1397,Z1397⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z6964,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3637,Z7414,Z3637,Z3637⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5430 u91 91) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6614 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u120 Z2705 120),Z7073,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3854,Z7506,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4609 u124 124),(R Z7694 u47 47),(R u68 Z166 68)⟩,⟨Z1076,(R (R Z5826 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1954,Z6788,Z1954,Z1954⟩,⟨Z2946,(R Z7212 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z387,(R (R Z5011 u103 103) u127 127),Z387,Z387⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6142,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2221,Z6894,Z2221,Z2221⟩,⟨Z3430,(R Z7332 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5261 u103 103) u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1470,Z6414,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6988 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3691,Z7435,Z3691,Z3691⟩⟩,⟨⟨Z895,(R (R (R (R Z5508 u62 62) u91 91) u126 126) u127 127),Z895,Z895⟩,⟨Z1735,Z6682,Z1735,Z1735⟩,⟨(R u117 Z2743 117),Z7096,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3886,(R Z7542 u46 46),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4061 u91 91),(R Z7574 u46 46),(R u1 Z5 1)⟩,⟨Z905,(R (R (R Z5549 u62 62) u106 106) u126 126),Z905,Z905⟩,⟨Z1761,Z6713,Z1761,Z1761⟩,⟨(R u117 Z2749 117),Z7108,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4667 u62 62) u112 112) u126 126),(R Z7708 u46 46),(R u68 Z171 68)⟩,⟨Z1098,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1098,Z1098⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R Z7224 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5020 u106 106) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),Z6162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,Z6902,Z2226,Z2226⟩,⟨Z3462,(R (R Z7339 u46 46) u77 77),Z3462,Z3462⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z5274 u106 106) u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1497 u77 77),Z6442,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2581,(R Z6997 u46 46),Z2581,Z2581⟩,⟨Z3710,(R Z7441 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u62 62) u126 126),(R Z7615 u47 47),(R u65 Z28 65)⟩,⟨Z950,(R Z5677 u124 124),Z950,Z950⟩,⟨(R Z1817 u103 103),Z6734,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7133 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4721 u62 62) u124 124) u126 126),(R Z7745 u47 47),(R u14 Z248 14)⟩,⟨Z1126,Z5970,Z1126,Z1126⟩,⟨Z1984,Z6818,Z1984,Z1984⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7255,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z499,(R Z5072 u127 127),Z499,Z499⟩,⟨Z1317,(R Z6224 u47 47),Z1317,Z1317⟩,⟨Z2248,(R Z6921 u77 77),Z2248,Z2248⟩,⟨Z3533,(R (R Z7366 u46 46) u77 77),Z3533,Z3533⟩⟩,⟨⟨Z716,(R (R (R Z5312 u62 62) u126 126) u127 127),Z716,Z716⟩,⟨Z1566,Z6502,Z1566,Z1566⟩,⟨Z2635,(R Z7034 u47 47),Z2635,Z2635⟩,⟨Z3758,Z7459,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4362 u62 62) u91 91) u126 126),Z7644,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z6752,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7168 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z315,(R Z4927 u106 106),Z7797,Z315⟩,⟨Z1163,Z6034,Z1163,Z1163⟩,⟨(R (R Z2078 u103 103) u112 112),Z6843,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3317,(R Z7290 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5176 u62 62) u112 112) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,Z6294,Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u47 47),Z6938,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3589,Z7398,Z3589,Z3589⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z5406 u62 62) u126 126),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u96 Z1638 96),Z6578,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2670,(R Z7061 u77 77),Z2670,Z2670⟩,⟨Z3800,(R Z7480 u47 47),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4546 u62 62) u103 103) u126 126),(R Z7674 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R Z5793 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R (R Z6775 u46 46) u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2934 121),Z7192,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4964 u62 62) u91 91) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z6102,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2159 u46 46),(R (R Z6878 u46 46) u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3390,(R (R Z7316 u46 46) u77 77),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z589 68),(R Z5213 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1410,Z6362,Z1410,Z1410⟩,⟨(R (R Z2450 u112 112) u127 127),Z6971,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3647,Z7423,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6642 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R Z7079 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3862,Z7512,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4079 u103 103),Z7579,(R u1 Z11 1)⟩,⟨Z914,(R (R (R Z5570 u62 62) u112 112) u126 126),Z914,Z914⟩,⟨Z1782,Z6718,Z1782,Z1782⟩,⟨(R u53 Z2759 53),(R Z7114 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,Z4674,(R Z7723 u46 46),Z175⟩,⟨Z1108,(R Z5854 u124 124),Z1108,Z1108⟩,⟨Z1967,Z6800,Z1967,Z1967⟩,⟨Z2999,Z7232,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5041 u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z6182,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨Z3472,(R Z7347 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z663 14),(R Z5289 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1505,Z6458,Z1505,Z1505⟩,⟨Z2599,Z7004,Z2599,Z2599⟩,⟨Z3726,Z7446,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4245 u62 62) u126 126),(R Z7623 u46 46),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5705 u62 62) u124 124) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z6738,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7139,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4727 u124 124) u127 127),(R Z7756 u47 47),(R Z275 u78 78)⟩,⟨Z1134,Z5986,Z1134,Z1134⟩,⟨(R Z2002 u47 47),Z6824,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z3075 u64 64),(R Z7262 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z517,(R (R Z5101 u91 91) u127 127),Z517,Z517⟩,⟨Z1325,(R Z6246 u77 77),Z1325,Z1325⟩,⟨Z2259,(R Z6925 u77 77),Z2259,Z2259⟩,⟨Z3548,(R (R Z7374 u47 47) u77 77),Z3548,Z3548⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z5326 u91 91) u127 127),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1570,(R Z6520 u46 46),Z1570,Z1570⟩,⟨Z2648,Z7042,Z2648,Z2648⟩,⟨Z3762,(R Z7464 u46 46),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4379 u103 103),(R Z7648 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5756 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),(R Z6760 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2908 120),(R Z7177 u77 77),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4935 u62 62) u126 126),Z7803,(R Z330 u103 103)⟩,⟨Z1169,Z6050,Z1169,Z1169⟩,⟨(R u57 Z2095 57),Z6850,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7297 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z560 4),(R Z5186 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1349,Z6310,Z1349,Z1349⟩,⟨Z2322,(R Z6942 u46 46),Z2322,Z2322⟩,⟨Z3596,Z7402,Z3596,Z3596⟩⟩,⟨⟨(R Z757 u77 77),(R (R (R Z5415 u62 62) u124 124) u126 126),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6586 u46 46),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2681,(R (R Z7065 u47 47) u77 77),Z2681,Z2681⟩,⟨Z3823,(R Z7486 u47 47),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4552 u103 103) u127 127),(R Z7679 u47 47),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z5805 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,Z6780,Z1931,Z1931⟩,⟨(R u121 Z2938 121),Z7196,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4972 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6118,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2189,Z6887,Z2189,Z2189⟩,⟨Z3417,(R Z7322 u77 77),Z3417,Z3417⟩⟩,⟨⟨(R u14 Z600 14),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u14 Z600 14),(R u14 Z600 14)⟩,⟨(R Z1420 u32 32),Z6382,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,Z6976,Z2472,Z2472⟩,⟨Z3674,Z7427,Z3674,Z3674⟩⟩,⟨⟨Z864,(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z6658 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z7085,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3875,(R Z7518 u46 46),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,Z7588,(R u1 Z17 1)⟩,⟨Z922,(R (R Z5579 u62 62) u126 126),Z922,Z922⟩,⟨Z1790,Z6723,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7122,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4686 u62 62) u126 126),Z7734,(R u65 Z202 65)⟩,⟨Z1116,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1116,Z1116⟩,⟨Z1971,Z6806,Z1971,Z1971⟩,⟨(R u57 Z3003 57),Z7242,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z5049 u62 62) u126 126),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1299,Z6198,Z1299,Z1299⟩,⟨Z2237,Z6910,Z2237,Z2237⟩,⟨Z3495,(R Z7353 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R (R Z5296 u62 62) u112 112) u126 126),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u96 Z1527 96),Z6474,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2607,Z7017,Z2607,Z2607⟩,⟨Z3732,(R Z7450 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4286 u112 112),Z7633,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6743,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z7155 u47 47),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R Z280 u78 78),Z4907,(R Z7766 u47 47),(R Z280 u78 78)⟩,⟨Z1151,Z6002,Z1151,Z1151⟩,⟨Z2032,Z6830,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7273,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z532,(R (R Z5136 u62 62) u126 126),Z532,Z532⟩,⟨Z1330,(R Z6262 u77 77),Z1330,Z1330⟩,⟨Z2267,(R (R Z6929 u47 47) u77 77),Z2267,Z2267⟩,⟨Z3566,(R (R Z7384 u46 46) u77 77),Z3566,Z3566⟩⟩,⟨⟨Z738,(R (R (R Z5371 u62 62) u103 103) u126 126),Z738,Z738⟩,⟨(R Z1576 u32 32),Z6542,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2660,(R Z7049 u46 46),Z2660,Z2660⟩,⟨Z3780,Z7469,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4472 u103 103),Z7653,(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R Z6766 u77 77),Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z7181 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4942 u106 106),(R Z7824 u47 47),(R u4 Z335 4)⟩,⟨Z1176,Z6070,Z1176,Z1176⟩,⟨(R u121 Z2123 121),Z6858,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7301 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z566 4),(R Z5193 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z6326,Z1367,Z1367⟩,⟨(R Z2345 u77 77),Z6952,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3632,Z7411,Z3632,Z3632⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z5424 u91 91) u112 112),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6602,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u120 Z2698 120),Z7070,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3837,Z7499,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4581 u62 62) u106 106) u126 126),Z7691,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5816 u62 62) u126 126) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z6784,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2943 121),Z7204,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z5001 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),Z6134,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z6891,Z2216,Z2216⟩,⟨Z3425,(R (R Z7328 u46 46) u77 77),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z605 14),(R Z5232 u124 124),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1447,Z6402,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3686,(R Z7431 u47 47),Z3686,Z3686⟩⟩,⟨⟨Z885,(R (R (R Z5501 u62 62) u91 91) u126 126),Z885,Z885⟩,⟨Z1726,(R Z6676 u46 46),Z1726,Z1726⟩,⟨(R u117 Z2740 117),(R Z7091 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3883,(R Z7528 u47 47),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4116 u62 62) u126 126),Z7599,(R u65 Z24 65)⟩,⟨Z938,(R (R (R Z5661 u62 62) u103 103) u126 126),Z938,Z938⟩,⟨(R Z1813 u103 103),(R Z6727 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2789 117),Z7126,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4702 u62 62) u126 126),(R Z7738 u47 47),(R u65 Z214 65)⟩,⟨Z1122,Z5954,Z1122,Z1122⟩,⟨Z1975,Z6810,Z1975,Z1975⟩,⟨(R u57 Z3013 57),Z7251,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5058 u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,Z6214,Z1310,Z1310⟩,⟨Z2241,(R Z6914 u47 47),Z2241,Z2241⟩,⟨Z3503,(R (R Z7359 u47 47) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z708,(R (R Z5305 u62 62) u126 126),Z708,Z708⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6484 u47 47),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2611,(R Z7024 u47 47),Z2611,Z2611⟩,⟨Z3738,Z7455,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4321 u91 91),Z7637,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1839,(R Z6748 u77 77),Z1839,Z1839⟩,⟨(R u120 Z2898 120),Z7161,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z302,Z4921,(R Z7784 u47 47),Z302⟩,⟨Z1156,(R Z6016 u46 46),Z1156,Z1156⟩,⟨(R Z2053 u56 56),(R Z6835 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3233 u64 64),(R Z7280 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5155 u62 62) u106 106) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1336,(R (R Z6278 u46 46) u77 77),Z1336,Z1336⟩,⟨(R (R Z2292 u106 106) u124 124),Z6934,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3582,(R (R Z7389 u47 47) u77 77),Z3582,Z3582⟩⟩,⟨⟨Z748,(R (R Z5388 u62 62) u126 126),Z748,Z748⟩,⟨Z1593,(R Z6556 u46 46),Z1593,Z1593⟩,⟨Z2665,(R Z7057 u77 77),Z2665,Z2665⟩,⟨Z3787,Z7474,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4507 u62 62) u126 126),(R Z7657 u47 47),(R u4 Z149 4)⟩,⟨Z1018,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1018,Z1018⟩,⟨(R u53 Z1885 53),(R Z6770 u77 77),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2930 121),(R (R Z7185 u47 47) u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4952 u91 91),Z7835,(R u4 Z345 4)⟩,⟨Z1180,(R Z6086 u46 46),Z1180,Z1180⟩,⟨Z2140,(R Z6870 u46 46),Z2140,Z2140⟩,⟨Z3373,(R Z7305 u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z581 68),(R Z5208 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1398,(R Z6340 u47 47),Z1398,Z1398⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6965,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3641,Z7418,Z3641,Z3641⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5452 u62 62) u91 91) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6618 u47 47),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2716 u124 124),Z7074,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3858,Z7507,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4616 u62 62) u126 126),Z7695,(R u68 Z167 68)⟩,⟨Z1087,(R (R Z5830 u62 62) u126 126),Z1087,Z1087⟩,⟨Z1955,(R Z6789 u46 46),Z1955,Z1955⟩,⟨(R u57 Z2948 57),Z7217,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5012 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z6146,Z1235,Z1235⟩,⟨Z2222,Z6896,Z2222,Z2222⟩,⟨Z3443,(R Z7333 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z619,(R (R Z5265 u103 103) u124 124),Z619,Z619⟩,⟨Z1471,Z6418,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6989 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3696,Z7437,Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R Z5530 u62 62) u126 126),Z897,Z897⟩,⟨Z1736,(R (R Z6690 u46 46) u47 47),Z1736,Z1736⟩,⟨(R u117 Z2744 117),Z7097,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨(R Z3931 u103 103),(R Z7549 u47 47),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4064 u91 91),(R Z7575 u47 47),(R u1 Z7 1)⟩,⟨Z908,(R Z5556 u124 124),Z908,Z908⟩,⟨(R Z1762 u106 106),Z6714,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2750 117),Z7109,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4668 u62 62) u112 112) u126 126),(R Z7714 u46 46),(R u68 Z172 68)⟩,⟨Z1101,(R (R (R (R Z5850 u62 62) u112 112) u124 124) u126 126),Z1101,Z1101⟩,⟨Z1964,Z6796,Z1964,Z1964⟩,⟨(R u57 Z2956 57),Z7227,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5026 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z6170 u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6903,Z2228,Z2228⟩,⟨Z3465,(R (R Z7340 u47 47) u77 77),Z3465,Z3465⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1498 u77 77),Z6450,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2582,(R Z6998 u47 47),Z2582,Z2582⟩,⟨Z3713,Z7442,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4183 u62 62) u126 126),Z7618,(R u65 Z29 65)⟩,⟨Z956,(R (R (R Z5691 u62 62) u112 112) u126 126),Z956,Z956⟩,⟨Z1818,Z6735,Z1818,Z1818⟩,⟨(R u53 Z2820 53),(R Z7134 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z251,(R (R (R Z4722 u62 62) u124 124) u126 126),Z7746,Z251⟩,⟨Z1127,Z5974,Z1127,Z1127⟩,⟨Z1990,Z6819,Z1990,Z1990⟩,⟨Z3072,Z7259,Z3072,Z3072⟩⟩,⟨⟨Z512,(R (R Z5086 u62 62) u126 126),Z512,Z512⟩,⟨Z1319,Z6226,Z1319,Z1319⟩,⟨Z2253,(R Z6922 u77 77),Z2253,Z2253⟩,⟨Z3540,(R (R Z7367 u47 47) u77 77),Z3540,Z3540⟩⟩,⟨⟨Z717,(R Z5313 u91 91),Z717,Z717⟩,⟨Z1567,Z6510,Z1567,Z1567⟩,⟨Z2639,(R Z7037 u77 77),Z2639,Z2639⟩,⟨Z3759,Z7461,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4363 u62 62) u91 91) u126 126),Z7645,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5752 u62 62) u103 103) u126 126) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6754,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7173 u77 77),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z321,Z4929,Z7798,Z321⟩,⟨Z1165,(R Z6038 u77 77),Z1165,Z1165⟩,⟨Z2083,(R Z6844 u46 46),Z2083,Z2083⟩,⟨Z3319,(R Z7294 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5181 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1344,Z6298,Z1344,Z1344⟩,⟨(R (R Z2318 u46 46) u47 47),Z6939,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3591,Z7399,Z3591,Z3591⟩⟩,⟨⟨(R Z753 u77 77),(R Z5407 u127 127),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6581,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2674,(R Z7062 u77 77),Z2674,Z2674⟩,⟨Z3801,Z7481,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4547 u62 62) u103 103) u126 126),(R Z7675 u47 47),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R Z5796 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R (R Z6776 u47 47) u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2935 121),Z7193,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4965 u91 91) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z6106 u77 77),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2160,Z6884,Z2160,Z2160⟩,⟨Z3412,(R (R Z7317 u47 47) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z590 68),(R Z5214 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1415 u32 32),Z6366,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6972,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3651,Z7424,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5478 u91 91) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R Z6644 u47 47),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2731 53),Z7080,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3863,Z7513,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4080 u103 103),Z7582,(R u1 Z12 1)⟩,⟨Z915,(R (R Z5571 u112 112) u127 127),Z915,Z915⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R Z7115 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4676,(R Z7724 u47 47),(R u1 Z176 1)⟩,⟨Z1110,(R (R Z5855 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1968,Z6801,Z1968,Z1968⟩,⟨(R u57 Z3000 57),(R Z7235 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z6186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,Z6907,Z2234,Z2234⟩,⟨Z3489,(R Z7348 u77 77),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5290 u62 62) u126 126),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u14 Z1506 14),Z6462,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2600,(R Z7005 u46 46),Z2600,Z2600⟩,⟨Z3727,Z7447,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4246 u62 62) u126 126),(R Z7624 u47 47),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5707 u62 62) u126 126) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),Z6739,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7140,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4730 u62 62) u126 126) u127 127),(R Z7759 u46 46),(R Z276 u78 78)⟩,⟨Z1135,Z5990,Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R Z6825 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z3078 u64 64),Z7265,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z518,Z5107,Z518,Z518⟩,⟨Z1326,(R Z6250 u77 77),Z1326,Z1326⟩,⟨Z2261,(R Z6926 u77 77),Z2261,Z2261⟩,⟨Z3550,(R (R Z7379 u46 46) u77 77),Z3550,Z3550⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z5338 u62 62) u126 126),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1571,Z6526,Z1571,Z1571⟩,⟨Z2649,Z7043,Z2649,Z2649⟩,⟨Z3763,(R Z7465 u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4411 u124 124),(R Z7649 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z6761 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2917 57),(R Z7178 u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4936 u127 127),(R Z7804 u46 46),(R Z332 u103 103)⟩,⟨Z1172,Z6054,Z1172,Z1172⟩,⟨(R u57 Z2100 57),Z6851,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,(R Z7298 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z6314,Z1358,Z1358⟩,⟨Z2323,(R Z6943 u47 47),Z2323,Z2323⟩,⟨Z3611,Z7406,Z3611,Z3611⟩⟩,⟨⟨Z758,(R (R Z5416 u124 124) u127 127),Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z6588 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2691 u56 56),(R Z7066 u77 77),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3830,Z7490,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4561 u106 106) u112 112),(R (R Z7682 u46 46) u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R (R Z5809 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z6781,Z1937,Z1937⟩,⟨(R u121 Z2940 121),Z7197,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4977 u62 62) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),Z6122,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z6888,Z2198,Z2198⟩,⟨Z3420,(R Z7323 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u14 Z601 14),(R (R Z5221 u91 91) u127 127),(R u14 Z601 14),(R u14 Z601 14)⟩,⟨(R u96 Z1431 96),(R Z6386 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6977,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3675,Z7428,Z3675,Z3675⟩⟩,⟨⟨Z869,(R (R (R Z5493 u91 91) u112 112) u127 127),Z869,Z869⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),Z7086,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3880,Z7520,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4109 u124 124),Z7591,(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z5584 u62 62) u124 124) u126 126),Z926,Z926⟩,⟨Z1793,Z6724,Z1793,Z1793⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7123,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4687 u62 62) u126 126),Z7735,(R u65 Z207 65)⟩,⟨Z1119,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1119,Z1119⟩,⟨Z1972,Z6807,Z1972,Z1972⟩,⟨(R u57 Z3010 57),(R Z7244 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z464,(R (R (R Z5054 u62 62) u124 124) u126 126),Z464,Z464⟩,⟨Z1300,Z6202,Z1300,Z1300⟩,⟨Z2238,Z6911,Z2238,Z2238⟩,⟨Z3498,(R Z7356 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z705,(R (R Z5297 u112 112) u127 127),Z705,Z705⟩,⟨(R u96 Z1528 96),(R Z6478 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2608,(R Z7018 u46 46),Z2608,Z2608⟩,⟨Z3733,Z7451,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4306 u62 62) u126 126),Z7634,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z6744 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z7158,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z281,(R Z4918 u124 124),(R Z7778 u46 46),Z281⟩,⟨Z1153,Z6006,Z1153,Z1153⟩,⟨Z2034,Z6831,Z2034,Z2034⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7274 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5146 u62 62) u103 103) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1331,(R Z6266 u77 77),Z1331,Z1331⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6930 u77 77),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3575,(R (R Z7385 u47 47) u77 77),Z3575,Z3575⟩⟩,⟨⟨Z739,(R (R Z5372 u103 103) u127 127),Z739,Z739⟩,⟨(R u96 Z1581 96),Z6546,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,(R Z7053 u77 77),Z2661,Z2661⟩,⟨Z3782,(R Z7470 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4491,Z7654,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5772 u62 62) u106 106) u112 112) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z6767 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),(R Z7182 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4949 u124 124),Z7825,(R u4 Z339 4)⟩,⟨Z1177,Z6074,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7302 u77 77),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z574 68),Z5194,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z6330,Z1394,Z1394⟩,⟨(R Z2346 u77 77),Z6960,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5428 u91 91) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6606,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u120 Z2699 120),Z7071,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3840,Z7501,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4582 u62 62) u106 106) u126 126),Z7692,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5821 u62 62) u112 112) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,Z6786,Z1951,Z1951⟩,⟨(R u121 Z2944 121),Z7206,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5002 u103 103) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6138,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨Z3427,(R (R Z7329 u47 47) u77 77),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5233 u62 62) u126 126),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1450,Z6406,Z1450,Z1450⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6983,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3689,Z7432,Z3689,Z3689⟩⟩,⟨⟨Z887,(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),Z887,Z887⟩,⟨Z1729,(R Z6678 u47 47),Z1729,Z1729⟩,⟨(R u117 Z2741 117),(R Z7092 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3884,Z7529,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4120 u127 127),Z7600,(R u65 Z25 65)⟩,⟨Z940,(R Z5663 u106 106),Z940,Z940⟩,⟨(R Z1814 u103 103),(R Z6728 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2806,Z7128,Z2806,Z2806⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4703 u62 62) u126 126),Z7739,(R Z225 u77 77)⟩,⟨Z1123,Z5958,Z1123,Z1123⟩,⟨Z1976,Z6813,Z1976,Z1976⟩,⟨(R u57 Z3014 57),Z7252,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5059,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R Z6218 u46 46),Z1311,Z1311⟩,⟨Z2242,(R Z6917 u77 77),Z2242,Z2242⟩,⟨Z3505,(R Z7360 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z710,(R Z5306 u127 127),Z710,Z710⟩,⟨Z1553,Z6486,Z1553,Z1553⟩,⟨Z2613,(R Z7027 u46 46),Z2613,Z2613⟩,⟨Z3739,Z7456,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4327 u91 91) u103 103),(R Z7639 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5744 u103 103) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6749,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z7163 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z303,(R Z4922 u91 91),(R Z7787 u46 46),Z303⟩,⟨Z1158,(R Z6018 u47 47),Z1158,Z1158⟩,⟨(R Z2056 u56 56),(R Z6836 u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7283 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z5162 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1337,(R (R Z6280 u46 46) u77 77),Z1337,Z1337⟩,⟨(R (R Z2293 u112 112) u124 124),Z6935,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3583,(R (R (R Z7392 u46 46) u47 47) u77 77),Z3583,Z3583⟩⟩,⟨⟨Z749,(R Z5389 u127 127),Z749,Z749⟩,⟨(R (R Z1605 u91 91) u127 127),Z6562,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2666,(R Z7058 u77 77),Z2666,Z2666⟩,⟨Z3789,(R Z7475 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4508 u62 62) u126 126),Z7662,(R u4 Z151 4)⟩,⟨Z1023,(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),Z1023,Z1023⟩,⟨(R u53 Z1887 53),(R Z6772 u77 77),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2931 121),Z7189,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4957 u91 91),(R (R Z7837 u46 46) u47 47),(R u4 Z346 4)⟩,⟨Z1181,(R Z6088 u46 46),Z1181,Z1181⟩,⟨Z2151,(R Z6871 u47 47),Z2151,Z2151⟩,⟨Z3382,(R Z7309 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z583 68),(R Z5210 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1403,Z6342,Z1403,Z1403⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),Z6966,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,⟨Z3642,(R Z7419 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6622,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2725 53),Z7076,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3859,(R Z7508 u46 46),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4641 u62 62) u126 126),Z7699,(R u68 Z168 68)⟩,⟨Z1088,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1088,Z1088⟩,⟨Z1957,(R Z6790 u47 47),Z1957,Z1957⟩,⟨(R u57 Z2949 57),Z7220,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5014 u106 106) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z6154 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R Z6897 u46 46),Z2223,Z2223⟩,⟨Z3445,(R Z7334 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z625,(R (R (R Z5266 u62 62) u103 103) u126 126),Z625,Z625⟩,⟨Z1473,Z6422,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6992,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3706,Z7438,Z3706,Z3706⟩⟩,⟨⟨Z899,(R (R (R Z5540 u62 62) u103 103) u126 126),Z899,Z899⟩,⟨Z1738,(R (R Z6692 u46 46) u47 47),Z1738,Z1738⟩,⟨(R u117 Z2745 117),Z7098,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3971 u127 127),(R Z7557 u46 46),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,Z7576,(R u1 Z9 1)⟩,⟨Z911,(R (R Z5557 u62 62) u126 126),Z911,Z911⟩,⟨(R Z1763 u106 106),(R Z6715 u77 77),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2751 117),Z7112,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4671 u112 112) u127 127),(R Z7719 u46 46),(R u68 Z173 68)⟩,⟨Z1105,(R (R (R Z5851 u112 112) u124 124) u127 127),Z1105,Z1105⟩,⟨Z1965,Z6797,Z1965,Z1965⟩,⟨(R u121 Z2981 121),Z7228,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5034 u62 62) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z6174,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6904,Z2230,Z2230⟩,⟨Z3470,(R Z7343 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u14 Z658 14),(R Z5278 u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1499 u77 77),Z6454,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2584,Z6999,Z2584,Z2584⟩,⟨Z3719,Z7444,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4184 u62 62) u126 126),(R Z7619 u46 46),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R (R Z5696 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),Z6736,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2821 53),Z7135,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z264,(R (R (R Z4723 u62 62) u124 124) u126 126),(R Z7751 u47 47),Z264⟩,⟨Z1128,Z5978,Z1128,Z1128⟩,⟨(R Z1999 u47 47),Z6820,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z3073 u64 64),Z7260,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z514,(R Z5088 u91 91),Z514,Z514⟩,⟨Z1320,(R Z6234 u77 77),Z1320,Z1320⟩,⟨Z2254,(R Z6923 u77 77),Z2254,Z2254⟩,⟨Z3545,(R Z7372 u77 77),Z3545,Z3545⟩⟩,⟨⟨Z719,(R Z5322 u91 91),Z719,Z719⟩,⟨Z1568,Z6514,Z1568,Z1568⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,⟨Z3760,Z7462,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4364 u62 62) u91 91) u126 126),Z7646,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5754 u106 106) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6755,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2904 120),(R Z7175 u77 77),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z328,(R Z4930 u112 112),(R Z7799 u46 46),Z328⟩,⟨Z1166,Z6042,Z1166,Z1166⟩,⟨(R u57 Z2086 57),(R Z6845 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z7295 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z555 4),(R Z5182 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1346,Z6302,Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u47 47),Z6940,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3593,Z7400,Z3593,Z3593⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z5410 u62 62) u126 126),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u96 Z1640 96),Z6582,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2675,(R Z7063 u77 77),Z2675,Z2675⟩,⟨Z3803,(R (R Z7483 u46 46) u47 47),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4548 u62 62) u103 103) u126 126),Z7676,(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5800 u62 62) u112 112) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z6777 u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2936 121),Z7194,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4967,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),Z6110,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u46 46),(R Z6885 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3413,(R Z7320 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5215 u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1417 u32 32),Z6370,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6973,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3652,Z7425,Z3652,Z3652⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6646,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),Z7083,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3866,Z7516,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4084 u106 106),(R Z7584 u46 46),(R u1 Z13 1)⟩,⟨Z916,(R (R Z5575 u62 62) u126 126),Z916,Z916⟩,⟨Z1788,Z6721,Z1788,Z1788⟩,⟨(R u53 Z2763 53),Z7118,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4683 u124 124),(R (R Z7727 u46 46) u47 47),(R u1 Z180 1)⟩,⟨Z1113,(R Z5856 u127 127),Z1113,Z1113⟩,⟨Z1969,(R Z6802 u46 46),Z1969,Z1969⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z5045 u62 62) u126 126),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1282 u91 91),Z6190,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z6908,Z2235,Z2235⟩,⟨Z3491,(R (R Z7349 u46 46) u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u14 Z666 14),(R Z5291 u127 127),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1508 14),Z6466,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2601,(R Z7006 u47 47),Z2601,Z2601⟩,⟨Z3729,Z7448,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4248 u62 62) u126 126),(R (R Z7627 u46 46) u47 47),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z6740,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),(R Z7141 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z277,(R (R (R Z4732 u62 62) u126 126) u127 127),(R Z7760 u47 47),Z277⟩,⟨Z1137,Z5994,Z1137,Z1137⟩,⟨Z2030,(R Z6826 u47 47),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7269 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z519,(R (R Z5113 u62 62) u126 126),Z519,Z519⟩,⟨Z1328,(R Z6254 u77 77),Z1328,Z1328⟩,⟨Z2264,(R Z6927 u77 77),Z2264,Z2264⟩,⟨Z3551,(R (R Z7380 u47 47) u77 77),Z3551,Z3551⟩⟩,⟨⟨Z736,(R Z5339 u127 127),Z736,Z736⟩,⟨Z1572,Z6534,Z1572,Z1572⟩,⟨Z2658,Z7044,Z2658,Z2658⟩,⟨Z3775,Z7466,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4414 u62 62) u126 126),Z7650,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z6764 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),(R Z7179 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4937 u91 91),Z7806,(R Z333 u103 103)⟩,⟨Z1174,Z6058,Z1174,Z1174⟩,⟨Z2105,(R Z6852 u46 46),Z2105,Z2105⟩,⟨Z3351,(R Z7299 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5191 u124 124) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z6318,Z1363,Z1363⟩,⟨Z2342,Z6944,Z2342,Z2342⟩,⟨Z3613,(R Z7407 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5417 u62 62) u126 126) u127 127),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6589 u47 47),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2692 u56 56),Z7068,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3833,Z7491,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4563 u106 106) u112 112),(R Z7685 u47 47),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1945 u46 46),Z6782,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7198 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4978 u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1212 120),Z6126,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2210 u47 47),Z6889,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,(R Z7326 u77 77),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z602 14),(R Z5224 u103 103),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1432 96),(R Z6392 u47 47),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6978 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3677,Z7429,Z3677,Z3677⟩⟩,⟨⟨Z879,(R Z5494 u91 91),Z879,Z879⟩,⟨Z1706,(R Z6673 u46 46),Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z7087,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3881,Z7525,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4113 u62 62) u126 126),Z7592,(R u65 Z21 65)⟩,⟨Z928,(R (R Z5585 u124 124) u127 127),Z928,Z928⟩,⟨Z1799,Z6725,Z1799,Z1799⟩,⟨(R u117 Z2785 117),(R Z7124 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4688 u62 62) u126 126),Z7736,(R u65 Z208 65)⟩,⟨Z1120,(R (R (R Z5868 u62 62) u126 126) u127 127),Z1120,Z1120⟩,⟨Z1973,Z6808,Z1973,Z1973⟩,⟨(R u57 Z3011 57),(R Z7245 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z469,(R (R Z5055 u124 124) u127 127),Z469,Z469⟩,⟨Z1302,Z6206,Z1302,Z1302⟩,⟨Z2239,Z6912,Z2239,Z2239⟩,⟨Z3500,(R Z7357 u77 77),Z3500,Z3500⟩⟩,⟨⟨Z706,(R (R Z5301 u62 62) u126 126),Z706,Z706⟩,⟨Z1531,(R Z6480 u46 46),Z1531,Z1531⟩,⟨Z2609,Z7020,Z2609,Z2609⟩,⟨Z3735,Z7453,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4308 u62 62) u126 126),Z7635,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R (R Z5736 u62 62) u103 103) u112 112) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z6745 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z7159 u46 46),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z290,(R (R Z4919 u62 62) u126 126),(R Z7779 u47 47),Z290⟩,⟨Z1154,Z6010,Z1154,Z1154⟩,⟨Z2035,Z6833,Z2035,Z2035⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7275 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z541,(R Z5148 u106 106),Z541,Z541⟩,⟨Z1334,(R Z6270 u77 77),Z1334,Z1334⟩,⟨(R (R Z2290 u106 106) u112 112),Z6932,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3577,(R Z7386 u77 77),Z3577,Z3577⟩⟩,⟨⟨Z740,(R Z5376 u106 106),Z740,Z740⟩,⟨(R u96 Z1582 96),Z6549,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2662,(R Z7055 u77 77),Z2662,Z2662⟩,⟨Z3784,(R Z7471 u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4505 u62 62) u126 126),Z7655,(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z6768 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),(R Z7183 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4950 u62 62) u126 126),(R (R Z7827 u46 46) u47 47),(R u4 Z340 4)⟩,⟨Z1178,Z6078,Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z6866 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R (R Z7303 u46 46) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5206 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,(R Z6334 u46 46),Z1396,Z1396⟩,⟨(R Z2347 u77 77),Z6961,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3635,Z7413,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1649 96),Z6610,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u120 Z2704 120),Z7072,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3841,Z7502,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4583 u62 62) u106 106) u126 126),(R Z7693 u46 46),(R u68 Z165 68)⟩,⟨Z1070,Z5823,Z1070,Z1070⟩,⟨Z1952,Z6787,Z1952,Z1952⟩,⟨(R u121 Z2945 121),Z7207,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5010 u62 62) u103 103) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z6140,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,⟨Z3428,(R Z7330 u77 77),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z608 14),(R Z5234 u127 127),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1469,Z6410,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6985,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3690,Z7434,Z3690,Z3690⟩⟩,⟨⟨Z888,(R (R (R Z5507 u91 91) u124 124) u127 127),Z888,Z888⟩,⟨Z1734,(R Z6680 u47 47),Z1734,Z1734⟩,⟨(R u117 Z2742 117),Z7095,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3885,(R Z7535 u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R Z7601 u46 46),(R u65 Z26 65)⟩,⟨Z941,(R (R Z5669 u106 106) u124 124),Z941,Z941⟩,⟨Z1815,(R Z6732 u77 77),Z1815,Z1815⟩,⟨(R u53 Z2817 53),Z7131,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4704 u62 62) u126 126),Z7742,Z228⟩,⟨Z1124,Z5962,Z1124,Z1124⟩,⟨Z1978,(R Z6814 u46 46),Z1978,Z1978⟩,⟨(R u57 Z3015 57),(R Z7253 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5070 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,(R Z6220 u46 46),Z1313,Z1313⟩,⟨Z2243,(R Z6919 u77 77),Z2243,Z2243⟩,⟨Z3527,(R Z7364 u77 77),Z3527,Z3527⟩⟩,⟨⟨Z711,(R (R (R Z5310 u62 62) u124 124) u126 126),Z711,Z711⟩,⟨Z1564,Z6494,Z1564,Z1564⟩,⟨Z2623,(R Z7028 u47 47),Z2623,Z2623⟩,⟨Z3741,(R Z7457 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4359 u91 91) u124 124),Z7641,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6750,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z7164 u47 47),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z304,Z4923,(R Z7788 u47 47),Z304⟩,⟨Z1160,(R Z6020 u47 47),Z1160,Z1160⟩,⟨(R u120 Z2068 120),Z6839,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7284 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z546,(R (R Z5163 u62 62) u126 126),Z546,Z546⟩,⟨Z1338,(R (R Z6284 u47 47) u77 77),Z1338,Z1338⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6936,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3585,(R (R Z7393 u46 46) u77 77),Z3585,Z3585⟩⟩,⟨⟨Z750,(R (R Z5395 u62 62) u126 126),Z750,Z750⟩,⟨(R u96 Z1635 96),Z6570,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2668,(R Z7059 u77 77),Z2668,Z2668⟩,⟨Z3795,Z7477,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4512 u127 127),Z7667,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z6773 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2932 121),Z7190,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4959 u91 91) u112 112),(R (R Z7843 u46 46) u47 47),(R u4 Z347 4)⟩,⟨Z1182,(R Z6090 u47 47),Z1182,Z1182⟩,⟨(R Z2157 u46 46),(R Z6874 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3385,(R Z7310 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5211 u91 91) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1404,Z6350,Z1404,Z1404⟩,⟨Z2440,(R Z6967 u46 46),Z2440,Z2440⟩,⟨Z3644,(R Z7420 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1653 96),Z6634,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2726 53),Z7077,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3860,(R Z7509 u47 47),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4665 u62 62) u112 112) u126 126),Z7700,(R u68 Z169 68)⟩,⟨Z1090,(R (R (R Z5837 u62 62) u126 126) u127 127),Z1090,Z1090⟩,⟨Z1959,Z6791,Z1959,Z1959⟩,⟨(R u57 Z2950 57),Z7221,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5018 u106 106) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z6156 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z6898 u47 47),Z2224,Z2224⟩,⟨Z3446,(R Z7337 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5267 u103 103) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1495,(R Z6434 u46 46),Z1495,Z1495⟩,⟨Z2560,Z6995,Z2560,Z2560⟩,⟨Z3707,Z7439,Z3707,Z3707⟩⟩,⟨⟨Z901,(R (R Z5541 u103 103) u127 127),Z901,Z901⟩,⟨Z1744,(R Z6694 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z7104 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z4053,Z7567,Z4053,Z4053⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28802 ok28802)
