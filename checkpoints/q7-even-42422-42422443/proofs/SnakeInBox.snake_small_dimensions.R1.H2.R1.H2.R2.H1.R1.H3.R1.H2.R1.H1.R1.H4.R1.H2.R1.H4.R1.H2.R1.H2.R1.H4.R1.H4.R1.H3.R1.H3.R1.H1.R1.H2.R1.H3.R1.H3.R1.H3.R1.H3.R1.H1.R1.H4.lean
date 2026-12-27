import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25218 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 112158239719470) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 1022413882503069718) (lf 12416524455) (lf 12416524455)) (node (lf 48933972254741) (lf 8560289127390813863950) (lf 48933972254741) (lf 48933972254741)) (node (lf 17047716064) (lf 990899681972748336) (lf 17047716064) (lf 17047716064))) (node (node (lf 7453250302387237781643) (lf 1026922976333217846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1022435875017654328) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766861) (lf 1044956069761974292) (lf 139103053766861) (lf 139103053766861)) (lf 3178841)) (node (node (lf 963853893275631750) (lf 8265105227498765598796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819243169) (lf 8191029985643268849676) (lf 12819243169) (lf 12819243169)) (node (lf 1062977070778040516) (lf 720660606801412122) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 1026919677798285319)) (node (node (lf 4228079631) (lf 8486529217773582450784) (lf 4228079631) (lf 4228079631)) (node (lf 13758980291) (lf 8191020979543525720078) (lf 13758980291) (lf 13758980291)) (node (lf 1135037413527748780) (lf 120957016965152) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 7896017206044386557996))) (node (node (node (lf 172037) (lf 1144037459110920238) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 1022425977399590938) (lf 12550758563) (lf 12550758563)) (node (lf 135804250415255) (lf 8191048004439824875540) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326229) (lf 120960238354492) (lf 3326229) (lf 3326229))) (node (node (lf 9961448974183116652550) (lf 1026943867054456886) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136309) (lf 1022431477776384068) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604059) (lf 6789122477532624715798) (lf 8523604059) (lf 8523604059)) (lf 3424615)) (node (node (lf 12416393367) (lf 1035945568885194836) (lf 12416393367) (lf 12416393367)) (node (lf 55531042086981) (lf 990879888347234316) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 7969786158045244817434) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 963882479503720524)) (node (node (lf 2617548835) (lf 1022399588180606988) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 6125012664882062114830) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 8191291205416773091360) (lf 2023635) (lf 2023635)) (lf 918828887621337132))) (node (node (node (lf 204817) (lf 8265060178308352278580) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 1044959918857977888) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 7231862348601457147924) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457327) (lf 999920076306759742) (lf 3457327) (lf 3457327))) (node (node (lf 14026940559) (lf 1026922976333430842) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078634) (lf 124809469722718) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315872) (lf 990888685111476246) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391869)) (node (node (lf 102264984453258) (lf 125352379449428) (lf 102264984453258) (lf 102264984453258)) (node (lf 12027736550504451858438) (lf 990888684440387596) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 892971) (lf 8560145018799807512602) (lf 892971) (lf 892971)) (lf 1035945570965700694)) (node (node (lf 125905692565667) (lf 1022398488803180558) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845521) (lf 7305631307199385174030) (lf 16040845521) (lf 16040845521)) (node (lf 827445) (lf 855774093315112996) (lf 827445) (lf 827445)) (lf 9371927868729675431980))) (node (node (node (lf 1646737) (lf 9371927873127721943092) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 1022425978204897318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 190221820583962) (lf 855765297222090772) (lf 190221820583962) (lf 190221820583962)) (lf 3350935)) (node (node (lf 12013756563) (lf 9298167921729048674362) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 6493920523659648335884) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 7969876227838769135638) (lf 123709890896033) (lf 123709890896033)) (lf 94566926450732)) (node (node (lf 1279055281669750804) (lf 9371972927815693402198) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 7047094345) (lf 8560172032700990390284) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 7010555469509138186272) (lf 1663147) (lf 1663147)) (lf 1135032459349426276)) (node (node (lf 1035920284480454790) (lf 1022399588717477908) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 936826793187835918) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 999890383050080294) (lf 2089087) (lf 2089087)) (lf 98964099989550)))) (node (node (node (node (lf 1138823) (lf 125351037141038) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1022431474689376278) (lf 15637749925) (lf 15637749925)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 855785088431390776) (lf 3383707) (lf 3383707))) (node (node (lf 5167751181) (lf 1144016568389681206) (lf 5167751181) (lf 5167751181)) (node (lf 828761849185206420) (lf 124807320944700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1135030266232520908) (lf 6493947550754970746902) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3359067)) (node (node (lf 1677910037) (lf 9371909871923351961676) (lf 1677910037) (lf 1677910037)) (node (lf 1515697) (lf 693631312455745548) (lf 1515697) (lf 1515697)) (node (lf 1892455) (lf 7674566195271317061658) (lf 1892455) (lf 1892455)) (lf 98965107179572)) (node (node (lf 6375530511) (lf 1135030259722158176) (lf 6375530511) (lf 6375530511)) (node (lf 1794251) (lf 6493929531958414721038) (lf 1794251) (lf 1794251)) (node (lf 909359) (lf 7969849211738563002400) (lf 909359) (lf 909359)) (lf 9297969755648862617644))) (node (node (node (lf 1220741) (lf 139646433427502) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 1044959918455324698) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804653068487) (lf 6493974571253223391252) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391773) (lf 1044953867785797692) (lf 3391773) (lf 3391773))) (node (node (lf 2214731791) (lf 1135032458745249846) (lf 2214731791) (lf 2214731791)) (node (lf 12416622761) (lf 1044959921273897028) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 7305631311597431685142) (lf 15101321431) (lf 15101321431)) (lf 3285391)) (node (node (lf 14563877013) (lf 1008926169741606996) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115943860034904068) (lf 7010501415318493364236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 990893083426488346) (lf 66527500755045) (lf 66527500755045)) (lf 119855693643860)) (node (node (lf 11476983971) (lf 1022408384273760268) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 7231817309306648477710) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 8560262115688654241824) (lf 1859795) (lf 1859795)) (lf 1008900880974118956))) (node (node (node (lf 598057) (lf 1008905279020630068) (lf 598057) (lf 598057)) (node (lf 1062946280693907596) (lf 124805576097828) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103972048106303450790821912) (lf 7010510426915794632724) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3424567) (lf 990910678565584966) (lf 3424567) (lf 3424567))) (node (node (lf 11879587985) (lf 8043744288718243676218) (lf 11879587985) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 5903597691702104670220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321437) (lf 7969822184643240591382) (lf 15101321437) (lf 15101321437)) (lf 3359103)) (node (node (lf 981886983751221386) (lf 139646433427540) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 7969822179145682452492) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545496010794) (lf 990910675612794906) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 1135024762902249558)) (node (node (lf 125906229502117) (lf 1022407284896333838) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729743) (lf 8191075022739054264334) (lf 13624729743) (lf 13624729743)) (node (lf 16577781975) (lf 999889283538452516) (lf 16577781975) (lf 16577781975)) (lf 1026915281094344748))) (node (node (node (lf 7379454317793767374980) (lf 9298167918430513791028) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1022418282294476848) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350171) (lf 120956211658772) (lf 122610379350171) (lf 122610379350171)) (lf 3260741)) (node (node (lf 5704458261) (lf 9298194943326812946490) (lf 5704458261) (lf 5704458261)) (node (lf 4228341807) (lf 7231790286609372577804) (lf 4228341807) (lf 4228341807)) (node (lf 15101272225) (lf 8191246163922941165590) (lf 15101272225) (lf 15101272225)) (lf 3624255495)) (node (node (lf 2214813711) (lf 1144031961552978006) (lf 2214813711) (lf 2214813711)) (node (lf 14564270279) (lf 8191327223218675843084) (lf 14564270279) (lf 14564270279)) (node (lf 1024109) (lf 8191147090228696973344) (lf 1024109) (lf 1024109)) (lf 138546787581957)) (node (node (lf 2751782949) (lf 1022408384810631188) (lf 2751782949) (lf 2751782949)) (node (lf 14027432137) (lf 7674701296663068655630) (lf 14027432137) (lf 14027432137)) (node (lf 1720444884026638398) (lf 828759092486406192) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 5637586990)))) (node (node (node (node (lf 1204363) (lf 139646433132590) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1130525562327777302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1540282755446259734) (lf 8191029990041315360788) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3260681) (lf 8191291218610912624696) (lf 3260681) (lf 3260681))) (node (node (lf 112711552868493) (lf 123151745450038) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638441930775) (lf 124809065988156) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 7305604289999667413014) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 2214797333) (lf 1026932873280389196) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 8559982881516640485388) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8560009910810986151962) (lf 131407277777095) (lf 131407277777095)) (lf 125353251864630)) (node (node (lf 10551960982613844508686) (lf 1135032458745413732) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1679437) (lf 7231799294908138962958) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 7305793446681575456800) (lf 17114718439) (lf 17114718439)) (lf 94566053494828))) (node (node (node (lf 122887) (lf 98964100005940) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1022418281220735008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061571270) (lf 7674566191972782178324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 7674728344649111994430) (lf 3260709) (lf 3260709))) (node (node (lf 3288473613) (lf 138546787582006) (lf 3288473613) (lf 3288473613)) (node (lf 34638710399003) (lf 1044959921408114758) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587351) (lf 8191075027137100775446) (lf 17114587351) (lf 17114587351)) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 1135026961187029076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8412634141899923931268) (lf 747674507984289804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 972862187813437466) (lf 128108608659657) (lf 128108608659657)) (lf 8053751813)) (node (node (lf 55528357437477) (lf 1022421578413490188) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898132676) (lf 990876589946519566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1024121) (lf 6789149506826970382372) (lf 1024121) (lf 1024121)) (lf 1144008871808499756))) (node (node (node (lf 1384583) (lf 8043744285419708792884) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 124809335046180) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159866687688) (lf 7674638249566820237332) (lf 123159866687688) (lf 123159866687688)) (node (lf 3309881) (lf 1044956073788506192) (lf 3309881) (lf 3309881))) (node (node (lf 1543675923) (lf 8265123232001670463546) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 7010402336126691033100) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 120956345876502) (lf 123710025179297) (lf 123710025179297)) (lf 3473791)) (node (node (lf 4093911067) (lf 9298140915524447191126) (lf 4093911067) (lf 4093911067)) (node (lf 4899528773) (lf 120955674787852) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 6789140497428692369440) (lf 1941675) (lf 1941675)) (lf 123153356161029)) (node (node (lf 8412526040113556504708) (lf 124804099702798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040648847) (lf 792711603769704462) (lf 16040648847) (lf 16040648847)) (node (lf 2072827) (lf 6789194543922755797030) (lf 2072827) (lf 2072827)) (lf 1144008871808794668))) (node (node (node (lf 10403029131) (lf 9371972909123995729972) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 1022425978875985968) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 8191210134026410508308) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 83572884127876) (lf 9372080998813587701818) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216672815) (lf 8559955859918876213260) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 990910675344359446) (lf 1892579) (lf 1892579)) (lf 123154362794030)) (node (node (lf 4228128791) (lf 1026940569861783642) (lf 4228128791) (lf 4228128791)) (node (lf 15638012101) (lf 5682263785514463297550) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 7969822190140798730272) (lf 8389500973) (lf 8389500973)) (lf 139646433427463)) (node (node (lf 3288670245) (lf 1022424877485293588) (lf 3288670245) (lf 3288670245)) (node (lf 1008921229187940496) (lf 7305793436785970806798) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783935) (lf 891809487940714544) (lf 17114783935) (lf 17114783935)) (lf 138546787041326)))) (node (node (node (node (lf 1597587) (lf 1135026961187029038) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1022413882771505178) (lf 3959808043) (lf 3959808043)) (node (lf 135804653084887) (lf 693635710502256660) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244303) (lf 999903577189630012) (lf 3244303) (lf 3244303))) (node (node (lf 918828891447050372) (lf 117655797940278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1396149973103861782) (lf 1022424880303865918) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 6510338135) (lf 8191048005539336503318) (lf 6510338135) (lf 6510338135)) (lf 3473761)) (node (node (lf 5972959257) (lf 1144026463994839116) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 720652910220017676) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6789194537325686030362) (lf 128108608413863) (lf 128108608413863)) (lf 139647037456438)) (node (node (lf 794657) (lf 9372081023002843512934) (lf 794657) (lf 794657)) (node (lf 12249124497688531386380) (lf 990874390923231246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385143260479568) (lf 7674737335355692335136) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 8264979109117012951084))) (node (node (node (lf 1171591) (lf 837768494790950964) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 1022431475360464928) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061472918) (lf 8560009907512451268628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457325) (lf 8191291221909447508030) (lf 3457325) (lf 3457325))) (node (node (lf 5436219409) (lf 918836586618650682) (lf 5436219409) (lf 5436219409)) (node (lf 1414163272302936090) (lf 1044959922079203408) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332690018337) (lf 7305658333195195957270) (lf 53332690018337) (lf 53332690018337)) (lf 3449251)) (node (node (lf 6107389979) (lf 123153356161108) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 792710504258076684) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 7674701303260138422298) (lf 128108541313192) (lf 128108541313192)) (lf 138547391594580)) (node (node (lf 88255274414894044227608580) (lf 1022435872064864268) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8707854107422429315212) (lf 6789122473134578204686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1024101) (lf 990888686051000356) (lf 1024101) (lf 1024101)) (lf 9298122878036193493036))) (node (node (node (lf 1384581) (lf 9371909858729212428340) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 1022418281623388198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008925627905540248) (lf 828743699323617300) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473723)) (node (node (lf 14161191059) (lf 9371927876426256826426) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810925) (lf 5682263784414951669772) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 7969849206241004863510) (lf 123709890961617) (lf 123709890961617)) (lf 918828887084204039)) (node (node (lf 2214764557) (lf 9371954913417183887446) (lf 2214764557) (lf 2214764557)) (node (lf 5436416069) (lf 990896381021896716) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 990883188224344096) (lf 1958059) (lf 1958059)) (lf 1144037459715145824)) (node (node (lf 56628540203047) (lf 1022435872199081998) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071971074081079438) (lf 8191147080333092323342) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2072701) (lf 8560081975002093977638) (lf 2072701) (lf 2072701)) (lf 918833285130780718))) (node (node (node (lf 11476787339) (lf 1144013269855305780) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1044959919931719728) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224362949183415074970) (lf 8560226080294565445652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457357)) (node (node (lf 5838921751) (lf 1035940071327039564) (lf 5838921751) (lf 5838921751)) (node (lf 17047216314) (lf 675616913946230796) (lf 17047216314) (lf 17047216314)) (node (lf 57731139018789) (lf 8560289131788860375062) (lf 57731139018789) (lf 57731139018789)) (lf 139646903238702)) (node (node (lf 6375858209) (lf 9371981937213971415130) (lf 6375858209) (lf 6375858209)) (node (lf 8560262142083443769540) (lf 666610814203101198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 855771894291857440) (lf 15906676909) (lf 15906676909)) (lf 94566053429292)) (node (node (lf 7046832169) (lf 124809334915092) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 990906276760911886) (lf 14698569923) (lf 14698569923)) (node (lf 9408965512754617893054) (lf 999895880608219184) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 102262634922030))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653516222510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 124804636573718) (lf 15637749927) (lf 15637749927)) (node (lf 1761367) (lf 5903633724897170210836) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 990906279042613296) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1035930175722176566) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 124809335210040) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218701) (lf 8560289130689348747284) (lf 139103322218701) (lf 139103322218701)) (lf 3211609)) (node (node (lf 117657945956486) (lf 8486466156383682871372) (lf 117657945956486) (lf 117657945956486)) (node (lf 1564849) (lf 5903651734897633214476) (lf 1564849) (lf 1564849)) (node (lf 1062977070778040484) (lf 7010483408616565243930) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 98964099989509)) (node (node (lf 6375563279) (lf 1026943868396666976) (lf 6375563279) (lf 6375563279)) (node (lf 14698520779) (lf 5682272792713718054926) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 999887084515196960) (lf 1957999) (lf 1957999)) (lf 8043591158634331406380))) (node (node (node (lf 303109) (lf 125352379449390) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 1022431474957811738) (lf 12550758539) (lf 12550758539)) (node (lf 122609976631495) (lf 8559982885914686996500) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 999913472794427452) (lf 3162391) (lf 3162391))) (node (node (lf 79174434898054) (lf 123153356161078) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511025036863824265240) (lf 1022435875822960708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 720658407778156566) (lf 8523604055) (lf 8523604055)) (lf 3457383)) (node (node (lf 14563877015) (lf 117655797940308) (lf 14563877015) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 8191075021639542636556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 990888685379911706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008918475777507404)) (node (node (lf 11208532131) (lf 1022401787203895308) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323589) (lf 6493947546356924235790) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 8560226086891635212320) (lf 2023603) (lf 2023603)) (lf 918828890037256236))) (node (node (node (lf 335889) (lf 918833288083767348) (lf 335889) (lf 335889)) (node (lf 792728653582860428) (lf 1022408385884373028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769429) (lf 7674584206371291693076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7969930296323065118788) (lf 3244337) (lf 3244337))) (node (node (lf 10805715085) (lf 1035930175722389562) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078618) (lf 127558584336488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457250336) (lf 8191147084731138834454) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3416479)) (node (node (lf 119857170497674) (lf 1144039658134208596) (lf 119857170497674) (lf 119857170497674)) (node (lf 14430052551) (lf 8191147079233580695564) (lf 14430052551) (lf 14430052551)) (node (lf 909387) (lf 7969930273233320935450) (lf 909387) (lf 909387)) (lf 1035945571099918422)) (node (node (lf 125906229436579) (lf 1022399588314824718) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966988943) (lf 7674566188674247294990) (lf 14966988943) (lf 14966988943)) (node (lf 696373) (lf 936838887815741476) (lf 696373) (lf 696373)) (lf 1008900882584829996))) (node (node (node (lf 1384601) (lf 8412724202890844700724) (lf 1384601) (lf 1384601)) (node (lf 11879686313) (lf 1022435873809694758) (lf 11879686313) (lf 11879686313)) (node (lf 1558297154224209946) (lf 882786895388966932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3547567)) (node (node (lf 14161240211) (lf 9371954898024021098554) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 6789068428839538032652) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101304993) (lf 990899680227917846) (lf 15101304993) (lf 15101304993)) (lf 1135001673023848492)) (node (node (lf 1279055281669750796) (lf 1035945570093285462) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 7047159881) (lf 990906276626694156) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 7674638256163890004000) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1144039658604183652)) (node (node (lf 126455112851590) (lf 1022401787740766228) (lf 126455112851590) (lf 126455112851590)) (node (lf 6510223437) (lf 120955809005582) (lf 6510223437) (lf 6510223437)) (node (lf 210015244632158) (lf 990896382766727206) (lf 210015244632158) (lf 210015244632158)) (lf 1135006070465789998)))) (node (node (node (node (lf 1204359) (lf 126450682986542) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1022435872735952918) (lf 12416589993) (lf 12416589993)) (node (lf 52232641372183) (lf 7674521155976508391444) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 936849882932019256) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017446539126980612) (lf 112155823800374) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517749035156) (lf 124807723647036) (lf 99517749035156) (lf 99517749035156)) (node (lf 138553297944780) (lf 693636810013884438) (lf 138553297944780) (lf 138553297944780)) (lf 3391835)) (node (node (lf 2214797335) (lf 9371927886321861476428) (lf 2214797335) (lf 2214797335)) (node (lf 1515681) (lf 7969687071156861091852) (lf 1515681) (lf 1515681)) (node (lf 57731273252903) (lf 7969714100451206758426) (lf 57731273252903) (lf 57731273252903)) (lf 1135006071070359604)) (node (node (lf 6375858199) (lf 1144037459111116896) (lf 6375858199) (lf 6375858199)) (node (lf 1663115) (lf 6789077437138304417806) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 990896382364074016) (lf 8523735143) (lf 8523735143)) (lf 9371756731943835041836))) (node (node (node (lf 1351813) (lf 1144052852273938478) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1022407286104293408) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 6789122476433113088020) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490077) (lf 122060555403324) (lf 3490077) (lf 3490077))) (node (node (lf 3288473615) (lf 1144039658134208566) (lf 3288473615) (lf 3288473615)) (node (lf 12416622745) (lf 1022435875957178438) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 7674566193072293806102) (lf 14967070935) (lf 14967070935)) (lf 3375473)) (node (node (lf 12416458905) (lf 1026940568519524436) (lf 12416458905) (lf 12416458905)) (node (lf 125907840311491) (lf 7231862344203410636812) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 8191183115727181119514) (lf 8121032807) (lf 8121032807)) (lf 119855827861588)) (node (node (lf 12013887651) (lf 1022413881831981068) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 7305604285601620901902) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 999920074293493792) (lf 1859763) (lf 1859763)) (lf 1026915279752036396))) (node (node (node (lf 79791760605869320014184452) (lf 1026919677798547508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1022421580024102948) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103972048137830297584074776) (lf 6789194534027151147028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178809) (lf 990910679236673616) (lf 3178809) (lf 3178809))) (node (node (lf 14027071633) (lf 8265105217603160948794) (lf 14027071633) (lf 14027071633)) (node (lf 33539064504365) (lf 6124958620587021942796) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 8191183113528157863958) (lf 123710025212065) (lf 123710025212065)) (lf 3383707)) (node (node (lf 981886983751221386) (lf 1144052852273938516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15503909063) (lf 855760899175579660) (lf 15503909063) (lf 15503909063)) (node (lf 1958125) (lf 999920073890840602) (lf 1958125) (lf 1958125)) (lf 1144031962157006934)) (node (node (lf 6641602578041397330052) (lf 1022408384407977998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966939791) (lf 8560009904213916385294) (lf 14966939791) (lf 14966939791)) (node (lf 139654554501334) (lf 7674701308757696561188) (lf 139654554501334) (lf 139654554501334)) (lf 1035922480349102124))) (node (node (node (lf 1006739467) (lf 9371954894725486215220) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 124806381404208) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439131) (lf 999880487445430292) (lf 121510733439131) (lf 121510733439131)) (lf 3293509)) (node (node (lf 5704687637) (lf 9371981919621785370682) (lf 5704687637) (lf 5704687637)) (node (lf 69823216705583) (lf 7674512144379207122956) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 7969930271034297679894) (lf 15101206689) (lf 15101206689)) (lf 102263507337262)) (node (node (lf 4228128795) (lf 9372081014206750490710) (lf 4228128795) (lf 4228128795)) (node (lf 15638012103) (lf 999920072951316492) (lf 15638012103) (lf 15638012103)) (node (lf 893005) (lf 828750296393383968) (lf 893005) (lf 893005)) (lf 138547391594616)) (node (node (lf 3288670247) (lf 1022413882368851988) (lf 3288670247) (lf 3288670247)) (node (lf 15101206733) (lf 7969849201842958352398) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884026638398) (lf 8560118009296671146032) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 119852807667758)))) (node (node (node (node (lf 1335435) (lf 117655797940270) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1044959918186889238) (lf 1400875) (lf 1400875)) (node (lf 122610110882003) (lf 5903651739295679725588) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293449) (lf 8191327247407931654200) (lf 3293449) (lf 3293449))) (node (node (lf 774698310208405636) (lf 125351037141046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 15235514428) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701915) (lf 7674539171474529533974) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 3825410069) (lf 9371972922318135263308) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 738675005310926874) (lf 131407277777063) (lf 131407277777063)) (lf 8926462006)) (node (node (lf 10551960982613844475918) (lf 1144039658134372452) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 44535388872717) (lf 7305586271203111387150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 7674728328156437577760) (lf 1958119) (lf 1958119)) (lf 1135001672419295276))) (node (node (node (lf 188423) (lf 1144013269854765108) (lf 188423) (lf 188423)) (node (lf 90673421184014633310388236) (lf 124805307662368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8191327264458147414166) (lf 7969714097152671875092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 8191237178713918963774) (lf 3309861) (lf 3309861))) (node (node (lf 5435957261) (lf 139646433427510) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371881812010) (lf 1022435876628267088) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 1144037465621479638) (lf 8560009908611962896406) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3506545)) (node (node (lf 1269787) (lf 1144034160575987796) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 7010510422517748121612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 120956614311962) (lf 128108541542600) (lf 128108541542600)) (lf 8926462036)) (node (node (lf 55528894341157) (lf 1022424876948422668) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 8191048001141289992206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 991333) (lf 6789194542823244169252) (lf 991333) (lf 991333)) (lf 8043744281021662281772))) (node (node (node (lf 1646727) (lf 8265105214304626065460) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 1022439172210409508) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008925627905540248) (lf 7969786154746709934100) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3359035) (lf 999920078051590232) (lf 3359035) (lf 3359035))) (node (node (lf 10134659219) (lf 8486484160886587736122) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 7674485122781442850828) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321425) (lf 999881586957058070) (lf 15101321425) (lf 15101321425)) (lf 3506559)) (node (node (lf 1812111373) (lf 9371927891819419615318) (lf 1812111373) (lf 1812111373)) (node (lf 5436416071) (lf 999876089398919180) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 738678303845810208) (lf 1958115) (lf 1958115)) (lf 123154228772960)) (node (node (lf 8412526040113757855876) (lf 1022424877082640398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040845455) (lf 7010555459613533536270) (lf 16040845455) (lf 16040845455)) (node (lf 2089211) (lf 792724797909237798) (lf 2089211) (lf 2089211)) (lf 9372080991117006307372))) (node (node (node (lf 11476770955) (lf 1035926878395613236) (lf 11476770955) (lf 11476770955)) (node (lf 837768498751226002) (lf 1022431476434206768) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029675210) (lf 7969930269934786052116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 98966046916740) (lf 963882476215369804) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 5682272791614206427148) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 8191327228716233981974) (lf 1859779) (lf 1859779)) (lf 125353251864622)) (node (node (lf 6375612439) (lf 9371972930014716657754) (lf 6375612439) (lf 6375612439)) (node (lf 14564335817) (lf 5903624714399380570126) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 990893083829141536) (lf 7315497005) (lf 7315497005)) (lf 810742494416715820)) (node (node (lf 3825541157) (lf 1022425976996937748) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 7969876223440722624526) (lf 14698602707) (lf 14698602707)) (node (lf 17114718431) (lf 936845484885508144) (lf 17114718431) (lf 17114718431)) (lf 139646432886830)))) (node (node (node (node (lf 1597603) (lf 1144034160575987758) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 1022418280818081818) (lf 11611234467) (lf 11611234467)) (node (lf 122610110881943) (lf 7010456383720266088468) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178773) (lf 1044939574134423612) (lf 3178773) (lf 3178773))) (node (node (lf 918828891648401540) (lf 1135024762163740726) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1396149973036613654) (lf 1022435875420307518) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8523620447) (lf 8559982887014198624278) (lf 8523620447) (lf 8523620447)) (lf 3490145)) (node (node (lf 5973155865) (lf 981902372551442516) (lf 5973155865) (lf 5973155865)) (node (lf 14161633475) (lf 7010483400919983849484) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 792718200839471130) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1026922978548154426)) (node (node (lf 6509830161) (lf 1144052852273938552) (lf 6509830161) (lf 6509830161)) (node (lf 12249124497688531337228) (lf 8191029986742780477454) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657385143260479536) (lf 990900780410650656) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 837764096744439852))) (node (node (node (lf 1237127) (lf 9297996781644673400884) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1022435873407041568) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 6493992585651732906004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3506477) (lf 8560226103384309628990) (lf 3506477) (lf 3506477))) (node (node (lf 9731956877) (lf 963872580610719802) (lf 9731956877) (lf 9731956877)) (node (lf 1414164371814563866) (lf 124809335472216) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 8191102048734865047574) (lf 53332689952801) (lf 53332689952801)) (lf 3187075)) (node (node (lf 6107389979) (lf 1135030259721961556) (lf 6107389979) (lf 6107389979)) (node (lf 12027664485213765386246) (lf 7010555458514021908492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108407095464) (lf 7969849208440028119066) (lf 128108407095464) (lf 128108407095464)) (lf 1008923970718318597)) (node (node (lf 95119098552483) (lf 124809334849548) (lf 95119098552483) (lf 95119098552483)) (node (lf 8707854109071898083468) (lf 720654009731645454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1024085) (lf 8191147092427720228900) (lf 1024085) (lf 1024085)) (lf 9371909854331165917228))) (node (node (node (lf 1646725) (lf 8265123228703135580212) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 124805710315558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159866572952) (lf 7010591491709087449108) (lf 123159866572952) (lf 123159866572952)) (lf 3506491)) (node (node (lf 10403111059) (lf 8412724206189379584058) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 5903624713299868942348) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 990896381692985366) (lf 15101305049) (lf 15101305049)) (lf 1026915281966759980)) (node (node (lf 4093911061) (lf 8486529212276024311894) (lf 4093911061) (lf 4093911061)) (node (lf 5973286981) (lf 8191210129628363997196) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 8191102054232423186464) (lf 1859787) (lf 1859787)) (lf 1035953267547095140)) (node (node (lf 88859811120682653817520134) (lf 124809334865934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978771065159822) (lf 7674674275065304383502) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 208915598770236) (lf 828753594928267302) (lf 208915598770236) (lf 208915598770236)) (lf 98961684070446))) (node (node (node (lf 13624270987) (lf 9372080995515052818484) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 124806918275128) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 990910675210141716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244369)) (node (node (lf 84023517546404981246148614) (lf 112158239785036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819308721) (lf 7010438364923710062604) (lf 12819308721) (lf 12819308721)) (node (lf 130307766132933) (lf 6125039693076896153626) (lf 130307766132933) (lf 130307766132933)) (lf 139646432821255)) (node (node (lf 1812127759) (lf 1135026961187274842) (lf 1812127759) (lf 1812127759)) (node (lf 1663051) (lf 7010429358823966933006) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 882793492458733600) (lf 16980484301) (lf 16980484301)) (lf 1144008871808188460)) (node (node (lf 7046897705) (lf 1044959918052671508) (lf 7046897705) (lf 7046897705)) (node (lf 14698569875) (lf 8191327224318187470862) (lf 14698569875) (lf 14698569875)) (node (lf 2089213) (lf 1044931877553012784) (lf 2089213) (lf 2089213)) (lf 1135009369000722478))))) (node (node (node (node (node (lf 1138821) (lf 119852807913518) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1022424877619511318) (lf 11879653541) (lf 11879653541)) (node (lf 52232775721031) (lf 6789077440436839301140) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 990910677089189936) (lf 3416479) (lf 3416479))) (node (node (lf 3020038157) (lf 102262634922038) (lf 3020038157) (lf 3020038157)) (node (lf 101167217918116) (lf 1022439173552586808) (lf 101167217918116) (lf 101167217918116)) (node (lf 123160135155916) (lf 5903651740395191353366) (lf 123160135155916) (lf 123160135155916)) (lf 3277145)) (node (node (lf 117657878806662) (lf 963882478497087564) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564833) (lf 6493947545257412608012) (lf 1564833) (lf 1564833)) (node (lf 1044961022799544484) (lf 7231844337501482516506) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 98964972961844)) (node (node (lf 6375858203) (lf 9371972933313251541088) (lf 6375858203) (lf 6375858203)) (node (lf 13758980235) (lf 5903633721598635327502) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 1044923081459990560) (lf 909415) (lf 909415)) (lf 8264952087519248678956))) (node (node (node (lf 565253) (lf 1144039658134208558) (lf 565253) (lf 565253)) (node (lf 837764100167843978) (lf 1022435873004388378) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609976631447) (lf 6051252713483388846100) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211543) (lf 1044949469739221052) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 1144037459110920246) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 124809335308356) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025195735) (lf 7010483406417541988374) (lf 123710025195735) (lf 123710025195735)) (lf 3309929)) (node (node (lf 10805780629) (lf 1135024762163740756) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 8560009903114404757516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 8191147086930162090010) (lf 1908841) (lf 1908841)) (lf 1035940073541779532)) (node (node (lf 11476967587) (lf 1022405085738827788) (lf 11476967587) (lf 11476967587)) (node (lf 114912724033677) (lf 693632411967373326) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 990910676015448096) (lf 2056419) (lf 2056419)) (lf 963864884029325356))) (node (node (node (lf 598033) (lf 963869282075836468) (lf 598033) (lf 598033)) (node (lf 1062946280693907620) (lf 1022413883442593828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769417) (lf 990882087907393556) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873))) (node (node (lf 11879456909) (lf 102262635135034) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998013082) (lf 1044959923018727518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401054597152) (lf 828744798835245078) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473789)) (node (node (lf 119859250946194) (lf 126451891093588) (lf 119859250946194) (lf 119859250946194)) (node (lf 14430036163) (lf 828739301277106188) (lf 14430036163) (lf 14430036163)) (node (lf 909355) (lf 990906277566218266) (lf 909355) (lf 909355)) (lf 117655797940229)) (node (node (lf 99517413531813) (lf 1022401787338113038) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040730767) (lf 7969714093854136991758) (lf 16040730767) (lf 16040730767)) (node (lf 17114783975) (lf 972867685371576356) (lf 17114783975) (lf 17114783975)) (lf 9298167914032467279916))) (node (node (node (lf 1646745) (lf 8486511179185817124916) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 124809335062566) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350227) (lf 936830091722719252) (lf 122610379350227) (lf 122610379350227)) (lf 3178821)) (node (node (lf 7748434236364146507923) (lf 9371972912422530613306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 666609714691473420) (lf 4228341815) (lf 4228341815)) (node (lf 15101272273) (lf 8191237156723686408214) (lf 15101272273) (lf 15101272273)) (lf 98964972404782)) (node (node (lf 1279055281267048460) (lf 9298194958719975735382) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 13490512069) (lf 8191291194421656813580) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 7969786161343779700768) (lf 1941613) (lf 1941613)) (lf 1135033558995271782)) (node (node (lf 126455045701766) (lf 1022405086275698708) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510223433) (lf 999877188910546958) (lf 6510223433) (lf 6510223433)) (node (lf 210015244632126) (lf 8191210143922015158310) (lf 210015244632126) (lf 210015244632126)) (lf 1144013269854748718)))) (node (node (node (node (lf 1335431) (lf 8053751854) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 124809334931478) (lf 15637815465) (lf 15637815465)) (node (lf 1540282755513507910) (lf 7969669061156398088212) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3211529) (lf 120958627577912) (lf 3211529) (lf 3211529))) (node (node (lf 112709673787531) (lf 112158239719478) (lf 112709673787531) (lf 112709673787531)) (node (lf 101167217803412) (lf 124807857881148) (lf 101167217803412) (lf 101167217803412)) (node (lf 138553499295948) (lf 7010456384819777716246) (lf 138553499295948) (lf 138553499295948)) (lf 3440987)) (node (node (lf 3825410071) (lf 1008918474770874444) (lf 3825410071) (lf 3825410071)) (node (lf 1450145) (lf 990876589812301836) (lf 1450145) (lf 1450145)) (node (lf 1612349146718330918) (lf 990879889286758426) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 9060384822)) (node (node (lf 6375858191) (lf 9298194966416557129828) (lf 6375858191) (lf 6375858191)) (node (lf 14698504387) (lf 675618013457858574) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 8191210140623480274976) (lf 7449927727) (lf 7449927727)) (lf 837764092583657516))) (node (node (node (lf 1613957) (lf 837768490630168628) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 1022408385615937568) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653068439) (lf 720657308266528788) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490079) (lf 127558113624124) (lf 3490079) (lf 3490079))) (node (node (lf 5435957263) (lf 126451891093558) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 124809335324742) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699612375) (lf 7969714098252183502870) (lf 140202699612375) (lf 140202699612375)) (lf 3408241)) (node (node (lf 14563942553) (lf 1035947767908483156) (lf 14563942553) (lf 14563942553)) (node (lf 125907840344261) (lf 7674584201973245181964) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 855768595756974106) (lf 8121032805) (lf 8121032805)) (lf 123154362794068)) (node (node (lf 8338730055520019054755) (lf 1022418279878557708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793800333) (lf 7674539167076483022862) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 1044956070567280672) (lf 1728691) (lf 1728691)) (lf 1035922479140995116))) (node (node (node (lf 1187975) (lf 98964100251700) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 1022424878559035428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509769) (lf 792714902304587796) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227961) (lf 8560262142076933308496) (lf 3227961) (lf 3227961))) (node (node (lf 14027202705) (lf 8486466146488078221370) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 6493893502061884063756) (lf 4094124085) (lf 4094124085)) (node (lf 123710025179345) (lf 855766396733718550) (lf 123710025179345) (lf 123710025179345)) (lf 3408255)) (node (node (lf 2214813717) (lf 8265123247394833252438) (lf 2214813717) (lf 2214813717)) (node (lf 8486466154191170060422) (lf 936825693676208140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 1044956070164627482) (lf 1941731) (lf 1941731)) (lf 1008926172358901850)) (node (node (lf 8412490009117514285188) (lf 1022413881966198798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845511) (lf 990883187016384526) (lf 16040845511) (lf 16040845511)) (node (lf 8121032761) (lf 990906278237306916) (lf 8121032761) (lf 8121032761)) (lf 9371981911925203976236))) (node (node (node (lf 1812062219) (lf 8486529193584326639668) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 138000520937520) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 1044916484390223892) (lf 121510733373595) (lf 121510733373595)) (lf 3342661)) (node (node (lf 83418980840614172431630340) (lf 1135009369001230394) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 990873291277369356) (lf 8523341883) (lf 8523341883)) (node (lf 8302034753247350751392) (lf 990906277297782806) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 102258474074119)) (node (node (lf 6375612443) (lf 1008926171352268890) (lf 6375612443) (lf 6375612443)) (node (lf 14027399365) (lf 1044956069225103372) (lf 14027399365) (lf 14027399365)) (node (lf 892973) (lf 7231952427191074488352) (lf 892973) (lf 892973)) (lf 138546787581959)) (node (node (lf 3825541159) (lf 1022418280415428628) (lf 3825541159) (lf 3825541159)) (node (lf 15101206729) (lf 990896381156114446) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884026638398) (lf 855780690384879664) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 123151745204270)))) (node (node (node (node (lf 1597579) (lf 1135024762163740718) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 1022405086678351898) (lf 3154485291) (lf 3154485291)) (node (lf 119311441748167) (lf 6493947549655459119124) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217))) (node (node (lf 918813498284261508) (lf 8053751862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638307581975) (lf 124809468690492) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 7969687076654419230742) (lf 6510338139) (lf 6510338139)) (lf 3375457)) (node (node (lf 5972893717) (lf 1035940072535146572) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 6493974566855176880140) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288199) (lf 7969732114849716273178) (lf 135805324288199) (lf 135805324288199)) (lf 9060679734)) (node (node (lf 10551960982613441822734) (lf 1135033558257041510) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12249124497688531386436) (lf 7674521152677973508110) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2089199) (lf 7969876233336327274528) (lf 2089199) (lf 2089199)) (lf 1144008871808253996))) (node (node (node (lf 319495) (lf 8043618184630142189620) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1022424878290599968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571222) (lf 990879888884105236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309863) (lf 8560172060188781084734) (lf 3309863) (lf 3309863))) (node (node (lf 3288604689) (lf 1144052852273938486) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371881811994) (lf 124809335406672) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1843297) (lf 8191093041535610290198) (lf 1843297) (lf 1843297)) (lf 3539313)) (node (node (lf 483355) (lf 1026943867054456916) (lf 483355) (lf 483355)) (node (lf 1026932878448541828) (lf 7969741114352389636108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542568) (lf 999883785980313626) (lf 128108541542568) (lf 128108541542568)) (lf 8053751815)) (node (node (lf 88253503491431971867082756) (lf 1022425976460066828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707800064226900869260) (lf 6125039686479826386958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991317) (lf 792723698397610020) (lf 991317) (lf 991317)) (lf 8265105209906579554348))) (node (node (node (lf 1187973) (lf 963869284357554228) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1044959919126413348) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159866687640) (lf 990888684977258516) (lf 123159866687640) (lf 123159866687640)) (node (lf 3391803) (lf 1044956074325377112) (lf 3391803) (lf 3391803))) (node (node (lf 10403094675) (lf 981886981401952314) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 990869992742436876) (lf 8389107771) (lf 8389107771)) (node (lf 123710025113761) (lf 1044917583901851670) (lf 123710025113761) (lf 123710025113761)) (lf 3539327)) (node (node (lf 4093861909) (lf 8412724221582542372950) (lf 4093861909) (lf 4093861909)) (node (lf 5973286983) (lf 1044912086343712780) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 6494001599448057430048) (lf 2056431) (lf 2056431)) (lf 123153356161031)) (node (node (lf 1368103) (lf 1022425976594284558) (lf 1368103) (lf 1368103)) (node (lf 1071978771065159878) (lf 7674638246268285353998) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2056411) (lf 990888686185218086) (lf 2056411) (lf 2056411)) (lf 98959670804526))) (node (node (node (lf 13624254603) (lf 9371981916323250487348) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1022435874480783408) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 990906277163565076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293511)) (node (node (lf 98966248267908) (lf 1008918473160163404) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523341871) (lf 5903633720499123699724) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 999920073622405142) (lf 1859747) (lf 1859747)) (lf 8926461998)) (node (node (lf 4228128783) (lf 1035947769116541018) (lf 4228128783) (lf 4228128783)) (node (lf 15638077641) (lf 6124985643284297842702) (lf 15638077641) (lf 15638077641)) (node (lf 16980484325) (lf 8191183119025716002848) (lf 16980484325) (lf 16980484325)) (lf 94561624244268)) (node (node (lf 7046766629) (lf 1022431474555158548) (lf 7046766629) (lf 7046766629)) (node (lf 14430134467) (lf 990899679691046926) (lf 14430134467) (lf 14430134467)) (node (lf 17114718399) (lf 972874282441343024) (lf 17114718399) (lf 17114718399)) (lf 102260219002926)))) (node (node (node (node (lf 7158066364012550996100) (lf 123153356161070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 124804905009178) (lf 12550774955) (lf 12550774955)) (node (lf 135804250415303) (lf 7674539170375017906196) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 1044942872669356092) (lf 3195157) (lf 3195157))) (node (node (lf 1171471) (lf 119854821228598) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1044959920871243838) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 6125039690877872898070) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 10268893333) (lf 1008923970718318676) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 7674566187574735667212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7010555466210603302938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 102263507845178)) (node (node (lf 15100813457) (lf 1022395190134030348) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082829) (lf 8559964868217642598414) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260282928) (lf 7969930276531855818784) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 9297996777246626889772))) (node (node (node (lf 1368199) (lf 9371783757939645825076) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 124809335013408) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 738671706776043540) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522861) (lf 990910678028714046) (lf 3522861) (lf 3522861))) (node (node (lf 10805715087) (lf 981886979388637242) (lf 10805715087) (lf 10805715087)) (node (lf 105015911276699) (lf 1022439175700070488) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 792716001816215574) (lf 53332287299617) (lf 53332287299617)) (lf 3219847)) (node (node (lf 120409073868947) (lf 1144037459110920276) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736542807803314182) (lf 7674638245168773726220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909421) (lf 990896381961420826) (lf 909421) (lf 909421)) (lf 1008923973335646294)) (node (node (lf 125905424130211) (lf 1022439170599796748) (lf 125905424130211) (lf 125905424130211)) (node (lf 14966988999) (lf 7010483402019495477262) (lf 14966988999) (lf 14966988999)) (node (lf 1024053) (lf 7010591500505180471332) (lf 1024053) (lf 1024053)) (lf 8265123224305089069100))) (node (node (node (lf 1253521) (lf 981883682867068980) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1022421580158320678) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 7674674278363839266836) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 12013723795) (lf 8486511182484352008250) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 6051198665889813790732) (lf 8389107757) (lf 8389107757)) (node (lf 123709890961569) (lf 8191210135125922136086) (lf 123709890961569) (lf 123709890961569)) (lf 1026915279751708679)) (node (node (lf 4093911053) (lf 1026938370838528086) (lf 4093911053) (lf 4093911053)) (node (lf 7047028805) (lf 8560145011103226118156) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 6789194540624220913696) (lf 1859755) (lf 1859755)) (lf 1035953267681312868)) (node (node (lf 92370185240710) (lf 1022439170734014478) (lf 92370185240710) (lf 92370185240710)) (node (lf 1071978771065127054) (lf 8191183109130111352846) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484317) (lf 8560118003799113007142) (lf 16980484317) (lf 16980484317)) (lf 981883680853491758))) (node (node (node (lf 11476885643) (lf 102260219002934) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 1022424879901212728) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977997) (lf 8560262109091584475156) (lf 123709890977997) (lf 123709890977997)) (lf 3342673)) (node (node (lf 118207768879251) (lf 1135019264605585484) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308705) (lf 7969669056758351577100) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132901) (lf 6493974574551758274586) (lf 130307766132901) (lf 130307766132901)) (lf 139647037456430)) (node (node (lf 4228079639) (lf 1144034160576233562) (lf 4228079639) (lf 4228079639)) (node (lf 6107537483) (lf 7674512145478718750734) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 936836688792485920) (lf 16980484269) (lf 16980484269)) (lf 6862999537914772619308)) (node (node (lf 11342766245) (lf 1022405086409916438) (lf 11342766245) (lf 11342766245)) (node (lf 981902380672499858) (lf 999920073085534222) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089185) (lf 990896383437815856) (lf 2089185) (lf 2089185)) (lf 1144016568389681198))))) (node (node (node (node (node (lf 1204357) (lf 123151745450030) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1022425977131155478) (lf 12416524453) (lf 12416524453)) (node (lf 52232775720983) (lf 675621311992741908) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 1044956071641022512) (lf 3514795) (lf 3514795))) (node (node (lf 5167521805) (lf 1135009369000722486) (lf 5167521805) (lf 5167521805)) (node (lf 101167217918100) (lf 1044959920468590648) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553499295962) (lf 6125012669280108625942) (lf 138553499295962) (lf 138553499295962)) (lf 3342681)) (node (node (lf 1253401) (lf 9298122895628379537484) (lf 1253401) (lf 1253401)) (node (lf 12416589985) (lf 6789095450437302304780) (lf 12416589985) (lf 12416589985)) (node (lf 1062975421309026468) (lf 7305631313796454940698) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 98964099989511)) (node (node (lf 4228046863) (lf 1035951067651424352) (lf 4228046863) (lf 4228046863)) (node (lf 1663171) (lf 6124994650483552600078) (lf 1663171) (lf 1663171)) (node (lf 1040495) (lf 7674701306558673305632) (lf 1040495) (lf 1040495)) (lf 810742498980167724))) (node (node (node (lf 1155205) (lf 138546787581998) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 124809334964250) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 6125039689778361270292) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 120960775290940) (lf 3277079) (lf 3277079))) (node (node (lf 1140973581) (lf 125352379449398) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 1022439174357893188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321435) (lf 7231844335302459260950) (lf 15101321435) (lf 15101321435)) (lf 3391851)) (node (node (lf 12416393365) (lf 1144031961552699476) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 738667308729532428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274597) (lf 828746997858500634) (lf 7047274597) (lf 7047274597)) (lf 117656804573268)) (node (node (lf 12013838499) (lf 1022407284762116108) (lf 12013838499) (lf 12013838499)) (node (lf 130306960662733) (lf 7010456380421731205134) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056403) (lf 8191327234213792120864) (lf 2056403) (lf 2056403)) (lf 981879282807242796))) (node (node (node (lf 598041) (lf 981883680853753908) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 1022418281489170468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103971162662587912732344344) (lf 6494001592850987663380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3408183) (lf 8560262135479863541828) (lf 3408183) (lf 3408183))) (node (node (lf 14026940557) (lf 1144016568389894202) (lf 14026940557) (lf 14026940557)) (node (lf 1126002723126591642) (lf 5534662810227242549260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212121) (lf 7674674279463350894614) (lf 123710025212121) (lf 123710025212121)) (lf 3539325)) (node (node (lf 119859250946186) (lf 1144040757645852756) (lf 119859250946186) (lf 119859250946186)) (node (lf 15503777987) (lf 7231952416195958210572) (lf 15503777987) (lf 15503777987)) (node (lf 614443) (lf 8191291202118238208026) (lf 614443) (lf 614443)) (lf 117656804851798)) (node (node (lf 125905692598437) (lf 1022405085873045518) (lf 125905692598437) (lf 125905692598437)) (node (lf 14966939847) (lf 990879888481452046) (lf 14966939847) (lf 14966939847)) (node (lf 17114783959) (lf 120957285400612) (lf 17114783959) (lf 17114783959)) (lf 9371954890327439704108))) (node (node (node (lf 1646761) (lf 1008905280631341108) (lf 1646761) (lf 1646761)) (node (lf 97318323159184) (lf 1044959919260631078) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610379350219) (lf 972858889278554132) (lf 122610379350219) (lf 122610379350219)) (lf 3195205)) (node (node (lf 1220629) (lf 1035930176930496570) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 7010429357724455305228) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 990900779739562006) (lf 123709622460577) (lf 123709622460577)) (lf 8925921326)) (node (node (lf 2214813719) (lf 1135024762164019286) (lf 2214813719) (lf 2214813719)) (node (lf 14027399367) (lf 990910674673270796) (lf 14027399367) (lf 14027399367)) (node (lf 893029) (lf 990888685782564896) (lf 893029) (lf 893029)) (lf 1144040758250029158)) (node (node (lf 1384489) (lf 1022407285298987028) (lf 1384489) (lf 1384489)) (node (lf 12396644407632368042000) (lf 1044913185855340558) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 210015244501054) (lf 8191327237512327004198) (lf 210015244501054) (lf 210015244501054)) (lf 102258474139694)))) (node (node (node (node (lf 1597575) (lf 138546787287086) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1022439171270885398) (lf 15637881001) (lf 15637881001)) (node (lf 1540282755513507862) (lf 990874391325884436) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3227913) (lf 8191210153817619808312) (lf 3227913) (lf 3227913))) (node (node (lf 112711552835723) (lf 119852807913526) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638441930791) (lf 124808529051708) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 7231817313704694988822) (lf 1826911) (lf 1826911)) (lf 3473755)) (node (node (lf 5972893719) (lf 8486529206778466173004) (lf 5972893719) (lf 5972893719)) (node (lf 104465954111648) (lf 8191048000041778364428) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805726957799) (lf 8191075029336124031002) (lf 135805726957799) (lf 135805726957799)) (lf 123154362794038)) (node (node (lf 10551960982613844508694) (lf 9371981942711529554020) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14698504331) (lf 7010438366023221690382) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 8560145022098342395936) (lf 8523735087) (lf 8523735087)) (lf 94563637575724))) (node (node (node (lf 1105927) (lf 98961684086836) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 1022413883174158368) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116066455) (lf 7010483405318030360596) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195173) (lf 1044957166320730172) (lf 3195173) (lf 3195173))) (node (node (lf 2214731789) (lf 1144040757645852726) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 1022439174492110918) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 990879889018322966) (lf 17114587355) (lf 17114587355)) (lf 3457393)) (node (node (lf 14564139161) (lf 119854821228628) (lf 14564139161) (lf 14564139161)) (node (lf 918844288368394372) (lf 8191093036038052151308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 936833390257602586) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 126452897726548)) (node (node (lf 1351717) (lf 124803965485068) (lf 1351717) (lf 1351717)) (node (lf 130306960629901) (lf 7969687072256372719630) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126035161941164210) (lf 8560289137286418513952) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94566053740588))) (node (node (node (lf 1253511) (lf 1144013269855010868) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 1022435873675477028) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709622509721) (lf 7010555462912068419604) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277113) (lf 999920077514719312) (lf 3277113) (lf 3277113))) (node (node (lf 1204243) (lf 963872582892437562) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 639588116927201292) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321433) (lf 936831191234347030) (lf 15101321433) (lf 15101321433)) (lf 3441023)) (node (node (lf 2214813709) (lf 981902374564741206) (lf 2214813709) (lf 2214813709)) (node (lf 1646665) (lf 972854491232043020) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 8560289133987883630618) (lf 1941707) (lf 1941707)) (lf 1035951068658057312)) (node (node (lf 8412526037914533249156) (lf 1022418280012775438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966907023) (lf 8191102044336818536462) (lf 14966907023) (lf 14966907023)) (node (lf 66527500640313) (lf 8191291207615796346916) (lf 66527500640313) (lf 66527500640313)) (lf 1135001672419835948))) (node (node (node (lf 9597722763) (lf 1026919679140855860) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 1022424879364341808) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 990896381558767636) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 810731505810817156) (lf 1144016568390189114) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 8191020978444014092300) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 8191291199919214952470) (lf 1876195) (lf 1876195)) (lf 112159246352430)) (node (node (lf 2214780943) (lf 9371954915616207143002) (lf 2214780943) (lf 2214780943)) (node (lf 14564270277) (lf 5534689832924518449166) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 7674674284960909033504) (lf 8389501005) (lf 8389501005)) (lf 139646903238776)) (node (node (lf 7046766631) (lf 124804502355988) (lf 7046766631) (lf 7046766631)) (node (lf 15101206673) (lf 8191210130727875624974) (lf 15101206673) (lf 15101206673)) (node (lf 17114783967) (lf 882802288551755824) (lf 17114783967) (lf 17114783967)) (lf 8053506094)))) (node (node (node (node (lf 1335443) (lf 119854821228590) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 1022407285701640218) (lf 3959791659) (lf 3959791659)) (node (lf 122610110881991) (lf 6789095454835348815892) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 120959030247484) (lf 3244301) (lf 3244301))) (node (node (lf 7527046280383705464964) (lf 139646433132598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1396149973103861798) (lf 127558583386172) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 69825498701911) (lf 990876590483390486) (lf 69825498701911) (lf 69825498701911)) (lf 3408225)) (node (node (lf 3825475609) (lf 1135019264605880396) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 6789122472035066576908) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 7010510430214329516058) (lf 135805324288167) (lf 135805324288167)) (lf 138547391594550)) (node (node (lf 1318945) (lf 1144040757646000230) (lf 1318945) (lf 1318945)) (node (lf 12248998395249496195084) (lf 7969669057857863204878) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047094321) (lf 990899680899006496) (lf 7047094321) (lf 7047094321)) (lf 837764094328520748))) (node (node (node (lf 581639) (lf 8264979113515059462196) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1022425977802244128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076770979996205891734) (lf 8191075026037589147668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375405) (lf 990906279982137406) (lf 3375405) (lf 3375405))) (node (node (lf 5436088337) (lf 918836584202731578) (lf 5436088337) (lf 5436088337)) (node (lf 11584834534455803985946) (lf 1022439175163199568) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690018385) (lf 747680005542428694) (lf 53332690018385) (lf 53332690018385)) (lf 3252619)) (node (node (lf 745499) (lf 1035951066443415636) (lf 745499) (lf 745499)) (node (lf 1026932878649892996) (lf 6789194529629104635916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 1044919782925107226) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 9060679764)) (node (node (lf 88255274414891845003001860) (lf 1022431474018287628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132620) (lf 6493974567954688507918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991285) (lf 7010555471708161441828) (lf 991285) (lf 991285)) (lf 963864886311043116))) (node (node (node (lf 1253509) (lf 9298122882434240004148) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 1022413883576811558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311374549144) (lf 8191147083631627206676) (lf 119311374549144) (lf 119311374549144)) (lf 3440955)) (node (node (lf 12013707411) (lf 9298140900131284402234) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 8190993956846249820172) (lf 4094074925) (lf 4094074925)) (node (lf 15101321377) (lf 7674701301061115166742) (lf 15101321377) (lf 15101321377)) (lf 837764097616855084)) (node (node (lf 4093861901) (lf 1008923972329013334) (lf 4093861901) (lf 4093861901)) (node (lf 7047028807) (lf 7674701295563557027852) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 7010510433512864399392) (lf 1958091) (lf 1958091)) (lf 123154362990688)) (node (node (lf 30239724216359) (lf 1022431474152505358) (lf 30239724216359) (lf 30239724216359)) (node (lf 999913480043151502) (lf 990888684574605326) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056379) (lf 8191147093527231856678) (lf 2056379) (lf 2056379)) (lf 837768490630152238))) (node (node (node (lf 10403045515) (lf 1135006070466347060) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 124809335144496) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 8191291198819703324692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391821)) (node (node (lf 1237015) (lf 1026932871938080844) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 6124994649384040972300) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1044956069896192022) (lf 1876069) (lf 1876069)) (lf 138547391594542)) (node (node (lf 6375612431) (lf 9298194960918998990938) (lf 6375612431) (lf 6375612431)) (node (lf 15638143177) (lf 6493920524759159963662) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8560118000500578123808) (lf 15906676941) (lf 15906676941)) (lf 837764092583591980)) (node (node (lf 3825606697) (lf 1022435872601735188) (lf 3825606697) (lf 3825606697)) (node (lf 14430134419) (lf 7969930266636251168782) (lf 14430134419) (lf 14430134419)) (node (lf 17114587327) (lf 120958090706992) (lf 17114587327) (lf 17114587327)) (lf 1008908577555300398)))) (node (node (node (node (lf 106501) (lf 1135030259721961518) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 1022424877887946778) (lf 11611234443) (lf 11611234443)) (node (lf 119311441649815) (lf 990876590349172756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 972891874627551292) (lf 3277077) (lf 3277077))) (node (node (lf 3154255887) (lf 1135026961187029046) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 1022425980218163268) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376087639) (lf 6493974572352735019030) (lf 6376087639) (lf 6376087639)) (lf 3359079)) (node (node (lf 10805780631) (lf 1026938369496236116) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 7969714092754625363980) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7674638252865355120666) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1135009369605242938)) (node (node (lf 123156108083344) (lf 1022398488668962828) (lf 123156108083344) (lf 123156108083344)) (node (lf 121509793849485) (lf 5903651735997144842254) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 990906277968871456) (lf 2023651) (lf 2023651)) (lf 9371783753541599313964))) (node (node (node (lf 1630343) (lf 918833285667848244) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1022439171941974048) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 7010501419716539875348) (lf 66526426882133) (lf 66526426882133)) (node (lf 3359023) (lf 8191327250706466537534) (lf 3359023) (lf 3359023))) (node (node (lf 11879456911) (lf 1008908577555513402) (lf 11879456911) (lf 11879456911)) (node (lf 105015911211163) (lf 1044959922616074328) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315920) (lf 7010555464011580047382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375485)) (node (node (lf 120409073868939) (lf 1035953265466703956) (lf 120409073868939) (lf 120409073868939)) (node (lf 98531217821732469624815622) (lf 7969786150348663422988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 8191210137324945391642) (lf 893003) (lf 893003)) (lf 1026938371845161046)) (node (node (lf 99517413499043) (lf 1044959917515800588) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027382927) (lf 7231844330904412749838) (lf 14027382927) (lf 14027382927)) (node (lf 827477) (lf 7674674287159932289060) (lf 827477) (lf 827477)) (lf 981879284820557868))) (node (node (node (lf 1384593) (lf 9298140896832749518900) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 1022424878693253158) (lf 3288719405) (lf 3288719405)) (node (lf 190221820584010) (lf 990893083023835156) (lf 190221820584010) (lf 190221820584010)) (lf 3244349)) (node (node (lf 14161207443) (lf 1008908579166224442) (lf 14161207443) (lf 14161207443)) (node (lf 11658900734477227950124) (lf 6124985642184786214924) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101305041) (lf 7305793441184017317910) (lf 15101305041) (lf 15101305041)) (lf 94566053412869)) (node (node (lf 4093812749) (lf 9298185951520720978006) (lf 4093812749) (lf 4093812749)) (node (lf 5973352521) (lf 7969876222341210996748) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 792721499374354464) (lf 2056363) (lf 2056363)) (lf 125353252028516)) (node (node (lf 1035920284480454790) (lf 1044959917650018318) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978770662473870) (lf 855761998687207438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139105000063196) (lf 855775192826740774) (lf 139105000063196) (lf 139105000063196)) (lf 1026919677798285358))) (node (node (node (lf 13624369291) (lf 1008908577555300406) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 1022431476971077688) (lf 101716973740197) (lf 101716973740197)) (node (lf 139103322218715) (lf 999920073488187412) (lf 139103322218715) (lf 139103322218715)) (lf 3424599)) (node (node (lf 83573018345606) (lf 1144026463994544204) (lf 83573018345606) (lf 83573018345606)) (node (lf 1564857) (lf 990874390789013516) (lf 1564857) (lf 1564857)) (node (lf 128108474179749) (lf 6789122479731647971354) (lf 128108474179749) (lf 128108474179749)) (lf 1026919680013271092)) (node (node (lf 6375563287) (lf 9372081016405773746266) (lf 6375563287) (lf 6375563287)) (node (lf 1679563) (lf 990873291411587086) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 972865486348320800) (lf 15906480301) (lf 15906480301)) (lf 810742496564248620)) (node (node (lf 11879653543) (lf 1022408384944848918) (lf 11879653543) (lf 11879653543)) (node (lf 5973385285) (lf 1044956069359321102) (lf 5973385285) (lf 5973385285)) (node (lf 2072801) (lf 8191210149419573297200) (lf 2072801) (lf 2072801)) (lf 112155823800366))))))
set_option maxRecDepth 524288 in
private def p25218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c2458c81531a012c260a6815916113b4e20a85ae9d8b086417182b29d87190432c463f8d9618fa35dc1b314911ade0f48a668c1f1adc307804a8c471aec311461d8d7a187235cc2990d9e192635c86489d7b032c03446479cc6191a308c04b0c221a12757c0c100d1051e0978068828b051c00881449d1b17542ca83890bf216842394e858332130a73ac27104de3b7241cc4c30d133a14344467f8d7219fa364c6630cb91a8e35886a28cef0b9c15946539d8620e221cc4390aea21bc2df884c887321dc21c87870af23b4a21cc45510f210e441c86770d7e1b2c329845510f210e473a88388d37128c2f144559e0a1152345ce8d0d7d19de2b285db0b720b4c43785790f0d182676a85628c0b18243648efa8b0703e414d44398fc23c54302868b0872217409f858308d21c1433b869b1d5e21dc2dc886f0aee15e442180990f0e022416e8b509d5f15942c1857b0afa15d442688430f0e21bc190808907360f8c75e469b8d1610e442e813d027e160c23484711d8a1a6c38287091daa160c7568eaf0f0e385c12f8dfd01e60c34418cc6f02b6362a34dc68b1d8a160c21c885d08d21a6c41882bd0e0a1c2409e813f1daa11bc2f085d70b5e164c2e5483190aa1c244188efd01f2336a34dc4ab0b0510e6345813308721a6c78acec50b1e10e436685e89cb70dfc1d8468b88723b142c785e90d9a18143458e5b1e12217272dcf070e0a1c2472d847f10ce21340cc8ec50b1e160c21c85e90d92182434a84c1087a12ac42a4e5b8bae395c1638e5b04de09c47714f0b8c22012a72bc5d70ac208841118e568c9b1adc32646518d261942784c13708c13c0628c85369dff161c2f14edf8bae16b413782711dbe11ea2c1c5831de317fc78346c18c0a1b02740cf030bc51c1e778867e8b07160c42e81371e0e10e478085fb10f2161c78185e88b07219c0cc8f0708721c14784848110861c0c2c18787013202245918f01060a2d6a381c5d7027e0e3c7408f0e8b0708747848f070902210c4268f0b10ce06642eb87090e0a3c542d585ad04de09c400e8831071a158c23d8583057a1c0c2fd88788e07219c0cc84390e0e1c0c2f182f30d923634304830d06161a546ff8eff1c1d3c5610e84390bae1c2438282c7058204f423682e11daa36642c185f510f217ae2f58f138d92182434a8f1187c6130a787c5d7044604fc1634f0d80c201940cf4f0b90ce066478384390aca15f42ba878710de022419083e3073619dc302869709853c264338199087236ac78083051c8139e62eb8e789e0f21dc782c5bb10993c0e366869b8c0a1a2c23046078c0e1a6a780c7e105de20c277fc1f70986130405c835f02363ae60258eb9054d3bf606d81049df720c477cc5871d253bbe21e840e88ab17ec43b445188a2019422a44399df221547778879093210e277cceef10f2165477788790b8e123c77bc5d705ee17e277ac09d07b510e62fe8866886710e42d084329de7163c17885e49de31ae4367438b87160e1c00e4eef8946215424785d70942126c42e886707120fcc426847308fe16ec43b458b8b161792776c20d0a6d3bae2788593069617242914ee986fe3b32773c20303fa140a0efc4f109ea077a348c6070d213b96361868a9dc70e3c76f4ee180fe04f476fc38d00393b761c2838100393b6e2f18e839d061a2a76cc01902850c6e2d7807f0636038c00e4ed78afa0912350c6a10d9d3b5627984f500393b4e2dc886e8cf31ac433c4ed19cba1aaa767c56d0d4e166c31f86cb0d553b362bf8eac9d97161c2f24ec989de15d42814ec789de15e47564ec585e220c2761c2e710613aee75d86c88d431ae435046a7842a097c12b45558ab2155416045498d4e1522760c3e10b393afe09180fe9d7b129c4334ebb8d961afa320c6b10c81077601e81dc854b0a940258eb98c9e184635486109d6f00ac0fe81a3039d03661f9847481af036406b85ae9d6b09a416044198b4616b42184413882610642d74da99d6a36a41b08d9c9d6b0d8c1af8da29d67068c0e64d999d5a158c2ea814a9b2707fc0fe82449b2336441a983511b2536466cc83591b213ac60fc81f51aba08f46a84eaf8282175c7514ead8bae08742b14eab8b263aa61bf85629d4f03540774ea583ee0a8a751c14102860afc23885628853035409380ee884710a421185ae9d4300fc1b580689d3f038c01380f09d3b13c42e985c50b5d3a6e04980950afe0912049c027012518be35e862e9d2f07f474b4e9985fa0c1c6f64e97807a068c0f0466f8d7619ba74ac21d049609141638071018a0252749c2f30bd93a461ba80689d1f034c0794e6d8baa129c7364e8d8d96194a745c2bb1d1339942f24e879ce612fa742c6cb0d293a0e30286cc9d0316b423d45358a6a11ea73fc5d7043a0b1232ac6550cb6181430386cd0d22178c2a18462846f15cc11b4e7d8afa092273dc2690515140627785009cf30b142a885de9cbf175472f4e778ba215ec2ef4e7585da04d41688217056d04ee09d82ba9ce7397434a4e7181f2063a737c5d507e612ac736c38908e539ae2ea83f309560e2423d4e698bce399e15a8e658d9a398e3618654846f022411b4e6186e214e217dc24505f60a1272fc38907e611ea353c6c30d4d397636586c89cb711e42d682c69cb302240b14e5788f214d61fc83fb003914ce29980670a69) (q (ReplayFast.packedGroup 6 0x3cbe2eb8f2e9f8f0fc406083de81fb005c00880fd1f8d406e06b900ca0333aac1a6501781be03742d7501580de02ec0515013802e3d92808c40101a203b21ddc3bb0a9e0eca1cfc3af073e158a807c26f04420b1a806c12501e119ae30a866a8cf719ec1f34ea986660cbc2bb8ea8a017007c0598602a013145420e834c99d315442b083b690971004188832287bb039c13d84010512212a1ebc3d707b91bee01b803319d11bb62c885f88dd31bec37682e70dd1401e06683f0a00b0ea41f84f258b2a3c92801c54b0aae0eda3d2d003088611043d250038f5e10f43db5001825a11627ffc0db1d7d3ff62a7856104893fee2be85de87570e741d585629ff30454068840901f53fde27f83329feb03842d74ff387de11627f8c1a7039d3fbe27f853a9fdb139422d4feb81aa03c27f4c5190a713f9e617815f1af13f9603880949fc701f40a141db852606840ed4fe18da21792732c5e51cca0aca7efc073018e02527eec205039d3f6e1c58fb29fb3081c0e64fd789fe0cda7eac3f308693f4e2df85c10b6621327e8c0ab0152358a7e7c0b7015a2eda7e6c35f15713f2e30a860c9c0b359c701ce05097a380a7e4cfc910f2170c4a44fc98b6a16dc4274fc79e5a10d2358c3650d613f160d081b49f8708f40e64fc18bd239cc2614fbf85ba15c62b885da9f7b04a407a4fbb80c2067a7dcc271058d3ede061809a9f6b047c0814fb38b26158a7d8c07102853ebe03b81429f5b05ec5de4fab887a13027d4c0e307fa00540a1456f8ade176a7d3c0db02013e9602e80f09f47164c2e4834b0a353e861bb853a9f3f0bd42c785e89f3b07241454f2f84d23cbc75a464d83b2160a321c6430c9a0a9a7cdc24b075a141a7cccf2f058d3e5e2e485ae9f2b0fac1bf8f518b263d427c9c5950bf13e46037801c85f7072417d82c09f1f156475a4f8d823a03fa7c5c269058d3e260e485029f0f09a41614f8584460b127c1c5250a393e060828efd01ba0b0a7bfc0671efb018c22d4eef81f23bba7bdc56104913de607c840e9eef017c031819e9eeb07646ef4f738256067c02f82ac8c1304fc09e82bf0c113dc60308330863717d42f8831b1d593dbe18182c09edb01741f842b5826a0ad27b5c269050d3da618185f89ecf33cc0b78bfa9ecb047c07f4f63839215e42834f6180ba116a7afc2f71ead3d7621e85e71ce613027adc21d05813d6613485ae9eaf087475a4f5580e6024a7a9c1bf04892c261c18b089ea30d2c1ea4f4f862e0cba383c707081d3d3634884608a43146c290854b1dce07740d185029e97184c192444d840607721a1c0651cbe0d0c22686c30865117e772845e9e930c8c330804a9e8f01ec1ec4f458aee0cb42804f438aea14027a0c07701453cfe06d8f3d824203fa79dc20f0a711a3633f868c8c6b18d43064ecf83920a12344c199026e1a22758c0fb0c46180a74dc0db02813a561f5837f07a939660cc8e588d13118434484c088ff0e2423f84729d17032c0cf4b0988fa11ca36ac45b07ed1b2e132826300d11b0e06d80fe87ef10cc21883f701fd1af61068538881b19fc20643d78aae0f5a358c31306991abe1be845e8d53175c74a407b807201ea353c25f1d9d14d62ea85348d4b009c74d469f83f63ac234ec2e71d151a4e0ad8b088d0f162435341b7804606da0dac02303690c960128324864700941914327804a0c9a045c01f011503ee01980fa81db008407640a1806202820edc03503b50ca601283288373008c0dc433d806e0cf219fc037067d0cee01b833a868300dc1a046298d8618a2339c6cb0d3d19a635486688c631aa431846638d5219ca31ec6630c7918b634e862c8c571a74315466d8d621aba330c6610cd919f633086868ccf198433e46458d261a9231ac6930c8918ce34986348c2b1a4c31940038d7a000a309c6bd0ccd012e30a804a8c1b184c025460b8c1a012a301c60b0095000e30180028cbb197433186d50bd93afe01d8ebe9d1b12bc7464f3983fa0772773c4ef1dcd3b5e10e8ed69dfb00ec77e40d98baa036275ac5d71d693ace0fe8eb2885300a42144ea780523a9a0f0c03d03c1079601e81e4869b00fc1a645f98ba617e20f1c03d03c5073601581cc88ef175423b44758baa11d2164c5d7059111ee2ea847a88e7175423944798baa11e279bc4811ced02660138098812b009c04a41ad89ea06b218ec4f3063903ce01480f281e300a407840ef805203ba291c4f10a453a3e0148e8e820300ec080410580760412081c03b0205028e01c80a2812f009c04b409b804e026a07fc03b01fd03d601480f48a0713bc281450589de1412290c4f10a41147e278851e8a3b13c428e451b89e2146a0e5c02b0395074e01581d2839f00ac0e741d180560742198c02d06610cbe016832e866b00b419a4333805a0cca19bc02d066d0b062eb82c08587175c16142c58bae0b12163c5d7058d141e27785068bbf17442ef400d805600320efc03d03bd3cd617a84a31e5101ee051807900f6158a799c46902893cc61a684f3063216ba797c55d044608842d78f2d87ea0fdc00e4f2b9ba637a41498cbc9e5316342f64f27829a05645864f2586fe0f6a006c051001a073a791cbbf194e05ec6824f219a1a32bc0bd8bc69e3f002400581429e3b16340ec850c8c731ac431c4f1b82a6285278cc49d08c13c5e24e85e29e2b) (ReplayFast.packedGroup 6 0xa1c2ae84f5048a3df40e7466b8252116a0dcc4ef0afa1ba4123855d0b5613d4030806500ce06e43358249048a02540e7801114d303c4143466b80ce019403084ef09ea0c34519866b1f8642a44d280f101aa1a7e0ab8a148cd728cc2ae85ab04960a147f28fbd064b42dc50a41b98dd20dcc1b48377069e019c27984ef0afa298c123855b0aba16ac27a8391076a29a414381cf048a0c3451a8a3720c228ac1888a41044e1a7c27c81b90cd60c92534c4f309de15f42ef86e914c6156c1b983b509b60ddc033806500c2091c2d584f51f7a0a147e18a69033e0c3a53fc0b90156275a534c305215d298e1b783328dd313cc277857d0bbe1ba41998067048e298c27884f503c229a41868a3094d315f42ef82470dd2298c2ae85ab09de13d4534824b14fe081454dc287039d29fe27784f321ae0ccc1b8830d21aa28ec2e78a4094d315f42ef86e909de13cc8414a638aba13bc279908304911ba62ff85fb20e20c3418285ab0aba0b042be8245049213c42778533048e177c27a90dd050e073c75b806703ce433c3748a6314d213c4277853314fe42944fa4a7f89e213bc2998279152e2a2c2e784012125298e5408a9104f227da374d0c509e213bc29986e915022acc55f89f714c629d454d83610172044c01a828f1d491ba686284f109de14cc3748a6994d22a1c2cb8a7e8dd313c427785330236422c5548a79153a299c55c835b049e1ba414790d0a1bb15f42ae824921b7030c86cc125033d434605c8ea4a0e313c42778533048e13d45188a3b146a29042e79085212641c44f290d121ae078486a50d7823a034c07850d5945a13c42778533148228c44fe8293114e149c456508b89de13c42e7908a90e7149c439482f852620ba4f7d0d513de09dc4f350d584f209ec52450d394b609e44f45085946628c42d584ef14560a1413b9084a1a3018c0e280f4a19f137c80250cd951e12f45484247848e432e27884ef0a6543261d48094a18f07d40f78a429f973f2c0dc486586c20d74550486389de13c443388630a522192861d0c302b605444f150c393de053450e42478616091a85cc0af016e26da854ca33134a057c4f242478afa157412383090489420e1d68334924324844914247848e15f42ef85530ab6420c14190a909be430c1d480c7200a3f9404a8065002201bc1ef84850956040417f90b9218e27440ad89c0a18f05a40b7817519194316010802513e1430e2ae8309049142a618490a8a18342c44d7815913dd42c60ad90b0a153420c14190a8a17f00240268094a167154c2ad83d4848f15f42ef855d048e42cc1848245217b0a0c8415079957212f455f4247807e157427884f309be0d9c1a69005049609240158207019a091c83c8068a177296c0ad89e8a173285451990b782aa279285acd9303c142ce18490a8a16305744cf50afa15e2902856d09b214612f40ad8a909b5336a4851836106be2afa854d0ad215242be51c8597145d42a685490a2a15b29048548ab8a15742ac53c81eb14cd42ae0fc81ef14ad42a685290a70b2e056c53550a782b62a5a852c9fb0b2e27aa851ca8f02b627d2850c5530ab640541ed509f80de028a84ed09d147628fc25b8a38a13b427455984b9156d427625e84bb1579426e4fb84bd13e94266097836908b527864f9840913c1425e09280f4a12b18ac32d509389de13c4848c9410a4e2512847c8fb11f214a447b508d81aa03ca845c8730a4e21ba844c0a71e15421e753804f11a1421627c886ea10713bc27a9062930314ac2968980a103004404a507f89f228d283ec6690c4d41ee01b8033140d41e60909076924313bc27889210a52247a83bc59f0b5210dc1de8434a0eb28f455a84bd157541ce10481cea0e328d42008a3aa0df1244230506d89de13cc19946458c8a1832835c3a106da0cc2834c29313f9234601488d0a0cf049c07a5065937605644fc5005818e401231ac63504c1091e09780690416081c1235063840e073a830ca31145609ec4f24aaf955e2af42048a0e91a303540388ed49197127424988ca9193232424b88d09e030dac78046118c22111a752c60d0ca23a9282fc5790a014176091841f06d2115a780c2031e01416e1898332885f0e241ed4427884e10bc2d750598402078282bc0c5012541560e78eb704121472829c26f04420b0228dc523089a146a689c5070412140261ecd13164e054c61e50518aee0cac283504f8afe092a826c13f1f09412e0948ea69b932d4c6e4822b1bf139ce2218e730981412605e8f409dbf16b476f50478ac2088411185349e5f17247974e57823e0402164c5ad08ca11bc72b82c8a08b0d2c7d190390876148c75f82032087005c0ee50418242040a81fc05d01fd3bde2ca8ef69dbf11ec1c78edea07b0fcc218503b837e1de281cc34b0b9210c281bc579049140d603882c49d5713c4755503381f23332818c4a5161140be2c3856b07c61662816c2450496099404a502b87d6396a17dc5b905f539c61798e7085f70bec81182d50b621fe2811c5690bb5208e81186d08ef309a473d8285024e03c217dc5690bb60b742d8902b04d21de4411821d0af20bea815c5b10b7a1f82814c49b0d6b1b4c3038e848c7b18f435a5027849a09240df821f0039409616a85daa04719b42cd4e739ce6178a810ced10bc53e262bc8f88a03f1fd480ec2e70fd1))) (q (ReplayFast.packedGroup 6 0x13dc626833d1be23fe46f78401021200cc01090d10022001c13a826d03924044143861f0cd23c2c19480a507223a8404b812b167202bc6af511d867a37c47fc8def189a0424019802121a2005c0e7827504da404430f8f0b0c4a0a1a885d10b1bf1189600380a51d4204ac6af80b70152435219ecc4d0032189c19e8df50c4a41f62048109002e0c44200861b202209d40e784f7064e1874332461b8812186c30ec66f06750cf6313861d189a0ddc7fc8def067a03dc0058007002e0294034812f03ba3caa19ec31106ee0424019802121a2005c301866f067a42b422d819d0cc7441c6af433d81ee04bc79581e10a120cf2313c3511ff237ba30ecc4d021218746fa8ff91bde198c83e8626a2370f0c5e846278622033c31346638622033c201862781f6189c331833aa18f188c07d507d8816431c2284ff980323fda30ec01700321874312cff71bdd18767fc86250c3a042483e901109ee09d40e75119821200cc868801106ea0dc46f98def2016212c59c507d88020c447fc907d064d43468688de903ce07b48218dd2a22f04b4776511182e6357a28bcdd30a2e0782868d0d1197a0c2c8885115875a37da889c011012544466af817105fe37b2887c51903c1441688283cf21d544360ee8dd2a2170f3c5e8510988d2121a883c159218a2ce2882c1731bf1440e188833aa2030dc419950ff86d60d3287ec1cb20be073a87dc1531672030c87cc3ad012943d6097837708ad43460f390f51bd2048486850f78186025287ac1fb1bf6079c00b81ed1ba607845358a6d0a2e405a879c14d1abd434686882aca1e3030c04950d194d629b480b80d301b6346c06e828721a243be1858d5ea1a304840b690d1085a37e2876c3910726025459c50eb97a243a60b78169197a036c68d50e788020cbc6f750e586260d9419750e38b9e437a870c5c709623e4a86fc30b1bd143761a9833aa1ab37cc1df8bd0a1a3059c0818cbca18f133c6fc50c582de42ee80a8bd0a16f01bc05d80949f9705b40b98cbd1f96346a858c0710d4906de06a81b6a15b001c0058068800b00140048068a14b035c078427f84fe16ba851c3ad065d3d2601b83111e91424e1ba84df07e1421613f81cea0e301cc03a8562a0c30dcc091841b08a53fde1b88ff69fdf018c0814fe98622142c19e4fdd80d60e4c0454fcb82463e9a7bec0bb01253bb601380c300d10c8e1a8831106760c8c3098670862f0c5c19a43c987920f442b1484b869e0184332884b07220252752c06300ca3fa2374c1ed0dd13a461b88fee8ca3132c0cf41e98c1a19441514101884a037c08041b7825203c20d0c1e9034206da6d4c20f040e140a066c0cd1d212b66012835b1e151a4e3498ad902a22b92241c48302ba05444d14d93943a05448664a8d957e12e45624a6380ee3b5250eca25097a288a50cca9702a228a2432c55d10c927be4f78a4714f609f44f6493f8152275a432c24b1d6e0922431c52b127d1ba614782a28d6f149c48a424789de13c4436852b10dd07ce4328aa906b22ae20dcd0c70d6e295202dc1b92196016c0f98863048e15f42ef8a1902a2433c3744a19945228642cb90cf14451ba654b8a8d14d5091e43185ab03e615f42ef90cb0372091c11e828521861ba47478a1d02ce280a431c1f3219606e4123857d0bbe157412486e9090728740a789ae83e715742be81f30906092c1028248890715f42ae81f31b26079c031805f00a213cc27785df00b60ccc86581b9032e3f94468839109060ea4862845b10c6081485190bb1b5242b405b8035214a044433dc60f0cf5218e03180510aba285c365824483e715f42ef824703e601344318fe509023c7a431c04f001615f42ae85ab09de13d41258a69039d07ce277857d048e15742d584f514c607cc02e80c50496073c7f5828683e715f41238a630bbe016c86581b90aba285c0348ea51fca120c11e85ab050a23440f98a7b13de218a0f9cfe5075223440ad81f313f60d844fa4863952e06644314ea5820e15f412384f309de016c19990cb0372157450b85ab09ea092c0e78275050e035408e81291daa01dc54d870113a205bc501470182ba26fc4d989b9133a0d8c0fd8700953729ec0ae89ac942f00ac013824a80b7432c0dc82470afa177c029805b00c20194033834f142e298c1138a9b152e29ec0fd81171d4a08f40388fe511a2292476a83ad075243144f780db15162a3c50184f9016e00cc7e54ea59fd6430254dca6302b607cc7f590b08e0300942e7803101523ae20f9c5ab09de089c11e8fe511a20a144f383ad075243144fd89ed13ea27c40f9827709f2045c05b87011f95298e2ae85ab09de13d4124824511a22a6a50bc06500c2432c0dc857d0bbe15748618a170492298c0a88a2914323a9451080949d4b0ea42cb8a2294c7018454b8a6b14c602541d48a8d8b2e2a3a531c065144300440784a1b9e16173c32782a6942f06e486180652196091c2be85df0b561ba450e814f135e08f414280f48dd31ba486185ab09de13cc0ae8151134628a411e9083050a285c50f8fbd04ee13e451285cf10dd1ba653d8151143517365468151144106e627784f103723a9477682470afa1ba42ef84db1d4a16ac0dc866b050e3adc1868a3109e613bc5318a35148217348424eb789de13d47ee4ea589de15f42ef86e909b606e433585ab048e) (q (ReplayFast.packedGroup 6 0x43e41c88bd11bde00c4785860b0c3e184c19480ec8c4703ec06d86119a3643cc62641b581f631347a4861100ca06d46f880fb01b6346c0748dfb000e37d41b18c4d0022005c1b68def0622054c59c884b0cde188c312833e8c47001c6fa81b51be202942028df907862f440548d5f09aa067a308c6111be506d607d80db1a3631340a98f49167240541b381b4888b02b46f9424d874237da07dccbd006603a46fd80071bea0d8c3308c4d0042434400b84451be210241268d5f0c4637bc07d80a50c06189e33783410c4b142c8864623800e37d420480e91bf60d8c3308c4d08020c4483e8db509f20c9c309868321c6112207dc0fb1be60db46fb84e107420fc21bcc3a5012903ee0748dfb000e37d43308c4d00220de407d8517967243e46fb40fb81d237ec0038df500660d8c33090d1019e005c805862301f6077428b437980660d8c01090d1002237dc87c8b3901663c2c342819f096a438c225424d9bf637d41b1801102b218941268b391bee0de403090f8888b32f4008844500c20d9c1b28df31bde43b430880071bea3134200803301d237ec1b186610042434400b8f0b0c16187c309901106530ca413a84f709f2073c6da461181663bb2222ccbd006603a46fd80071bea0d8c3308c4d15b2100c12686271abd093601090d1002200640a681590c4a346c59c8df71be6093422284bd0c21189e65e8c4d0cd2346c0a9817b0c4d19a665e83051bda061c3344ad9997a2b646fc83cf17a243a40bd81871abe346c6f68df7099611a479982f709652b660b9817f0312357c68d8669a0922f421abc3bd079e06d66f980ad17a1001e0038d5f036a37c48758d5f079e37e40b98cbd083e3f2a0dac0071abe06d46f9837306ae32f409190ad018243aa1abc0071abe06d41ab8df28c4b056459c8df709a3031c864435782e643a488d8df8836b31340038d5f003206d403283571bde056459c90a31bed06d60038d5f036a42b41b78def06af00dc86880e91bf60d5c3308c4d004202dc301866f002e07747f48dd2836b018462681b51e9232f20dac0071abe441c62640078016001c0968669197a06d46fc84d10c4a01a405e8bd1030e0c146f64625825a3eea0dacad91be219a465e803301d237ec3128df306c204b43308c4d0042434420581b506de37bc188833b0cde3cae301900b1ddb02b431341b58016001c03480bd03692b663348cbd025a002c003836900d202f45e88ad9031237e256cc369025a105c26884588cd3313426ec0db1a361374331c1531671137609680c31bee13740cf462586e61892330cc4d022637a408890ee8a2f047c0958f2a84ff10046f78df706e2428a0dac18917a103a613f8db5189a06d407480eb0cc619a459c81531a3637dc06d80e301c232f433085171bea210626e812d08b5145e33080330042434400b801914d629b420090e71bde0e841998df309ee02cc1af85af0c1618bc0d085168cd3004400580c3012a19a46fa8401222a37ba334c377222d198e6af814d02b2346c59c80db218a32f230dc0c707523f7c35244458802439c1d68dee836b31343348f49197a06d4331424d814a02dc7f283a91be506d662686691e9232f413f8db51bee06d4856824d1fba37d2126c0cb1be60294084803300424344067835f1e16187c076827b21bd06d6626827f0cd23d2465e8eed167237dc08480331b6a008486880cf002e04b40958df51bd20a3413d80ed0c3e18c412681b51f8a00046e98445221e37c2222c3550c350936868808501123c2c56c835f1bde37cc1d084e1108211144214243848615441264eed821236d486880cf0022002c00b8eed0186024c09582271bd209ec076861f0c623f148864f498016036c68d814d02a6357c59c811f1dd919a6030834f06d60dd41bb83711be237cc6fa8def022a198419e8cbc8cc30ddc6fa83711bde0dac6f8831106ea37cc1a78409223219bc86e433d8042434400880db1a36054c59c9015012a2f441c88f4884ff313401090d10022002c13f8cbd01b6346c19e86611abe047c3348ff302a62ce46fb8eed0186405404a83a921f60dac5e883911be637bc6f88f49815a3d227f9c11f00323fdc6f784011bea37dc1bb8fdd89ba116a334ca6b14da04540898df51bd2405c21090f48cc309fc65e80db1a3605346264627a1762ce219ec27f197a0d3c3138df11ff237bc1ad83591bea37cc091841f1fe642b213fc33d1be23fe46f7827f06b637d41ac8df3077a37e41b591110c4b04b406590ac84ff0cf46f88ff91bde0dac626810900660084868800b002e006431290090cc20174052860f0c2e09fc8828d5f1dda032c05e8b391be62f447ee822703961996136828684ff00440058007002e29ac53690f51e5a09fc1564661800e3a8409691051abd189619e8df11ff237bc1b58c4d002e37d4200911d09ee19a40e586251bd2447c27e84f708020dac0848033004243440678011003229ac53690930652199430986610c461a0c30586212022435411d80952032100c07d82a10891435659c80b3014e4352849c0110722025459c83931bee424c6f9511f88020424019802121a2002c052804b0cc20ca489086628c4b13dc084803300424344312804b0cc20ca41c8911f22470174156512180ba3bb40658b39072637ca88fc011000e3a8404a812b167205646af4669a23a) (ReplayFast.packedGroup 6 0x3fbe1978fe99a2614e42804fdf9fb6019c1b881cb0a053f762818e610a0d3f6e2838d130395117e78b849d08be1b327ecc071013129a61348a6901aa39ec7ec828694d309a43bc81cd00c6081c5344f5384363d4a7ebc2e5112d3f46292859a9f9f4104081811d050d3f2e1c184769dc716b41368ee308f53f161c7801c9be70fe41c684728633006c18c8df29f8708741224fbb9f32403a411c5870ace3b2c29688229f370fcc8184f998026005c0a14f7d813201cc81a4f5d8a4e3c727acc2cd0569218e29688629e9313c47ed4f398bae3e62304c5d70c113cc62bb8f9a9e57125c7ae4eed807e3cc2465c05d1fd5232646588c881fb015c07e46a78b121a9a6f9c5911be5108601d84208cc70d747f44343894e0d0a1c2c2090cc5034e1c280d29d7b081c84244cd899a4182748c2091d2121962a688649d6708147e14e99815a3f42744c0b91f9d11fe253847e9d0701bc7be4e71824a3faa1b2c36520b50dbe1b7906c8ddb17143764dfb80563aca33bc2e71d1219da6fac2170ced37ce2e2851a9be305bc0b98bdc8a2f09b428b4def83923d8c1d6904e9ba704e4231453d8a7a15b43d4453d8a7a15a449d453d8aca17442fd8939127a15ac47a853d117e224410e8eab126e14ac40386a185e23c743508eca8a7b15942ef856b11ea120449485fb0a7917b623185419d0617b229ec93d0a7a150409c869d1121082e1bb845a828f082c0a34bd1840a072a56cc20d0a7529b609390a4923f031c04d484b8066043c30746838a02073233ec54f07b519a61b88fd68cc713fc0e741c581e203d400890ad038a024a323c0c501bd191605f8f408c6315642b083de8c4f05dc5c64623818e0ea47f246218a96156412240cd841a033230dc07f00fa158a30ac0cb07e1145e135801c89bb006c0e6444983463ce2222c535027a0072210c11f1d790ece14d864705650eae2eb8f5886f302fc03d43578b1209621a0c5750bbd0cf675a85510bbd0cee295893684ff0c147c9420f8946083a126c3b3076e15dc82d421187e612b4239420f9df239c431686d283fb168c14341b58186037e038809281a7023c10f8080819f086434e40979e161a14225406d87ae1ac4872837f0b260f6a003c32f21ca0c541ea4001800e000420181b51fde32f2000c645036a32f40698c4d0042001c03390d1019e00046f8809701be37ec1018209041e01b46e98db51bd237d401a827b03fa03b430f86211e1619f41ab84471bf212dc6f98df7219e2ce41df80a717a107f606f8dfb000237c40368df5036a32f40698c4d01b6346c00c827f0cc5037e06f8def036a32f40698c4d01b6346c003805f0022054c28b40df842206d465e80df1bea034c6268401000237c404b86450042036c68d800721a2081c0fe8de91ba6173c01a824c842306d465e80df1bea034c6268401000e36d410882011bd20a342e7827b10990936224814d0c461a146af8bd11e16189c22242118a4a001c108824d000237c40da8cbd085637e406d8d1b02da061474c8d5e849b037c6fa81b5197a034c6268401063e149400389230b9e37a41038db50a0a13e448f40fb8b9e09ec42a40df800201b46f84097836a32f404b8dfb06c641746fa4097803206d465e80df01ba03ec6f9864501a6313406d8d1b000e017c86880cf0022080c104820f1ba636d46f4827b00da37d412680ed0c3e18c47e2822702a60d6c59c8def074a025a036c1b520ba32f2000c1b5197a001c031806714d629b400083551bea115c2109016800319140da8cbd01a6313406d8d1b000e017c00880011ba607f40a681531abe37dc59c90fb0c3637bc6f9833d080213746fa40018002188c5e8400382da346a000c1b5197a00dc32280d3189a0084868800300020cec3378603015202b46af86271be5000e01b8645036a32f40698c4d0042036c68d800700be4344008800306820cec28583111bf637bc104820f1b6a37a4036860d0c2a0eac331406d800e017c00880ad014e0de2001c1b5197a036c68d806d006e19140698c4d0042001c02f90d1019e0044338866f0006180c18880ad014e37bc1bccdf306f22ce2322c1b5197a034c62680db1a36001c031805f00ce004408a8df508ae106c6fc80a303062f42297c6450a5d19860718ff48c4f13ac313424d800e019c00c840121ce09346f746279eee001a312c5770a0508ee11d8562875709ec7e28227012506d61d58d5f000e018c02f862317a206240da4623800e017c30ec01101450eae003805f02ce346c8748f4117a10ca61d5809481d300941ac8f0a800f001c06a80d31a3632f407481671abd03ee1a7836106a637ec6f88a6b14da0d7c1948df481d3001c09280e901f642b2194d0090b5d03ee06a8d1b01a632f405e817b17a103a60748df500c2001c09284e9033d03a600380d3197a035468d80e901f637c20dacdf9033e132c6fb40fb82fe05ec88540e9800e034c65e834f01d237cc00b840901f637bc1b88dfb0c4e03ec6f780d3197a043c1a7806100664344008900b0a2d03ee0698cbd08120d3c188861d004a034c65e810f0066434479540e9800e04940658df709c2067a003c011189a03ec06d8d1b0c46001c6fa80e9080237bc87d8df681d3188c0da80fb01b6346c0748dfb000e37d41b18661189a008486880cf0022005c7a4815300c22ce46fb90f7202a)))) (q (q (ReplayFast.packedGroup 6 0x3eaa822c4af1e3140ce2c791409e330e2423d499186d6082429d48eb870611ea474c5932089239e77e903291bb0bdc75a85590bf1234e0cc849b1ce5150624e85411e31218e4319090919b14ac293899088ff11fc46e918f230511fe0cc847e91873bfc441c3e31d0d11fe461847f0886239a23fc8cd11d611fc26086951cba220a466d18f230111fe8c788e9230a126c25184a111ba233423f88d2a32f125478451958b2a0f528c9c0771d35220e77c88828d37161c34d519186d20d328c7c5bb11853eae24c8faaa31b01dc0a0518b9e1a18528c4c1371a1d117e2c3845ea30f125c77f51858bf623aa8c1c5ff11d146062fd88e8a2f707fc8bcc1a903b911fe1f9847e829316bc330846b029145c60928ea69a33055468c515381323f6411182c6868f0d1c2e54df182b237c2879c57721e503f602780fc9f2f17547cb4ebd834e3af21eec29d07b90c6e2eb831a8e03045c38042a98552454a8aac05f0a75454e104828ca12b06a40f242bb85ca0aea828c575223108462408210856b04d415a90951cb13d860308f608d171a2c76242b585ca0ad2814c2e30fc93d6680b80fe9e230c7c2928f429cc724a4220891a9beb097c6f7c3e30ad61672407c5870b310e662da85b10732454c40747299b520ab2346c389094e11ea1ccc5ff0b6a0e6417381390a8a033c403439985ce3b2c3668e630b6a17fc1cc87290e5637d43d386551ff612142d98677125519562db88468a8b04e424986550a8919de6f781c922e2087c828830922f117b60cc8f108a43362c0ae8b58873317fc2da8f3705ce3b2c3668e630b0e17b42ba86770aea0b9c76586d30c0e161c2db83990a421a348164521907e0f8c290467785ce04d47ac91550d3a21243d48213205917b617384c50bda0f8c2d988f68bdb40a4765452189363a121ccc2e71d961b347318df50da6181c368866d0cf2161c3d0856b07c61664292852b0a021eb418f8521072a17242a387a5073219da262c5b312690e662b583e3073213142a3917a87330f8c262815d0731151615d85450a8e17b28bfc441097d25462518950a2fb2d146b5814f1a4d1f8e16687e2a247017c891517b82a20aea8bcc5171d9d033e2c780ce9f2b12a47ca4edd8aee3b748bc801ca06f087481b517986560ec28bbc2d721bf085412f90dea2eb0a8414c46a78a56076435351738bf60be27cbc4f11f2d45c60e48f63075a090a8b7c5771d5544a62e4912881bb0374082438584360e128b6c5871d03128409b8e80a2d70bbc2c2516980ba099a8b3c269051603543bc5165811e050a8b1c4a108c145861a2831ca2bf09c409e82c2a2bb04ac0cf515b96b2057c637515985ba0bbc7ba45218a02439429051578b6626127cbc3f31f2d455610b858705a219da6fac2d11be9454e10c858f22a304d434e514f842e19da8a6c0170281452e3668ee51e1140e61f984ab207239aa410c2e31041452680b810481b30fcc23d80d907061232346c13504261a72207c0f9093e04dc207868d08c140e62e4834b20723ffc21d51478406078a286c1d90a1945162408e6ea287097c53c50f780e243da8a0c2f50bc93996175858f0432399289fc61b0281399e09a82ed1cce179289ec25f0b3544ee12f88228d5f163c25086aea27305dc5ef440d881a1b3a89bc559049144d6195831c9f8b37cc7e28472a13310d484c843a8573086415c421187060842899c2430af2073a7f9c1cb1fbe3fca827c1ff04cd0c5e827831708f50e3e2b0838d071e285c00e5131a1ae10da897c02b00520a2a896c4af1f2544ae1a585c90b26146a894c34b0a35449e2d185f89db7172479c46af9db61aba892c48506812536251894ca2432fb466d816f1b15447e1bf83b4a23b057c5814689892a1a2234cc66d0d31446e2ba8506a23300b40158506a22f02f403d4d7b963235f41c98d7aa22b0e0c1db4427807e3cb421380e4a223156c2d74ee384d63b8a887d10f0992135c6c0510f9b06138c715510d82a62c82885c17b17f9148e01e803f0a45441e3df89750b0b0764343450d8b0a14ac286510580ba420206bc0d701e543ee1c484a708ed43d62278130a1e7006c1958fda8c7b18f42ce463b80ca018c29d462b82c618ac31d502d8392439c00a902c9f07190433682570b3607547c150ef8b22171428e50ed9b5e2f2c0c48cb2a15b0dfc85650eb8056009c12150e9802a00640a050e79ec63e241b8832e829700640a550e39ace2f5c0b78cc0a1bf02242b98234989f313c68e81531675329e6348b5102b2360221fc43f12d52efe5df8189194d43766568189178943565dd8ca30312360a6f8c15f1b012ee65e38caf031236aa313cbb90c4e334a5dcc17302de2f925c5cb8b1aea32840c48bb8971737c46658177171543466018c3703122dca864c1271fd543160aa8cfe9f1708747c550bb82ee2e22856c3eb07b53b7e8238edf058d000e0018df8a14714b44ca4c5598aa348c0a98b40a12719b42ce508582b60574578507da0e20252830cf9b02854176062809aa0b7152c2ab83b0a09f0c5419a503597c636040b78cd0a017402c6af50319fb63f7c1974ed9802a3b62808ccfd02ae2c52805cb39029e346a297c3610a5d0d2601f83490039402606380de8ce719cc3554f478ab215742b08f469ff314ac4c74ff586d63fa275fc4191d7e10ea7f9c5390a05) (q (ReplayFast.packedGroup 6 0x9240ad89e921ae23444ff803902de272a501c275210e434a4ccca030526296a4c7c55d0b563dba43ac98f0f9b13c427a81e509de016c75f853314ce2a740ec830322861f3237cc2b10b5613bc2788ebf0df2263c02d87cd10ea14cc142825f1d5e29e237cc2af09e213d40f281d90df1263e27884ef131e16e44cc487589de13c44c785c110e91be617c8a5c85633afc2d5855d05fe0b0418491290616432c2788a67152e29e45208a9d0dfa093c3fe87f30df20ac414a8a291426036c76a807122a146be2da894aa2b7265c45981d910513f368ad8a36957f2afc1b1836115652afe7e68abea0d713bc279906aa2b728b42858a40a25313c427a9058949f13c427984ab0699279e527840113cd1d9e4d989b90802267a38cc55d0b5613bc27a91288dfb1c643b381d90df945460ae89bea25329a4163511189f2293a866cf4b148127ae4f58a74a05340a441e42cf916a20cc16788889ff323fc2da8918800b001404949e39ff205640a789e2a0ff083417e4eaf89de13d47575055945e08a45194a8f935e2a2c1c98a8ea0772694517822b14553fe678d89e49f730ddc17e4f8d83fe077a7bac54d0aba09147ba8a789f0b018402f82fc9eeb16ac1428a8714aa2a5c13b82290f150e961d28330883f13c4279841f06990b6616c86ba9e9741fc5154ec5a19a28ca4f5c9eb080229ba75fc4f11d7e14b4761c527132d3afe27784f11ff2264a757c20503992cc652884f91549298e06d8a62931709e413d8dc6930f261c04f498990f203ac4a4487190f221c42948874930f16d449e498386e63aba4b6c5b5013d19f62a5867c800f0dc4003495787d60f5a49cc03f007213941eb490d87e20f5a1cbc389072d239e2ca837f07bd237e2c885c50a45228e060850890cf00ec01f843a8c173d2c305481d8b463afa3e1c57f20551d5e76a85d50b5e0fe481d801c8eab16847c94753817a1d46891830e8d0f0bcc17a87ee8c7f125424d897c8c6f12043004573a2b6385a29fc1211f4d07262c681c88a5f05645a5450981463d047c2441182d22fba1cbc59507bd027e1cb898b0b0e027c46f841122a2228a208c09f11be086440e43978c6e0e5a15cc3670699075e16a813503ae0ae21cdc5d5222211ea1cbc5fb13110c6e1cd853f072d0bf627884ef0a6d075e36486c70bb507261718ec503b23b0c12b409f8eae1d4c0e487c306360bf4807881d1146027c4c582f70bf60b0c4c482692362219c18982d91ee9027e451881d013e261c0ec858f03921f0c18d85730da21904343409f85fa403c04f84110a12219c13482c70ab2075c100852f0a3d080622481dd04020a12297c2fd04d20724807851b05fe0a1228dc2090399075e17e88a30a12219c13487530eae3b6c4ab80f9094620742c785730d9e19fc0eb4509813e17044c14411813e260c17e900f063607243e182c3058a168c134855920aa219c0d982d71b81027e17e88a3103a163c0e487c306361d5c3a985730da21b3c320866d0cfe027c43382691db60b1c4ab8559094603e42b6825f0d0e166c0ea8525053f147c0ebc3390821027e17e88a3103a163c2b986cf0c921b44336864109ee14240e487c3042a403c18d87550ea215b412f868704b2075c04f85932252255c07c8299053e1674297859a8627403c16182c50b4609c42a8855904463f6c28d8313003915ce17e88a31d26128c25089571cd625b217ecfb912da07243e182fd011218fc48642fd83923ee44b6813d11ce3e34224857305fa18fe79b89890c6f16ec49c42fd903a228c7ec8b3105fa07645a2898705262be481c8efc8ae707243e188e7103a085417b898b11463e340d78fb912da0c6c8d9890d0ae6022412f82330c6e397431f91af0d0e128c0ec89572072261a7c6c8e7057a3ee44b6813d03921f0c8da890d1fb202247c682d710ce46e41424f8d91460bf48dd8f8d201a46da8ddcb45164e0a34572827b10cd0bf679e82fd236d46e617f88e6a36f2c6457c80f902e6255c2558b52a36b239c7dc896d05ee3cdc30051b385ba3cdc4c448e791ce3ee44b68f3720a646d4451831b03921f0c3ab890d1fb202245a582d710ce3cbc40e898703ca46ca473c8e70c0146d645188e713163ee44b6831b12ae3bf425180f919ba11a466d48e7a1c2228c0e487c30bf6262416e831b11ce255a7dccfb9131611742fd898903921f0c16e82f70636121c70b4f75930e07947ba51b383b22cca7dcc4a11f7146c64c19053063607243e1886703a20b640d98dc09f730c6c2f386cd1dca04cc230431b8636228a0e4c1c910ce170c49c46a981e642347dc431b85de20720e4c7570ea609a47c58f57039224342bf8f9d13061aa479b805b12da459c0df831b22da262a7cecf8b04d23e748648ece8d5316e44c441c9839215f42bc89890b72260a0e4c39104d21d4c35481c9130616fc49c51af9f3e2072897c5b5131610f44b44f2f84d244bc79751ad850a29b414551ab978a061c6565047857e411a89ec58922790ade10a813505a20ada8d4c3090519469e17a82ed0ff5469617a82f30fe1468e72e8ef2a34322fc1cc8890a33f1284251891a868b0d141ea519d85a21e4a8cdc2f505e61fa28ccce4102ea2ff275dcebb0bd1463e7358968856f0ba415b51858fde0b9c3fc5183818a3f928c0c4951a1d45062c385e8a123097c1ab4fab8332) (ReplayFast.packedGroup 6 0x26842048745012d07862ae84ef0a9a13c427a81e703c207ec0fa81ef148e296485a81cc83c3079c27884f5150e07b40f08a6693e729bc1d289d1010a0db48358abf14f60e94057801f010a13bc0a7836520d613bc279906d066a01941c88a7d0cf600dc83d90d713e529f64fa8feb144529be1d2808506da41ac5378159213529ee0ac83a494df0e94042836d20d641b40328feb029e28721b6c3a506da26ec0ae8a9294bb269c85e89ac86db0db452e83a494c3289c0a689f894bb27e40ad8a9286db02141b685530ab6297434288d114bf00fc1ec4a35946a289a52eca27074a28d60a88a92945b02d405789aa93db00dc01a8a6093cb296c55649d18232271608b8a8083bf079c0ef81b8927f02dc49f460d8b6a21221d2c0850c1a27141d280bd0aa6156c277819f09d6135c1b283d490e713bc27a8f77039d091e123852d10e527164f2860d13da02144e2836f13b227044ef85ab0616274414389cf04f2422a4e2c9db09de13cc8418e71133a27140ab89d093cb26cc042460d810a27b430689c6936713cc27791008c1b13cc2779101146a42bc51c84ef09e6183405989a5210628f2306c9b31f1a27945168035148228e41b08a2b03ea008c52e860d0c660c245188a2d148207d4277836521ae3f340ed89fc94bb0dbc51d810f21ae27f24f2c9e514ba269485786451e35297652e90b6936726cc51a84ef09ea42bc43a8eb30d0a1a7e4d2869f146526ce85e89e5147a26cc1d690b690e713c443982468e771cec04f471989aa1c6252ec3ad1479296e55d84091419295e2778364874b0194836436d89de13cc1b683a494ab0c142fc4a4f955e281e5278405080e281a527caab0816282a526c11f1f4d290e27784f300e20eb47b890f8946b41ac51e49ed810a27b41b6906c944304b40cf4a1f8aba16ac509c305058127c62a9855b07b127b604e80850aa6156c277836507b126ce4d2815f146526662a983da915f0784532464b86d2107a042caa5010a290c4578a1f010a13243258aa6915f021426489ec86ab167c2d4803b007e10da1a7c0391f2102161aa89f1115e28d40928085069e154c2ad89b2915f0d544f88999115d2816061819e94070ea424649d386e611624d9c19f1e1a032c05e8a4f07b126661aa89f102ce05bc50f868513a51cee27784f11301112e5108092869f2a94243844b146a0d544f8805b0dd226cc738834e8897016c1aa89f10e7626cc76a844a91e30ea448f473b82ba2a2a374c0c301260044806444b943e05445454085954a2a9c1aa89f10dd2021422581b7154612e451a8719824a3a2a225c6e90b3e16a42d5839b069e26cc06383a90136016c244434f943e055c5454085954e1ba44cc835513e2167c2d485ab010a0e6c34289d3069e112a342c0390e31112e04e8aa706aa27c401485530ab60f7c1b381b120ee10840bb8a34869f05dc7bb8a34849715742a6824a836313c427982b8810b266455186e9154e0d544f8859f0b5213bc27a90d7090e1fa4502834f086a016c4d9803311e2043c225873b12aa1ed434280851e16079c0d881cd14992666374835513e220961b9866a8fd30ea424246e986aa27c42a9855b0dd228d4092819f017a0f6a374caa70c9605b450f444b888e16d4225464b86aa27c4014817302ee28144e9803b14c50d56412835509c62a921aac3551366030c5018a1314de266453e8113060a2a647bb819f03be047c0968a5f140a2a8c127828f0dd203443f487ed0c9610f48634a4389c628d2509c30d1049280e4cc8a7d04f22a2a4ccc999061628d417f8a9902f205d455383c313a527b60b68aa6933327b44cc8a6e93db0c1c412ca3502b62a2a1aac15f15150d3e1a7859f0b5616942788aa306aa41dc4124999954213bc27885970a662aa2478c40309e213cc203840b1546464454f48afa1ae281243ac5ab050e3ada412ceed153d1be65438a5504ee2a5a35dc0a9016a273216cc87502ce05a44e142b18df20ac416c82e505de1ff216cc6f905c215742d582c085630ac42d582d9104a016c3ca8eaf131e0a1435d8889059620ca412c4ef11e222aa35dc4ef11560ac42d582850d750b6627888af09de22ac41288b5116614a416c90cb14f21be4533824f0fe50b6674b82d8904b432c02d87951d7e29e412f87f285b313bc45582b10aba16ac2a682d88d771aec41946f98df213bc455882511e316e445a48258df20ac42d584ef0a9a13c427a805b0bfe1e5475f8533114a2a741818305104a177c4cc8a9714f229040e68287045a019c33589bf219e41e216cc245050a1e5416c883291cb2394518487593fa05ec4e34719805213d4279807701aa007237cc6f90e320ac453d8875054220a243ac2b10fca16ac53d84f1050a0a1c74b88748e331c6437c899913d920f6478887b05aa20f2478c2db059a23c24f6c82b05b61f92412c2b11049266615884ef09e213d402d81d10a663afc412ca9d06063dd238cc6f9104a1c64168877a8e331c643fe482580b613bc41285b9105523968348a2c90eb435c4cc47cd94f628c40ad8a9b11a227b237cc6f909e213d40f284ef0f9a21d40ec8a5d06060c145168a0311ca16e44784a0394b6295c2ae85ab058e284c501815d1351280e52d82b114b216ac27784f514063b5414381d10f1608a45214ed591a2013406f4a138b5615741638a5b0a9a))) (q (q (ReplayFast.packedGroup 6 0x33ba08ec031173604740608cef00be00d465d86fb03c61464093ccf901f703ec2cb8cc2823b1bec50880311736283c1e8807a81f700d465d80311736283c50886fb01f645ec1e440fb806a32ec0188b9b03fe02fc133823f1602334c0ae830d1961029600f80312111021e05680e880df08e47aa4045891a23ac2434041808a01bc275804100de029448f83a91d06021c07d40a5808a02945108147025601bc02280410b5613bc27a907703622aec5568a5b03363acc09382851586425c08e8920833701140a3812b00de010405280fb0a9a157412285ab03360a1c439419ba16e04941f481c4828f016c0208a0300dd04ae185804481f729dc05589da80df01bc043c30d008901be02080a5213e29fc4e680ad14e50116020804300de010402280430c4628f2022c0410086021c02282d91429021e0438043008200442688a3c810f010c020806f814a28e4056909f138d011601384f509e60d3a020c06f0162010402280fb20ee06c40958a71140202c453a8409008628bc05290d90162012c18f89eb010d04ae07d804520ee06c403780a700860294025831f09de13c4093812b1f1a0c1c4fe89c7147629047e68a370812256c7a58f41217a278a095c0fb024e011483b81b100863e34095830d146213c451d8a411f9a173c456412b9f1a0c34472411d809613bc4f384010b6a27ec4f084f912b903ee07d806e808b01bc02280fb8166010c51c80b1061a29ca022c0fb00de02c405389cd077e011409683730082167c2d483c30876114a043c087064503ee186804580de02c40538043138e28bc1e183bf0086049c7c68fcd148228dc01c89fd06e60294025831f0b3e16a427784f1147e10ec205895b0e823d2c0a3820510ea04a44c1404180de010c020804509ce136451e40458166010c2748a388083167c2d48041095210d2020c06f008603ec08e8045025601044fe84e1141904ae51d84e115750116025831f0ab6153426f83b8808312d405880430082011402584ef09e213ac5178a37024e3e3418884091f9a0cfc481895b0cde0c843408446823b03ec03780b30086154c2ad8a39156a132c1ea40fb80de029c059804b09e213cc0d890ff1412275c5598ab9079e2adc203817f14461a144fa8401124101be03789b50086269407d899d0156047207dc043134a0efc0cd406f934201bc07d812b03122672095c0432092269207dc17f134501be0378043134a26f407d89b7017226ac7c689a90256068426589ba8257267c4d0804b063e16ac095812d10ea26b43b389a7051209ec41741a180862694052819e81f726f407d83c3133903ee4de806f1342010c4d280ad015626dc4d581a101f606e44dd40fb824e26fc4cf85ab025604b483b8875135a0a244dc80fb134d06e602189a5014a19420d0c0ad136e26f402189a509aa100c20489b9025a274a0cdc9b70172047618689aa80df01bc4db80b91356010c18689a4812f0494328406f8086269404b806f0672154c2ad848f07bd025e02189a513421a144d1817f00df1c644de4043815e02a402190b9133a01bc4d083c302e626f2037c0af0086025c85c8127137e02a44ce8f8d13520efc4da850b023a00e4531806e823b012c27784f100561d6c27c89a680df02bc02180a9133a42e44d183c302da26f2021c04300de24fa021c0a900de06e404b84f509de3acc4e480270aa6156c1ef8043099a009c03784f5012e13bc75980a9139206e4021803b13aa012c09389df09f2011405285ab13b2066c0d089cb03fe44a403489cf023a0f744e041a180960c4427c86630ce218bc30981a1064e09d42008e8f1381066e1f680a900de025c09389df03361cea021c0a913aa012c04b812713be13e42cf85a909de270c021837307da276421b840903362552021c0a91386012c04b812713be13e427784f10086276483b840912b6142c7c689ca808702a44e1804b09f2025c02180a509de13c47c689cb0cc6142c33a875d0c66051c0ed89ce837302a4037859f0b5206c41b383bd13b606e421a84d9200906e6054809700de012c09389df09ea13bc75989c909f20d9c1de89db13ba107c4ec84b913b2012c0dc840121ae27020dcc4ef09be24d2037c06f014a028a093c37520fd025e05a80b70d7628b4539806f09a229da042c55b0aa6297a025c08506de02144d9804b012e049c02581e103de06e404b83a5225227a40ac89a883c306e41d290a713f5049e09384ef09ea3acc89490aa8373012c04b90bd024f44a40dc404b812e0e9402581e1024e3fac512816721ae282a0f0c04b13ee0e94042836d029a28940f08a431371078602583a502b227da025c3a5009612f4042836d20d613bc27981e103ea0cc4030814d143a05647f289b683eb02141b6906b074a12f41d68159136d07861d2804b097a025c042836d20d613bc279909b2106049c53e814f136d012e04284ef09e6012c1c8833480970db4042906b157e025c0f081f5074a046414e808520d613bc279906d066a01941d690b90e8a012c33383e7136e053c0ac8a7c8e8b0084011801f14ba267a0fad12913d9078652b8084812f02141b684ef09e607844f98097210626fa04bc08506da07844f983a513a241ac55f84ef09e60cd41b28391075a26d44dc89b7135a00dc2e784bd016e025c86b899f004219ea04bc9b5006e26e42cf85a9086e) (ReplayFast.packedGroup 6 0x8840d185310982141a394c09f07c62462392c21d1cf91c8e38983f10e52032c18745498fa21524414472184ea1c7e2fd8fc88e3730bc0ae8ae68d5b309c0ae8ade8a9315b410a858904be16742a486ac8b7f17ec2df82751f911c6677381dc8c7b31241828c26853305cc14c45bf8e3617ec2ff898707c615ac38f884f10221c642c485bf035e18f43d8471f8bfe17ec4c3871b07c615ac2da887910521c642c485bf035e1f4431ec089042a097c31e82328b7f17ec2df8f9d1f9116fe2fd85bf128616d44c945bf8bf616fc2d989488e3b1ec42da87d08e3717ec79b8ff88e3309a4142877905fe457a38bc25f21261b42389c0651ed91c467e9886f0b862502387d02905ce0bc43eb4329a0e20ca2385c4930bc51c1e1e884931e990f4624986d322810d961b283d0897f12fc34c85988d631ac41ec47058132026c0088fa48dff007c0128b61168e173c5af46fd8aee175c2b18ecd044643cc00e46fb803e008c0128021188a2b741d68c408def01c40a046f5894603e4383831280af017402b46f38bfe1da4378c5bb0e610c4e2518e92804f009c18946eb804e1d5a373c027208d1b960138edc8dc7009c76f4677804e19da370c0271f891b760138eda884f009c2134349804e0d2236dc0271dc5108601384208a2f009c28b4445804e1112066c02701990b2601382c88db3009c81346d7804e3d22365c0271e711aee0138f2c8c13009c30446af804e1b2a355c0271ce90e2e013838a8d03009c7704535804e14d233ac0271d410076013801c80d3009c03446718bae17540a245418b1e1502333c39315fd186611682291659185e124821f043a0502050d18505e20bac442408b8b5216842d3914880d701ac05386170c32022c12f80a0874702fc3a9412d825a0e8a331c5ad103919462da91a089ab157c26a464d8b4e06ca043c031010d18ce08f819e8c5f127c7bc461386a2440a2b2c2690509051e256814687eb0fd48b04397895e0e5a07dc03301f513ce30d8ea289ab15447a344cd8af240b2260d06d1d51114e2e488e8856b0b4415a441f8b6a398a1c7c54f071d10262668453007e00e41eb84b307120f642c9848f08121d3c77f86d30c0e13043b284d5083e1c92260c5bb0e5d1026266845308121cf43788f3505ea1b3c324864d0e1d10262668453007e00e41eb848f1dfe1b4c30384090982107c39044c188a613543a485bb0e4d107e1f1841e881300fc01c83d7091e133477f86d30c0e123c027804d033e00fc01d81991b3632bc20484c089ab00fc01c83d708a63cdc259445389aa39bc22944e782d22e6226ac4d5099a1c8c737874d0d5e1bc226ac03f00720dfc1ec85931cde13341eb848f08a6135226cc6cd1dca465a26ac74d0de21d3c17a914b1e5113363ac84cd0332164c027804d007a067c37e8d58899b00e401f83d907121d64229c04f009a00e401d819f1e3e0664790444782ea061c655441f807200ec6768bf902de130a1f4cb211b3e0e4c6cb43dd82ea05c45cd43d187d63a541eb901520050f2e06d903f1e810f261e983cb0ac50e9609080ff020610b480b43a39e1a11621bac07108d2050a1b3c06100be14e2193c5b10b7624ba118c5b1039316f478241b3825242920a5c25304a2378a095cbd7179a093c5f641278ada085412f823080b300540a5405780e241847f240558afa090c12481a5039d00b617f8f5a804f0dd4013402b976e09546aa4027804e1dac2da8738805308640e440278bf6414401387630b661dba013c0290056009c01687050afa285c10e871d059a0e8c014802b004e15f450b821d1cca1c72015c0270dc20e8c12f802d004e1c1401386e10052009c02b805500b2099c01581b305ae36d202bd0510ebd009e016802920a20e8c02b8055004e00ac02c8127055a04ac13385b30db61bfc12f82a11bd236cc1178b368257049c1cc83a305e200a41ba857d21d6285c12e821d104604aa093c375024d00b61ba83c906ce00b419381278b66049a193c3a306ea0bc41cc86d7227604aa016c36707920e8c2c786e10e261c74168914e80530dd4014802b005a0c24146870b0b6e1daa016c37507460f741ba83a30ed600b41d286aa805b0f441ba83a30b1e166c016832687a30dd42b683d0805b00ac01691190a0a15947e843e784fa09ec5a243dd84be0f4687586e2874b468c38b43a3874a0e8a1e4c029005646a487543a5805200ac73d86e70dd60e6437a43a38dca0dd437b90510b821bca1bac5b10b761cca1b7c2d51cc90db616e85da86cf00a40158e7a869f1b44336880e867f161c2cd43278a5a1d82191c0331d610b662498efe853b36fc62e827d1c1507d61168dba83c3060c0bd8cb083b72f240bf8b84838b354413e8d6a8373340c7d68ca4834330d48868d0c83372b94616814f1831051e2e38fd482571c6c828871e824f1c448288716823b15a481240fb806a00c437d8cbb173604740a38b010342049c2bb8dfb1e0232d467c812b198608ac36e80fb09f233bc1d18ce4825702fc827412780622e6c37d812b024e066c0d08147160204740188b9b006a32ec10184fb09fa339465a83930db208ac66180bf04cd066e01a8cbb03361bea0d0c03117361bec09586fb006a32ec0d0811c828f04740188b9b006a32ec37d83bf19de051c0d0c57903373c04093414780623a0c5cd412b877e)) (q (ReplayFast.packedGroup 6 0x1b3477287190b0e107c0828103002209c402e82c7014608747ed83a100d9107e20f84970b6a3c2444e449788a2125c2da843d1d02253a20fc5e5083e3c2449745e59e12223a20fc451092e110420f8845026e0a84695449799e6379c1498e12862b027c4b68314834708842c38341052e12042ff85751e3e125c1ca82e1034617944b6872c8bcb179439b87470e2a10f437a45e58bca1b3c33f85b50e4e1c3439584410c5d068e2eb81a2892f0d0414b84811e3e01440298fbb0aea3fcc7f48e7f075a0c0c392431b84e2198a14bc2970bfe088424b867906361c5c2da85c310851c5e11085ff052e19e424b831b0d7323ec2db883e8cf3027c4b685b710910c6e110831b0da216fa18dc2210b0e19b418d88511bdd125e34385b523350df63b28e18863719b433c83e3205e3c4418d4315909222443bf891c852f17fc110831505c20a5c1be809f12da21244488ecb123a03e415086b886fb161c24b8ecb0da21b3c33686490e2e0df4445883f11e61dfe07c917486fb19b42c3856b07c60df42ce877f04be1e94439477f9012201238bc7af11f637d440644978b0e16d424b87b711322414409849b1df215b41f18716892f125c8c387ab0d9e0f8c33f8eef11190a5e2ba85d703460c5417085ff0442161c430887f0bca1b44320866d11060a5c29e87a9100e24dc295913c852f161c2f286d10c82220c3668ee50d9e19243368133052e1d74249886a852f161c40488890f1e1dfc14b87ac911320242b6913d04be14ac2ce83e311f1220e3d78895101a16144a2487f8b0e21fc3208fe090ff25b42c3887f07c6126c0cc8fc090ff16d43d18915111a161440048758b6a21ba439c49b118521be44e9107102d21ae230875c90c30d042ff8e6b09091a4e0cd815d0d250c562ba9053062a0e547f987230bfe3dda18ac3410bfe0c54242485b8d0e16dc35948398b9210da391cda9061e2f441068502862b0d042ba90531fb640c418a8fdf21ca17fc23487230ab23f1c1ea4723868211a42ba9053206200647ed90e51fbe17fc16086630e46401c322806c8e4715d4829903100320d042348fdb21ca17fc7ef8723107221667f9805f10a73d041eb485184ba020c39242978542076414b48398b26175c16086d70b46148a1cac2c3058a0e542d185590a450e5673f802686fb0df42c383950e1520be5dd8d0102f6328a410c15502ae2b6a0cdcf15033520766468d0302de2e9a40dc81b030205ac0be8b84903706e40b48167171d07860ed81e102ce05b45cd41db903607840ed481b973e32140c48d0e90170e4c5fa48099036202424d880d1dfe1b44369866d0c0e0d0424087ff07c640bc8bf85250a56200c7d1880a903716cc406439587c61b442b5866d0cf20e5478885988fef13bc2bc85628fcf03547d840ed821a034413c80ec8f93405c72b41e182d207823dec06322d11ed65d18cfd02de32220d5c5af0356158a3d5c43d230e125c7434795887a461c24b88828e53362c637814d1a7909ce00982728d1f1a3c39440f781ee3c840b3816f17611de66e7827b1c210fbe2f0849107de1ef2248c4910926125c3d944918f8212443dd47298e521e7a014c25f00511dde05f80688e371d2438d8959093e25ba3b7cb6b1a96054c63f476b86fe1d9e2c983d8844b0bac80e41ab83560894139c01104e51cce01e820300d11cc63989031065e1cca0d3c1a703a11d3630c874c8ecb057c0ae8c368ec731c470c815f16b50fbe24e87b487db0fbc1f680688ec31d84249849710a11d8642d849d10a51d7e43588610922216238dc4a1129907d66e481f5045208bc5a141f583ea2cba297c52f1fce2c6a297c52f02b61c6a3aec88f125a1e9c2c288048eb72d4c63581591b051d5e117875389f215223a7c06100ce099a3a6cdc304562d323a4c49b093212544a946b385e60bd43ea468f8d1e1aca011c0250046007c59547458e8a238c41088a48e8b1d143fb82f110fd1d1617582e70fd91d0617482f511111ce63fe82f30fcd1cce0d385068e63006400d82728e5f32640b78bb28e530bd43bb472185ea1f5a359c79505c61dea347c2eb05ce1dd22f3c4a30bcd1a2678985bf893645022cdcdc11c1209ec630452f8a5e31822a4c7c90b6a1eaa260c26b0399088611085fb098108862ff822088c70dac29c42218bf6166c110891908c60d0434444638b3616fc24242218b7e166c24283410442166c2fd8ffb06fa118c394854888c7118c8ab42218b3616fc2fd897d121625bc11083410b6625ca110c5bf0bf61c84430881b0ad60f8c13485d10bba08842ac8555058e0c0c17f83051ed603540a1819900e21c943e0825f01122c52110c269056208842b08eb5058e0bfc30d8f6b01aa050a110c81b0b120bbc15885631d5a08843e086a704be25e42ce86b30c0e44ac4a9849922fd1a262d9891288c70df41f184628b3717ec39785bf1f761c84398859b0e663e7439785fb130e15ec2e885b510221ec417786a7128e068c4938441081d166e4c3887912923e748cb88290fa21a2434782ef0b12097c10a856d225e1904336859b04ae14947d1915a8e6317ec4c38731132625248cb88290d121a3c89786a31eba44ac4cb47338b6a213a398c5fb0b6a16cc4a1472f8bf616fc4be85b51265130645985b5112d118e24a8137033220e423141a38b2644ac7758fa30036) (ReplayFast.packedGroup 6 0x3202461cd5f0b2e35f2456c54f1ef5152e2a59136914b22b44528c34915b329c0ae815b15d922966f88b209113361461c815f16491b56296852b121d042636a810891070664089487f9b6a37a413d8c4c852b0f8c4214241998a382414a8dda8477090411d427384e616ba436c52b0a5a21b234cc6990b3907160e28c25185609dc616429d90fe0a74632827b1b8521fe14e827904ee310a43ac17902ee2fa23f0c8cd214626323efc7df04be152429687868fbf1f7c29687e086ef3d0c1bb877690b70084012801f15d102b6056885a8bcb05c40b78be8806f00dc2f2487386a60d6466f41098212300c0868c2a83c7079c0f181a290d735b46b58d771aa21d5c58b434d869a4652430c4f10a6642ba056c0b50159216e05680b901622c7242ccd611ad2062c64f45278a4e14b445648518b2e1c32420c84102ce05b467c4841993605cc6a747638b2e1d8a40ed0cd2076152240dc04b048626ac5358a790eae2912404c07707b51fce5e58cb3030e363a3edc17102d6324a331c5b1114d06e633181b88e1b1c345e147cb9a72059c66b47ad82fa34023b1c76302ce05b4677472b80661caa3d5cba902de323a3bfc17717051dde29c85330412446a223cb95088e335a3b1cd4702e6324a396c0330e591b2e05a86ca837306e440d8b9f030e32123a9c753186102ae05586ca8ec332240b68cc28ebf059c0b881731a7d1b5608886d4815702e405541a7834e074427a85ae8ebb08a42a447539852165c61c47379aba165c6bb472d806e00d465c472b806a00c45c3471b80661c6a0e2c1c504f209ec6a947238e4634740c38c888e4706040bd8cbe8e3700c45c2471783f60e52089c981013d042608981110212328238ac0390eed07b60f68d548cc7206c40e817502e22e0a057c2e50fe502b605680af016e2cf2056cb150166358a053c663176e029c58a40a9815202b438a46fd8dfa2f0a056c0b3015a2b2238acb1d014e2f0a054c0af016e02a4569470d995606246d046fd888e361a37ac16f02e62f6236ac1170216301205dc039017601a2365ce991d122f5233ccbb7193e06246b44663815e02a45664643988e09545bb45819862302c0b78b7c89f713ec2c0411582220452130c64304c102ae0558bc28c7b05bc64946319ca212f472a462f8a5a149c3e545e580622e4a298c22b0ea5125e05580b11591109e0bb816f19f1107e0bb816f1821045608a810919591056085811918190e561b18a1a8637093c1298b74862b1d843af430785f20c3a14bc307050a3acc11e801321e107fe2e985d5096507e62a6855b076907be58f81571a15071e5918d0f02ae360a0d1c1a3038e07e40f58ddc838f068c6e881ef1bd5068e0f681fb03ee3762098c27904fa36f2072c1ff03b9020611085750bfe0d0414b84811f7604c438c80e50d52088c04081c706060b14099912b04423bfc36886a30629020611081a3026217fc1a0829709023eec1118eff0da21a8c07286a90aea1c6427785d707920dfc8958563079a02040998315882a0c5404f89370636224218ac221072a0c5220ac2211dfe1b34772896d08c20c52040c2c70b5a09c489a801d01a602041d68fda872b3bfc196c6cd1dca04dc8b1431b8b6e14343ed431584423bfc36886a3062a223c402892f0a1a24b218ac587033239cc343889d12ea217440b81d901d618f2111c49b12da128449441c782620d0414b84811f7617fc1108eff0da21a8c0e3809f12da201c448850d225624da0e3c22102623bfc3668ee50da219041a0829701ca12040e382230b46172416082c705c204cc18d83ad06290c6e2ba8ff51e850c56392846110ea1d72111c1c7034604c41a0829709023eec2ba84ef04461b2c2d682710d561bf418d843501fe019418a431b89de0a5c0d186ab068212047dd82710dfa04c42ff857506d2116c18ac063062a1c941d6808f06923fa218acff3039614442814223838e04c41a0829701ca1aa42408fbb0bfe15d427785d70cc2050c03887251fb63f7c1d082230b5a0af418a9099086a2104187431581fe048408f830e8447175c16085af060a10543ad876516d22c8c25e8b64838f039409885ff038e0c6c163822300ce018c36a4223838e088477f86cd1dca0d0414b84811f7613bc2eb81330cc2050c0388725039611840fa87a70b861e0a0e3c0e502620d0414b84811f7615d42d185c9058e071c7f98725075240541eb41c780be344c7a083a107ad03960d1813106820a5c2408fbb0bfe15d427785d70ab21584111821d0dfa1aec13885af0b923fcc02f80631eee028c07a8723057e0394213842d0c6104c61a08297062a423424085fb0bfe12cc38d845103463eec2ba8221083e04c47ed83ad072a0d0414b84811f7615d40d185ff08a20c54846841f02623f6c1d08fdf0bf63b6425984ef0bae0afc80c8eab10b104c677e834109023b647dd85fb09de175c10e8f31038e0cb47ad8305060604c439283ad0122023c7a18069003a14c42e58660865b0d04240857504e21aac0a180710e4a0c3409886af065a3d1406683b4883f0d0414b8315211a12042fd85ff09661c6c110830905fe448c20f8f5b0e4a09c48b2441f81be0e5642d8762862b0d0414b84810bf617fc259871b1f7615d41108eff0d9e192418a841f05fe36a41ca8e7f1fe50c564b6880711220bc418a441f9dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d263e282d710d11c56670816f17e5081610287fb0e2a1d244e647158ff612ec30087150ff6283c10287e70e921c6a435c10f02363282085c11702163322416cd0f02fa32c23fdc4b3040b081452386011e6e2872102c2050c02291c3fd830913091fee80490c911491c6e6d5815b18fd0816300882d148e28041878205067a27043de8ea6840b18044168a471402081418746318af64452102c3410e9e1ef456c86311f4e191c3fd834121d219141998feb0152081442d89ed2356071438d871710d5261679b898494030c0c73b8985940204cc7ec8a0b0f4a2612523cffb0c0120b63008ffb20121c564528feb1cee1c4a290c5211c2d0b3e1678715105a0bac3ea482d8e2a20b21a7c34f228129160638fe4948701848aa452785e60bb42934a0b9c0a290c1168a0b1641290e5b3822d1c063592318c6311b590ee62bd833307711ce65a48afd05262cd2057c0af0e7128fe359870f10651c5e08d8716947304346564a2d945a110c21e8812945b20342208802944b1d3c8034a239b5a2ffc0b78cf6930b26140ae8da4943b256c38289408e830bbc3a04a1ba35e266a3bec2dd0ef9285e06a88a48ff738f471b84bd1b151f8e3f187fa942b08ac6a94927a25e249c220843d129111e61c48478942305bc5fb4a0f9c4e360425c8e2a9403389c6c084bd1c4112ee5078a01097212ec7254a0f9b4a36ac25b8d9e941712f45b14a0984360072500ce4f097a394a4fec0d5227d27de0df91ac930b2d9c7ec8d4891b72f240c38cb08923261446d839911410c6e18d8491049e094c565449189222b4218dc31b02a627dc1278253174127de5d382511a2d0c6e18d8c4904a22dea4faccf52216352a4f9c181030e325a4f6c9ed02e205bc5f649ed99b605d45cc49eb99de05c471c49e9984e093c617435180960d741a88ab093cf00e401f83d693c72ff40b48d4a93c3004c8a649d79772275c67a816f17f927760c18bbc8e471c8c4ee477f86961daa397c09f0b6a23d20f0c1e1178232a40bd8d0683c307845d5816f192107860b481671725076e0f081db0e5e05cc3bf490381b2121a3cfc25f0f3d1f6e06d8fb08f971f6c3e546278c4e43520f0c13303c119362b6913c882b030c4814111822210521c0c38122690fd62d0864c870f0e1c1fa49df8b123e0a4eecbd3171205f45d149db85da39a24ecc2f505da1ce24ebc17302ee2e624ccd1991b55261e0b6817717611f1e04f8651130d1b562ad89988923094459943ef87de12443e342e381421b5447782e311651b5605088288d6f1b5435b47c3a16e1f0c74149c3938635124eacb630b2e2db24e8cdaf1ad2165c6d049cf99fa34442cb8d088e6f1cdc6b749cd9c56352c0a88daa92b727344ad8c3502a2307a4adc9cd02b6256a4e6cc691b02053469949cb98ae320c2cb8c76939337e471785971c45271e4c089790b2e23924e1cd230b2e3532358c76b0d61081610289829383191c45249b7a04216722b3c5670ada15224c1c98303a526d65bf8ad502a62ec24d9ce7f1eaa0b12358c37f20061ac41dd49ad936626b40b68173192d26ce6868caf02fe36aa4b9cb0315ea05fc591491181823d0235bc6b71221240e840900c90ff381c43f8b408d5f1abc82b46f591c20b344344427884e43b2317c62f0a9119e670e839316a902d637a8678814f02d405346f58dea42ec661487f9bee36e43ab8e00892f2f840b78cce84fb09f443f43fd8af2240a18cc31907f909be137801c84fb09f46258277187502d605a84968983054c0aa8b5081a7130406985168d97308c0af8b108c7b15fc12440ab8d9602aa273c4e712e605a431e4973975a059c5ca414b8296324c5d681871a71052e4b9814b172925ce0c0817b19ad25565e58d1102f632ca3dac151029a31b222cc053009e11623d5cf230f5605a40b38b908ec71ed43b1816902ce2e223b1cbb702f6327a273ccab178605ec68441a192aa068207bc76301ee139c790414b82fa2fa2095c14b025625cc6fe49ad9a96059c67a49ab97c605445d848099f323c7c0a1838b101126a66cf8c7502b22d8a4d1ccaf030e2f1a4cfcd87195605f468449799bee25e46b3472d8e5a267c570815d18991cb66af8b1502be30a2213c4270e5a2e724d0cdf31db1267e0ac815b1671254e3b088c2928b09a48a94941928225145a8814f1a6525160a889448d27253434987529113254c444499d9a6e31b40a98b54932f37e46af817319790ec62a6855b076126362a6855b0771260e26082869187230c6c244c189820a324c0cd9f1c4205745b1497982ba2d024b9c2551ba925be234848892b7055468649598a2e0a1a439cffd07b509f643f827d04f236ca420c5fd08a103a61a9887301d205bc5f84037806600da396c1731801115e030805d08ad068e0d1872d0c1d1d8e07b8c968ec321043b1876102e6059c69249559e4e307c0a78aec904330c4349c15f1639066e349819b104244746094953a10a2d540ac8c6c929b056c0ae8aea8e2b0b3416d8886841b083438a488187ae153c2ad807a8a4f149c440494582ba2c324a0cd811642055c686493f9b5a359c2cb8d9e924305140dc414b829604aa48ac24f04a62ed2489cc5102aa347a487c1171d71240e00981ce91d708e411f856291d315342ae824891cb36b45b6815d1c59238e632814d1a5d23366d68e2d02b6) (q (ReplayFast.packedGroup 6 0x30c3198145090e40544f94091828a02440cd906701ad0f3e0a2837681af2c74048814512822bbc2ee819b01ae3a3c2e88b27082e02fc1e783d300f6167c21b4417964e0c0c048814503360dde74781b884e7120c40e4091963a17440a2901501220bfc833895b0fd206e421589f1074902465958b1d028a256c3f48091202a17448b9830f20ae06e4212842d085627c41394091963a0514595895b090a0eb43f490150ba2016c0478091165a105c20d8f7f082613543b583771fe206e418186a4965b2c742fd81451656256c242805b075a177438790150ba20be4187806f047a164c28385330f6a268c2e7871096572c742fd8e8f202a051417c81b8964f2c74592c5fb060d2c8e18181b8963b12c43004b1380de122255fcba502de322a356c6ad02be2c4a387c70f157d2c1e10e8f5484832c8c1208ccd0526377a3fec7bf04be205a3cfc79f0ff9035e2d385a10b52035a578c0c516392b8e571815702be305a571cae302aa2c1a365c6cb02aa055c5784b2384820a441478cb6963f2c7c0ae815115e52c7e57a815719092c76037907c906320c470b4b1781ea03cc02e9112962b317c6b9815b1c192c4618588a48653031c1944ae7860a2502167cae7059e2c5a573c15102ba2c1a387cae702b64312167c15719fd0a862d6843683e30b8c16782a10e1d04460f881f703d636c2087c111021d2bbe7de819a95bb156c53946af8d5e0c3a557d08d1cbd1f0e1dd905b0f8642b2531cb51155e34ca505ce0d18be055469447338afa15ec7ec441d883a3b4a1dfc3bf08651bfe0388f6101250456461873704f21d4a087c11514c6043c601436194160c3c89189b286b70d841ad8e4d06ba390a379c6ff0de51466399851906cd2b3656e8cfc91c72b34471436186be0d82439cd9d0b9e368a41dc4491dd51e7631088728efb20ec3ce877c90d704644354ae99afe2ba469849c995de328a2dbc2cd0b6e170c4624363962227221b0c35906c2391a1adc35b06c63912588c9cb02b62742569cad31afd2c166bc8d2d029a318256dcd31169e054c63348e391c635f2505c30f22462b6c06f465390e221b4329468f94161d343474afd8616419c0cd494d9fca2aac7ec4821950e25344104adb95b63d6a577cc0702b22be2575c2d7059a1e5c2da879a95d3053c5a74a15963228546af4ae7982e0544615427b84fa29d461e8adf04f629e2572c2791a3104c60988c3f04ee316a570cd2f18ca054c5a64adf87ce08ac61e4a8798ca2a1c6be4add82aa30a256dcebd1f852b6610481ca957327b455c4ad398ce05645a74acd959a05440ad8c1c959b34240aa8c30950f05645a647b5950e1ed2565c09f0b6a201a306c60d013d2afe6938c59029a35aa27ccb79029a2e9207ec0f501e63ef407e427b84f6152427c8c629573319c13d8dc4956f34d4635815316a501be062806f073d2abe0a98c689547313459c81531a35110e22180890f491a662b583e30d32130a423c5b5108d00a647687cf104e22c401489948efb0b543be47e38fc60b6c16a87d68ae315c4557483b8f3a2a8c41d479d85ae0b3416d879c8fa71f4c16e82db0f15083610683da956705345bf4ab1a02205440ae8b048fbb1f742db88168ce714ac339487b8a563b44326478192ce0a8444d457185b60b743c0456f8ae216c42b787a28fa721ec16b87d28f070b7416d8782955f215c16b87b8955709943a840b3816619ea11ac56d04be085411a4aa98b6a25f2553c92f0732223a492c9670b6a2492552d0ff07ad2a8e16682d10f112a862dd85b111892a7e16a8ecb1cca2a6e36686c105f52a6616a88349517101c2028ce68ce71434339864c8b3319cc2cc4475808a11d2543ca8702a2055461c4a879846056c68847b59a6e1ed46c24a6194c228f2540d0c3146509860fb826094ff1b24363902294fb12047e5476596ca31dc0ac8da08eb71d6c3b28b2302b62bba1efce0f19ba0a4c6f2425584a609546eb41b18aa606c41ef46798cf2389253cca791c3529ee6968c6102a62d2a53ccd3702fa335253acb4518b2054c6934a738baa153c2ab838320f92736680817f194520b641689cd1b1929c62038405195129be5008d0303163212535caf502fe2c0a533cbbb03063402531c111022a30ca399c36b1d4a1cca0fcc04b063e07e252fc207039527b60e284bd0539110e4f6844287cf2b941f38b26933f231422088ba8f971f2c4cf444391e6110c48249f393e62fb466d817b1a7927ce4f98bb102fa2e62422c845088610f442a4845908a110442640599ed601644ac4a5b94b6297c66c817b17d5297e0be8181172d296652c8a0f02fa2e6a52ece1f1a86055463949a3934636244d18d0b03022f1252dcbaf1a76061c64a4a598302283a52bc03300622e5a50ec17503023432416c9cd1059283e5f78d3f02f63372505ce3b1b9638545ab87571c611046505816b0821282e69f8175176527364e6875f193205e46464a0182fe061465249ed888210f447d49cd82d6059c66e49c182d2059c5c649a3934634ec0b48bea934705ac0ba8bae930b107c5c0471b8e3638aa470cbef19ba05bc6c648698db60a1a102c2050c02027c2da834109891f160ae8afe8e931d2416d82dd0f091e663e282dd05aa1e623e2c7c505a2238241bc9ed1346448237ac6f505aa0b6c41b424d849a1ac23fdc3090509) (ReplayFast.packedGroup 6 0x447c1f084c3013e16d429e8113101d04b623484848203031c2348f9900aa123c080812b0bf612cc1108081225614cc2c3908d0a5e2224343811310c6220c739412ba212031a080c303018e11a47cc805505ee180404084b3225614cc15f85d7211a121439688890af60dfc2b183c10b2e2082035c53302c205944418567067e2f9c33c806a818f031c18690491eee015408087250102074c110830b22e20c142b986b303560b5c2e08548820341247bb8055060a414c8b886010be6052c0e585ef061604b42b981ab0e92077409581f102d604041f183d909621ac43778561071609c4160416b826605ac25784b11f5107c609587491e1a0ef408083e309620f1c12687d90b861ffa0d5ce0d1bee31a45a88be31b8e262c11582530ee505ae3a48f771e1a065c24783e108420ef42618437095e1a5c2b88ee520de1f720a5cf5b048622b47638ff0825b18041828f0d21c24002080cc7502be2d8a06bc305018f423445240b98c8a20da049c101025a1eb465140918752031a02ac0550122024c3de80f481270154132809103fe024c1818e8f01e6004420d4093a11a024602a830d012212bc0488055012602e44ad80d70c6e417206bc09100aa024c05c85d504c608f411c823f06060c243008f3700b6031c049901509560e142288fdd0a661ed40898277108a268a05cc0550122024c2ea847108d2191c11e82390612291c25685f307921fdc27889ef0a66091c4664093833611a4452405580aa02e406b90670172015404885d50296448c0b58e830136024c7aa80111e7a256c79b877d15020e7c2f984170f8d05ae04884af00aa05ac891814b017202442ea895b0c023cdc2ee805b012a41f42c98015002618847f7906282d7019403382ac82a713e45dd40c7818e0f0483e414b80aa0bfc05c86f701b602442349015106d02e602a9067017104b60b8816b191504066bc8ccd02ce34b205cc30b16223ccc0cd4075907a0bac3f14055812212bc02a40738bee0c3a02ac0910baa0c1c7bb8f0d0c023cdc30a8055018640547db80950afa0054009807500e60cbc12283b921f901561838091079e0cc430083051e1a3cdc30a81a91eee17540f881010bba02e402a812d1306052c52e829d15c2244c30c86cb0b9e1e1a0a5c1f10296054c36585cf095609f404f41539546165c4ce414b95b6054c2cb86ca825b3b247a181cb00360cba02acf0d0c2a3ddc02d80550a963d0c88b832f00323d9426a40b98c0202441e7830706620c1408085dd08ca119c79b80b91e1a3ddc29d853905fa18542ea81ab0e6216bc287911681730c1c7868f770a720bf43008091079e0cc418281010bba119c79b861503521754113854b025a445c42d80b9029610b47da414b823e3d6205cc1f10ece146439584250e46296c0a581f701720d7c08d863482033cdc1a08ffb0886047c080847888873ddc4c18f0d0a7618540d485b709561f1c13e81530b2e29721dcc5390a761d9c28887f683571d9c288851503550cc6183809108d20cc452381b48663024418383cf0772184478681a91eee11a430083410a7627840e584690c0218c487484ab0c020d04198887f0f8e27542218e2702be31ea308c469148d0ee6048846908e243a41838f0d0c2a18041a083b884fb1e9442282d715be09f2175c2eb234e0b6c3904277838a1c3c55c89ed02a209dc68a442b8c222b340a8815b1829042e435810b147235c220dc0a30371105e0cc882e879f425c183438589e217541c48fb284f7035437b41ff819243620f7cae903de05740a88b0a82a7314c6908153167d04b612183850491035e061915c8123051404884b303fe17ec2f980d71eee0c3413d9097025a02f41e783fd90ca090c05183fd00f504b606b827b012212cc2fd85f7061a425c09643cf8efa121c531412d825a05142438573136a298c62a82530dea28b40c08d4884f7035c0a28091018618cc80a84b30bee27cc04884b30bf6121a06bc091096617ec0a280d7090e250206bc0d7012212cc2f985fb03fe051413d9015079d09ee4ad827b16250f3e04884b30bee0f3a1e4c23f018a07fc83e837f11d509ee2438a6081af024425985f7028a0c3c57e9015012212cc2fb830f2082024425985f71241024604880d703533d8451040d7896202447868f7701ae06a408f8633085a10ac21080bd13e217447ac41f195c629d20d4c091061a0c1418580d708363c347bb81a903e202f40cf812504f63e8c892853a84f7051429c84851ff60d0453185730b6e2bac32941f18122035c786830d060a0c2c0d4861508363ddc0a29097090a0d0429d84d48353106c7868f77028a425c0d483c3078215ec1bf85d120ee158c0f891791dd507c62bd81450a7227cc1d08fe900aa260c0f88aeb04f506a62bd85d10792172477585930a461dfc20b8eab035201e435d43c983f2425c2bd85d11e1a3ddc29c84d5017a0f2403c80a28b6f1b2c53c44d582961c8c2cb86cb1c3633540c38be6884b0c6c5518c4f0c862b9451f441b8ba23c347bb80c3033e013c20d8fb7012a15f400a8013002201cc36b82451fde073a20dc57b0bbe15ec80a8f0d0fd20eb43bf87771e1a3fa40618633028a052c39181f10b2e16dc53c41f1828a28fc388884710da04dc6a040d781220c2c18280d7028a425c2438a0b14c607c42b94417869620e206bc091060a))) (q (ReplayFast.packedGroup 6 0x9c3e688d10d0a09d438081f9063508e6277886081db012c18f855d0b5613bc85e82ff04960b041e388d110360c9411c868f097a03b2039c27300e60c1c18583cf0a9a012c18f855d0b5613d41248f770d0609121e7c073060e436c0ff43c989de13c4317427383fe01cc18384ef061615742d5854d09ea436c124851b048b0a140134073860e01cc2288487095a1802039c30700e6432c0ff83070aba153485e824504960f24478855d0a9a0914277804b063e442413943c983fe0c1c1e3839f860e23441cf424b8aba1534122804b063e13bc12543c79432364c39d43b98b9a28da1cfc1f912dd0cfe2d584ef09ea0cfc0e8426385ee3cca039c0730c0107fe0ff8307077107fe18385ab073e07fc02d90cb060e16ac131828b004d0ee62d5830b073f0a1c01341ff860e44240ff430789be0c1a1b0cfeb08f50d3e27784f110c50cfe1318286860f138c18343319d5e1fea183c30709920cc418ac31503e50cc61838100864b07e4025831f09de13c418dca8f0d6e2a5a183c4c90aa60c1c80a90ac862b1a1436a4307a16e1b52180c2fd15290b2e18a83ef0596232217ec04b09de2b144de875714a50bae2ae854d048a012c18f84ef152629dc5618a5116621d72156c229045a269a125ca2b219a41542a442418496012c2778240853b012c27789af149214c454b427d952212e454a4277808628bc05889a484c7012c18f854d09ea081c34141198232271451d42539eee0732120ca2b146626943ab8a40847308e451d423d946a28f208dca0300b623c208cc11b023228c201ac035006627fa11cc9b902ba2a420ffca8121860c920f9c4830d3d07c6029804d07e107b639985de83c7057439c40ed813e12443a2852d01d9077e06d86f68357435c0cd41a783ee07b20cbc00b009e03c20b2cb7302be2b220b1c1451fc63ad20a5c50b0e8503d62da899e81db2d740ae8d8e8123014c02882fc811b15642af855113f901562328486804f0154013808d09ea13c427785ab0aba0b1c1609087012207440da80df2012018402f853705fe1bfc4f7860d048e3b140a58a40812302342ae85ab00aa0b0402d85f70c0102360138091162e015401380ed011a02440b18197010203d42ee88f102ca238c3da81a38b2e10aa0cbc0c5060626ca0b2c5d70a66290c04d8b071d5503d64ad83051cf1024602a80ed011a39fc10e82c701020c0c0488ed701ea018c7f8409180aa03b410e82c7011a3fec73f83050afa009c2eb80810606024476b842b11c63fc410485970f690236076802700aa180417b8e7f136602347be416381860c144d9416180ca018c29c408d80c2013402e808d0186448c357410f85ee06e2076c02700e201542eb80ed1eee030c87b81b5160e043c0408ffb08d20dd41cf8f9904e215540e783010d49043e02a802701da06d487b857f01862c1c502804f00e2180417b8f5b01c21aac2f98d9881db009c09980550bae405404182af091e058404085fb0442065c7ec864701be402437f857b0156017c521908d03a606ac2348375075a1bec7cc84b304e2036c211835b2256043c01b83612246410c77f81e31e160b8436686d30c9e187c314862d02ca068c0b182d703321d4c39b818f01da16d415341638332058a0d1c5670bb218bc0d1814b034e0d3a0d5c161004e065c73b8fd8832f058402a85fb0102176401385d7202a0abc113821d0afa065c311846906ea3b647cc87e7096609c406d8413084644ac7ad802d03ca14cc18182450156073c033833306b605940cc81a2834f12f471441a3821204543a988c305be00840d1865e832f3fec0b04165813e16d42624161804e015430082f70be60584323875101bd05867ad894d01c2031c766414b82b631e425e8c7c80d71bf42cb87f2804f009c2d5806b00aa15741634117822e0a441478af7190e053c64e411782560a4c5998d57029e345a064cab12015009e013806b00aa032409280ef04e20c1416140c9804e3a3c0358055019206e41d18508819301ac01389411f7a07bc02a85d7091e0bdc300830305fe020411085dd0e4a052c2b38eff0da21b4c31c866d0c0e032408b83d300f6017407a411787c201540358e8f0ec6165c07986a901ea00642b080650c760ccc4aa83b503321cbc04f85b515961ea48bb860c8193203c2e78e85013d009e03580550bae05947868f77201e3dcc0ee81970bf60bdc73f82c3058a072c06485f304e215447b291170e46045c0b0802721de140c2db87e105b61f7a013c53b0a72237c013419782ca3ddc0358055201e07747b98f0d0bae0c1473f82c3058a072c2d182710aa215647b2911701921c8c08b860102c2020429d851d0b6e18bc16b87de81930324133416b8a96090c4568ec7039d0596035819a82c309043ea8adf0ee9052e167917c825b0a4c6ac412b994a2bec0a78c8c822f0c6c3914101a18242a2063c07f08e2050a035c055018e16ac2ae806b0581035e8328a3c80d7031c02a8a1f00aa031c2cf84ef0b52175c43281a709e2012c18f80d705ee11a429981df09663c7c15884f503ca0094099848f131e0bfc77f881d0f9a1b4436680432182045c336862901ce3a3c82586850e5641dc0f9860f00d61c0444186f8818f031c2348055025617ec0808f771e1a020429d84b31f463b641998221032e123c2ee8eff0da21b4c3368607025a) (q (ReplayFast.packedGroup 6 0x6f62458123094a06f417c81ff129a14bc11891a6847305e40c6816483ff066c85b8112837b122c25283f30dc61c0c09e846d03fe129438186e3057a1b9c1a18387207206f20ffd05303f3007418e836b06923cec35e830e837b111429991470a7206f40d641b18dc611ac23681fe824713242fe812303e6035c77e81f9036107fe01a8703027a0eac829801d0b96145418e41f99fca3f647b18a4281af035c0cd41f385fe04be7b582f88247048c09781d082cb05945dd41d19dfa25340d8c75b0a5e062c0bc8ca30353300c0af8af4825f048c18182f9091611b429281b1025e07443e981a902022b4a0e8c1d1091504be245846d03621cb43ad81d1025d06c67f281b11fb1079e2c0815b0e19074623681b11fca3d042a583da83630d9c52185931d8d03b6470901501d906a62b786c50cda04a4326871c829716d43d8412f894608c440a825f0f7104a640885b51051048e245819b216e034e1c48f1907b619f41fc855901a5046e1b38a72823305e45374113822604640c28179031a2e7a08cc1130822343c0c08bc88227044c08c89dd1a0504660b68177174d044e2088d8c820b3e2c4a24101933610fc4a540fd80ee19f406940ed86fa2d6a074c23f20b9035e85b80d103b5034e1c28aa481a3040c882810481230fac3e1408582662962039c4b5124d01a606e8fce80b705b4500404b89323bba024c04901d1010e0698286808309a43754035806a01a40d48042806b00d455d80430096009418f85ab09de016c4c690cb158601cc84b90d704ea010450680330e2e0a5c17590bd1505016e01a8abb0086012c012805b158601cc84b90d704ea010450680330e2e021202dc03500d2010c7c2805b21b227e202dc03500b626ec0af8a92810b0c2c5414069806a012c18f854d21962b0c034902b006a016c4dd8085006a010c7388a2702ae2a4a042c0351576010c02589f90802035c1c984eb156901a6274804280b700d4021841521ee27e45138155006a2a4a021c043009e014c02d845b0121010e01a8a3d008603b402d804b063e11447b08f7f08060344034837307620212068c04b006a3ee4561835d004a13c427a8107025204bc09189f91506283406881fb06460a4c457408580b600d47b08a3d010a06dc08040ed80960c7c01a80fd131a03b451e8abb069e10044fc88d1020300d451a40fd81da03f401a805b09e213bc076811320ea28f455d84b915820ef4025859f0b52040421e84010b6a0c844fc913112b904061a780eda19600d4561409186aa024401f803d007600d42788ac314ca2ab44f2814a80b7016c27280ec81fb13c427786b681db00d402d8a3d099e2b04859864b02e6283206bc4ef09e2423a042c03514c23f9406b405b80e6016c01a85a91cd901ce27884ef0a6600d40258abb158627e4200834e80b700d45498a3d047a05743f389ba806b0c1c02d8035009e01340cf405b806a0c1c02d8091007e00f401d859f0b5213bc278886708b2293c3a3873d0e7e1d0c2948a8d1f99016e01a800900b6134401a81f300cf11a478f405b806a00e40424035806a0c34865803500e6019c02d8eaf023623c41808eaf04820c0c0bc804b09de2a744d88a4b0eae2a22033c03500e60c1c080403581da0c1c08c81251d1600d402d81190a9a432c183804b063e13d40338f770d05019e2d5855d023200d4183807300b603b409290cb0dd20c1416085fb05620c2c033859f06020c9414280fd0595046601a805b023623c408c90cb01da01cc183804b063e153427a81b103a21a0c0318feb03e50746025831f09de207440d827d03fe2a320d8c73b148226fc0ae8a968237046486580ed00e60c1c84e873b14822a5c1e3815d11a226fa08cc0ed00e60c1c2cf85a908a219ac1b490d70875019e07680730ab616a41b0403581da0c1c01a81251d1603b401a811b00e60c1c2ad85a90b5613bc27a81f9091211ec7bb917111d207341858284806b046c13b80ed00e60c1c0258025063e167c2ad85a90aba16ac2d284ef0a9a13c427a90cb049208e485e868303a237ec03381e704ea19ac08c90d7086a00d4776824506a2281c301866f062a06c43098685077109160258025158a2a141ca8abc8473046c2ae854d0492432c0768073060e167c2a985ab09de092c40d8301053a0ab42a482450bf20bdc17f8799050a3ef411c4245860e180211cc04b151a12e4888411b860e03b42d585a900e6167c468839b090d03b6076830d01da01cc18384ef0236016c11c90cb067e206c14e82ad05fa16ac02d833f05160c2c2fd89ef0562126c3c2423980b616ac27784f5036a0c2c14381d113de432c1238a9713f60554514411b81da01cc183859f0aa6295430041018b3e154c7b4860081db040403990a1060e046a039c073061a091403980ed060e15742d584ef09ea009c12982851d6607cc11c82c11e6508e6131823884a70c24039424580e60c1c2d58027048a016c1984245860e009c07680730b5613bc27a839f03e63acc3fd40ed80e60c1c2d584ef09ea009c0808eb3051501ce183802700e6016c18380ed061616ac27784f504a60a120ffc2ad079103b6039830703fe03b402d88f10bf607cc11cc3bd104a167c2d48469226212ca076c30703fe01cc865805b01da19ac09481b700c2112c0f940ed80b6012c18f84ef09e217ec0768239078e) (ReplayFast.packedGroup 6 0x2a9c45e425389424622018c5ff0061092e874801481af14bc06b875a8063137c0184035806a0ca2124c035222d023601a808c848f00d420e406f806a01ba122c03515e108fe01a89f6847700d489f4239806a08ea107c0350f91081e01a83a483ff00d41fa41b3806a06ca0fdc03506f1052601a814883f300d477441f3806a186a0f3c0350755078e01a8660835300d480b41a3806a406a095c035203101ee01a807a824300d42794101806a158a07dc0350b5d00c62fe81210062068c095810108fa3e544bb897b03521b4435180fb113d06a676582f3113d068e8b68120825700c423e812b0243048450d4101806211f4080812b22da24c42da897a825745b4193410182420402091c25f04b10406080897f12d6103c45a41218b6216ec4a440318bfa00c208ac2d505ba1e6a00ac01500360e3429a40d783162722057c1a90a5d02a63a080ae806313240548031091604ac87283d71e3242dc1fd8f4f00ca0346078819a815300c406884c921ca122c371813d0152035c219812301fd035e24586e308d6286c0f3848b0dc6122c23690e507aa214c2c9805f1cc20452054c48b027e439486b80f321923fac13a805d22ce028c7f2866901da2e2c0548037084e1c5c2e78768806700cc0d140d18062048426480d1091604ac73580d682574394874832f00c2214a068d0d70916078c0ed80f3062e42dc36d812b05fe034476782dd05aa16c43cd41e3a1d23fac032832e824300c424584c90dc6078c090412380ba214a090c46b21ca07cc219903d0832048c36185c900ca018c02e8121066e0cbc7f2801b047a3d6c7b58ff30aa20b020f9c23103cf00d487282690756172c14582870cd2112417f8f8f0a3d078e87290d701e643247f5827504d2019402e82851e820cdc7f286690c4e02a407680371716109c7ce82dd0b9e1b7c38b41d185e63b2a0d8c137026a235a0d1c96b093e25fa0a7c8ed05a21f3a0a3c2f30fd5046e07c8efd1961041e2c38ebb204503ee2958f1d1031034e06a8fae81a303f40a7406b930a4342019c4a112a100c601880d300d6132486b848b01a22abc0a3827500663fac864805d1fca3d043798b8b084e02a407685cf0ee21c5a068c03101a601ac26490d701a217f401981011fd603b402e8f4081a300c4069806b0992435c1ad85fd00663fac84690c900ba041c13a8fe51e822e2c21380a901da07ec2e7877101a103b607d90dd02ee05cc5cb403181a601ac26490d706b6122c01883f3155e10d413a85c900663fac864805d020e3f947a086f31716109c05481fb01da1f842828e970c4e1cac38b81e901f6078c86e40ed83f616c4153864f0b761cd4785403181a601ac26490d706b6122c018803302663fac84690c900ba041c13a8fe51e822e2c21380a903f603b429685cf01f6128c4af867d0a0103ee7b38da681db259c3b68769054a243c107403383b6405409583030ec2273c4e888c302ae29aa018d0d700621b8c0ed901502560c0c0d889528063435c1ad8feb211a432402e810704ea3f947a08b8b084e02a40fd80ed006600c407d8a57172a2e4456384a30b9e0e4c48240ed8b620346153864f0de23c2a035c0ed0916034c26485fd01a207e47fc811b03fe01ac29781a301b6050403b81a984721d6a0d1c75b02f2062c0d48d7a82370bfc11e828710d209b437b40d1891603440ff846b08da046c4a6852f03463fe441e823f0eb5068e0ff813f20a64584222411b83a207fa068c48b060608f485b80d107e6068c7ec8fe5023601743618435084e189c2e4905f05b621c2068d0b701a2109c31380b50b2e079a035d183216e077c21380b500d6165c43a89ea82a705dc0a941bd950e06f444440ed81a6132424580ed07e607cc10341a38baa11ec2a785570345081e2f082f903fe090429782071fb109062f089d8840f42dc0ef9183086a109c05a85c920be165c035852710ea38e20f9c0ed09161b8c0fc81f31fb208c4103823d86061cb444485970d262a1a0f9c48b027a07e41f98231023607cc103d1a50a5d07ce4448303047a3e8c3f0411ba16e3f9402e86c3086a109c2e4905f0fc103b62f0811b05f203b44ec8a9f154103b649291a7094607cc076411b89161b8c0fc81158462074408d82e105fe0c0c2518ecb1136215c3c086cf022a192414c41f984d239ec143820705fe00b475a90530aa21a0a0f9c52f216e077c08941a3806a066c47187b515e2068a0dec5970e5905860c581791955046e3ad918306c5034e245811b0992034c86b83f3086a10cc2e4836b0a72397c0318fea81a717f406940fd939a05b40b98c8a81a700d408d84c9091603cc0b080d301aa023487480fd028106c616a8aa081a700d407985d50db61a3406985a1214a29b4032806300ba18ec29c81b109fa0a120d8c0350b26175403d414f9a6a443c0a78b5282c300d42ea86e304d2459c0d8846b1fd611b42d7863b0b9613f4287860881e703cc84683fb1e31016e416805b14de1d7c646412b905a29bc3af81790255048e21884330b920584361411b8bfa00d42458123094a0fcc2ea81bd03e60aa40fc811b0482019415590f50c7614e4146828701b613f420c8511227d09063618435086614541b38674823700d41f986db033611ec7cb811a847f05e46bd41f987e61b8c381813d20a611b40fc41bd837a3f2211ec5790c2d)))) (q (q (ReplayFast.packedGroup 6 0xbc476586d10d461434496804f0cda19042ff82691f7608042c787a714d208542b6825f02460d042ce809d090a0f841bf821e8497099c40285e105ee3d7c75a82210496223c3d390951262456449642678caa24ba027c80504d23e1c7c582c7201e013c17b888f0ab2080448d80f91266163c8cf83130d9e19fc14f86d10cda1e9c292864c849709a42eb82f70b8a3a747c380d103c60c6210fc59306460f6a108c20b125e08cc2d9892a841724c42d8892e840712a40fcc34b04050306060807a83e3132426f84e309b605ea048c365012107ae22884ba800b001413741e1800a0c720cbc005042105ee00282a48233001410f410f800a09ca084c005049500c60028030802b001400a40f1800a21a202cc00500b103b60028958808700140214041800a0102068c0051e5d033600286e4812b00143714067800a19da029c005071d014600286e0809f001436e404d800a145a01fc005088900f600280cc807700141644039800a1b6201ac0050dad00be00286ba804b0014304401d800a1aaa007c0050d01003600285348017001400e40098e2a3652002c04f009a00fc0058009007200ec076819f012a00141cb8143021d0016027804d01da067c01c803b000a0034204806716450036002809501da003c0268051078207c40fc8266800b02542eb800f009e0134028805301a242fc0028b070afe00d4029804f009a01440688005012a42fc2bf8fc3072203b40cf800f005e002c004803900761024055837521f207840dc876309ce3e2c01e87ab06a60bfc077800d03d60094188810909ee182a033c067001d0346076804d009e067c00580d101da0134007804f033e002c78f846901e2229204ac04f009a03b40cf800b0012050408c809501a1046600580090282013c02680ed033e00e401d8119037100f6027804d01da067c01c803b02f600f40a889c08233003c2fb80ed009e014c300802705fe3cdc259819708b60a841434035878200d2076c00f099203b40058009007200ec08c814301ed0466253800e81db135c007c0ed001e279c027804d007200ec0cf81db032e0cdc311875a81db003c4f3803f009a002408c8095032e13ac3ad400f8012013401f831b0232279c01c803b066210cc007805306760cbc39384eb01da0ffc105433b807e0c6c4f3833100760cec2708a8b1c92102c678433b866200fc01c803b01da29c4202840702ee2e4a18dc03f00760cc4219831b0676128c24c875886771cf424d874a866f00ec01c89d68663013401f800906620464027805308b50cc6026803f0072014c49c890c8653061c64c432782e62ef201ec03d007200ec0bd8c8702de2e820bdc03d007200ec0bd43258b0e26da0bdcc9d176a05ec67d42a1807e00ec2d182a086473bac25941e1807e00e401d81e084df0384137814084172efc0bb81731721080e10184531f46082c2d3859300ba0c7c44083d4863f169c7d1863b0e260dfc2bb829c84073e8c77582030b92164c2918e95089e3e841f683d5000e153c2248506863b145c07d421b8afe086c080431b807200fc4f388e703e10b4e16a868b20490ace10b82d314fe0aca14ac5771fd109f60bb8b788423132c13e41f383e6217418d84a1026e3c0c77d41f3909a3bc404f819903e60c7434a8fab09862154108887707c64514421421184223bc42ec860084233c1c778809f109a07cc18e86951f5621540cc84c304220a520f9cef1013e175421c87090936126443c88550712165473590e10b8e07cc30481e302810c76302831b88aa21e2059c39301650c5e0c2817f19990c5637e85e5088d0c1e09a82cd1a690c061828d008483090405442fd817a4362175ccd302ce360a0b4c1db21ae05a2173cd0f1a6a056c0ae8c21161e435c80a81da83533d947da85c7035103fe08f90d70cca03fa165c0db1ec9034e23480d28563284467542ad842a097c4ef42ab8b1214ac2cc850c853b164c77581011dce45e209dc2e707a21a446e985470a86197409d41d583aa07647758994848b127c14e410782de06246ad40e9820e027a037c24500de03a2083c5b5020d0aa61b98fec820f041c154893c84673e740404107900e0bd40838929026e150448e84a10b1e0ab445f8fbb0bd21b443518891225624dc286809e820f201c17a82ad117e14f4083893b05561b3436085bd1092176c2dc82b0820f3cdc08384a3123a39bc81c848d126e201c1659033013e21ec3d4410791ea201c17a853d1f3e1b4431c866d020e24ec165809f0f520854044825f0c9a08cc4118525035e3b2449a42cb900e0ab445f821d059615f444883850d4224da083c2ad117e16f408385b910920ac616e82b112690b2e15688bf043a15f404f838506750ac67ce87a8855b0abc15487c68557162c49b90390bce2472154c5fb127616c404f426d853a241c2ff826c854b00c4276426d84da241c14ec5b1120909b648081990bf6242424d8587120a39cc479414f84d609b208ac115029d0a6678b849d08190a5e54d81d0843f087c504402b922a00aa0b4c169186e2dcc0c18c1282d30a5c5c0816918410a5e0bb816d16e10a2e09a813711b109f6263803084ef10bc1eb859323210466051895680b720b408c805a84e70e2c1a2801c828f0bd40a3426d837e0a12109c2130ab2158477a835684c70d2c7a883f707ae153c02e807a84b3) (q (ReplayFast.packedGroup 6 0x2e7c34b869521ae3b9472e8b1f08c2061c2df897c808717ec2ff81d306fe12cc04081f31cee15ec02581450592174418683051e1a3ddc185824b0742032c1e083c3070e025c0808043051a06948958294849717441bf857b065e092c14e8538865f14ec125c2e31a8234e42cb8d1c83a717fc04f804b028a0b240cc8485068234341868f0d1eee185429d89c281d7027c17383051e1a185469f8d4707c6246417688b8810317fc04f85fb04ea009c040804b0592051431f8d35059a092c47740818bfe09d401380eb0442020404a8f37211a09d4013809f0332126c198830d1eee43dc197801d03a607d2198c75b1fca29140628a4313a10cbe13a8027013e0c347868f770616185400e853b03a61e8c4e583e30ef103ae2ff8275004e027c2fd832f03320cc4477849b1e6e22e484688c507c603ac63b918b186d0cc62ff809f0bf60cbc0cc813304ea009c166833113b642344c48c6a8663027c24d849912d239bc2408919211a26241f18c2d23163192197c5ff04ea009c2fd8a7d04ea009c04f832b060e231445c88ef0f2a39ac467432b893612648c7424b828a0b240f985e10c7e34d416688c50496235218cc319115617ec195431986320cae33188a88633229c2c385ff1142126c0cc8e731125080e1a58203225610cc809817a84ab303c0b78b7e849b09545e7824f17b107861e183be8213079c08481e080db3e6c253838908fa15dc81583eb076e4054036421f843e062c0c68185170506ee5d88189192d00fe126832e803b087418c80e101860874858801d00c606ec50280e121ee01c4061821d007e3b640028a12807f2b7401f8b08803b0384061821d216243dc038830520a63d5c7ad8ff10b5a09c400e8ec700160cac1c090fd0a22118a18cc305058905ae02f816a81c3090c07083431ed60ce410e83190b460b04163854b115a06fc06a83310e4a0c141a2433180ee2444198800b068e0f521a2c60103e2435c4eb433180ee24441a2800a848b0cc4122890a86330c64070c0e1069b087435443199f16079c2eb81e301c20ce43928601115a3e2c12181bf007e0c647ab403f8e0600fc2358df28633050c03b90d703e20c144eb40e18a960d3419c8725060a39fc7ad86010692268407084eb063220221a6c3390e4a22941a4c1f10c010d0e10e903704863af417f82c0867f3d04488806106990ce62a582f706710cee0a1807713ad01ae868841f16de05cc0354339a24e3d6a102d05313c105367378204811f0b9c0b4814d011d0cde06a827b0c2d0cc6251826c807700ec0f3432d865a128425187b2865b1f0424f87ba85330ce414c43239bca37fc1288bee82a30544582423b8ce208ea0fdc125135505561e981fa801f003c0aa413b892604ea0d4c5d3035101560cb8054863f065c88440b7832e25ba024c0b7009109361bf824c863b0bd43f882db0d65099e17682f504cd0b5618e82d523390c763c682dd110d0c46165831086370bbc172825886333d6c73f904d00090c5e17a82ef11650c4e0da89b286230b0c1388f64826304c42cd42a585420a940af82d396b62b440c48afa81e317540d180f0859304dc09a88d482fb08fc6698d3502fa386211fc3171a5a062c645404d831606345c6402f809a078411f802e824b40544a08305024a0b4c4a080bd21b234f407785fd048104960928940848f13b412383d481830f140604125860a0b4c86b81250592055c0be8e16824b2bfc0ab8cd081df02f40928f870c3a03ba169c2d314c613040ab8aec85a7307c58680e70106057c53142c995fe2c340be8b588413082427f84dd1fed0a966388c0903122dea150ce19199a06245ef429f853e0a840b9817715f640545c742a191c240545ad429f9b1a329458d8189202a2ef2139c0830a4109be86b90db037108ce507821f843e060c0bf8b8e843f2e9c0c48c8c82a3087c0a8815b1835088e4ad90d71359051e80a819a81a333341818cbc809f3c3c020404b8096088402785ff01d2161c196870a8097012c2ff896c809716d402580810e21012e11085b5009617ec31f84d91dfd012e11085fb0b6a18fc77f86cf0cfe1b44351814712e2227440b8f5d009625d44a780d105fe16d40a38971044217ec31f8eff0da21a8c40b889d1eba25d4367867f0096253c134883b0509051e2da82210bf612d41348233028e0bfc14282231dfe1b3477286d10c8211247b590d7060a0c0c17091970f7e205c3fe886f042a0d5c191809d0169051e25a85871f0e088c09985e30da21b3c36686410cfe3b9423081470b6a2274437804b01a2253a059c3590165099e3eb85c30fe9098e54d869a84b31fe42da87f483f316442e985c909620d2c0fc845307ee0c7c1314155827e00fa047c1551b0500e60478038849703ac09b870718420b8486b909700b5087e6818155185d08460f186f68417082c3cb41c3838623f42d888fa8387070c2fd88fe83871ffc47d81c30b6223f20e1c24b0b0e23ec29688f70386020410888b68387092c29288fb0a5a23dc7a190e51d9215d410f81c30e32164c28f424b9116092c45b839911f5092e35c888b1de61b44336864d0f423e7447b85b311f5087e47c88fb0a561a844454211907e0b34733420b8f1e0e643d74201911e048c49888050ad2013c16988bc824717ec4998259009f0844133892f100a082c447824b1266) (ReplayFast.packedGroup 6 0xa3600387988517001c3a44285800e0c7a05bc007016d098600386f484a7001c27d4045800e011206cc00701b10936003889a8497001c40c4249800e205211bc0070f9d08be00389168457001c4b34229800e23b2112c007090d0886003897a842f001c46b4211800e1fc2105c00711690806003899483ff001c45841ed800e209a0e9c0071335070e003881e8357001c41541a5800e25920bfc00710bd05b6003878882cf001c2464151800e1ee20a5c007091101ce4b9814b02da01ca0a5cb0102ce2c3a09dc95b0422229209cc13902f2061468041399af205b46964113822640540d5805a8247044c37b80ae821b3bf40458f18820b07c46a540f782de1f1207acbc701ee2ec486b8ab281d7049407b40cf800e1e4c2d88790805f00bc0678b3b04522ca2067c22f045a36da017cdc11bda08ac5a540078bfe001a00dc01b002600ba065c1191ea9025e09b8096802f009c0cc8d828023005c00881e3001901063f380d500e2168474f86a900ba010406f40c9861a0072058ccc3032e3302050c1f11cdd026e4398d6e81331dbc26b81a0810f09341914085810a08cc1948bb2810305fc0c18b9880af3bf486b80db0d86015c45240678116076a025c0070c01010e0ff8044800f0264021809b1e6e010c003804b0ca2066424d8067004e05142c388d3010e080409b8d3f060a094a025c00701d202040038043009603a479b858711a6070a033c04300ce012c79b8099013716d40e1409981d2001c040c49b0101019e021800700ce3cdc2da81c301d2126c074808187c61ad477f40678086019c2da8043000e03a409180870a8a16cc46040678086001c07485d10aea0d0424280670102161c105812309260b642b686d10c82021c2a2825910fa085412f86a721220c9423f809d07c20dfc14e876b117603d414c4087844a407c178887c800f17fc003407382e62bca003c0e9010e001c0448227096a17ec1c8804307c602c42d9807301321c4c48f809b13a62d9c220834112c1026e0038227010e0e4404483e3016201cc04c891f044239bc0a28e6f0bf608841458b0c81332d8c6e6809b0132017c0098341039901ce0218087000e02240588227096a17ec1c8822101921c4c47884850552028403980cb169d028673584ab0266028404482d1042e2d3c5a98237097218aa064c0cf010e0f8c0038089044e17ec1c8822101922d3459e82d10f3d033e04383e3000e022411385fb07220884021905d01d502c604383e3000e022411384b50bf60e4411080430162032406780eb81962d32067c0870112089c2fd83910442010c5128b39019716d416888c6816306bc04383e3000e08a405840c99f6e3f6448f870511c502c604380070112089c25a8391033202c47db891f1af902c63a6918b1631001e043839101623fec1f1856b096a17ec0218485000e16d444b8811055640e44a34007810e0e4438f80b107c615ac2fd804300e616cc2da84b5128613347b18f890ab2158487283710a4a20442c484bf091e3f1c00340b18bf6052c02140a5885e0ae41cb40878bf63fe42ff80870086032404380a5019603a4058845d0442010c1a08067004e051424a85b5060e213a065c0b101d2117411080810f6204e416881451fae06641808d2c819316d44a140b181623cdc55440b18246250c2408340814b088402180a18b6a231a04bc1992301021e2d98042810316d4021c5fb012e0be404b830305fe0c141708087026602040f980431e6e17fc04f8199044209a47b5849b22820a1486b86d30892181c316818f032202842348ffb03da25e42f6880104be1e8a050c09d1aea02d46ad829304a21fba04bc087010207cc0218f370bfe027c0cc85fb0ba2025c1108269067a161c24d86870aaa17742348fc11b1a0f84124842e812f027c8748097091e126c24c88ef123225a44a483f308a622cc15a82e50fa2439c4c983350a660c847618e34812f43a4099809f012e23bc48c83e31d0a1a5c31480a10fa23fec8738f331292264c19a832105c638ca050c2d11cb1025e04f8199014222e440080cf1119021e04081f300863cdc2ff809f033217ec1958087026a025c18280a4812f021c09a85fb0bfe027c021832b010207cc79b8199012e029417080b1044204147c5858722823f0406486d107c6165c33687a30c9a2002058c8ef0d1222e2052cf8711de22e4050c58707c602847e0409784ba0c0c7c388ef1172161c34c40878bf617fc04f808103e6066404b808706060292043c08103e617fc2fd8097013e066404382ff014b3e1c1718d02810f025c2ff809f033233f404081f300863cdc2fd8d01065633fc18782e1014a3e2c0438f6a814b025c5924087a1ae1c146428b03021a08b404387a30fa2163c2f540978bf617fc04f8043065602040f98f3703320c147c380eb1e1a185404f809707c6070c48c88b909560bb4795826c812f0b8c69c4087816208b413040438bfe027c2fd804b0592051431f804305ce0c141718d3e808702040e98e770af6012c0a282c90bfe027c0cc85fb0ba2010c68080971a120f94043901502aa2c0c88f8ab1139e08b474882430f221e6c3df813b0fa1021e0a2809f03320b24684808721ae0b8c17c8150810f2e7c64281b905fe0c0c67f8cfd021a07dc153864f014a021c58183ad1a09025e31f819907c20ea41e184c30336))) (q (q (ReplayFast.packedGroup 6 0x59c1c1800d002200547868079002615fc0144079875e032c09583d680530e0c00a8f0d061a0ed4199802900270254039400d812a169c2d0820f0b5a0c3405e90150026457400682870a9601ce14c817c802702542d380bd0b42083c7bb915d05fa16b42bf85770146004c0e682890532016e182817c801b169c03d400ba02a010c0cd8007a1ae0454087805b0606002c08a9015021e07c40068073025a001a039c29905160bdc0cc8103038d003680a88ad0a96059c31e821b0019001e00581f102ce045480a810f05fe002c0f8800703de435c03c828d033201cc0e38157096e34241d380c080f34054456814f0c7a003603c800d044904b604a82248017045480a8941134201dc06a800b0282050c102812d036e13b417b814c825b045480a89111281045617e8e7109c60492087c8cb1e81041e80a82b91149040e24d829481a701dc06a80d3034a050202cc05903fa042205fc1030a1202fc1878113021e405407090530796041c08a81f514be0a0c3ad4115819e045408ec2f305de1dea087c11b1f25040e0819015022624443228f41061e0184083810f022b2d6c0ae8d8c821f09043768f3b13a205c40ae8b00820f334c70c81711b05040e8c9811281f301dc06d9053021e3bf2056c1b91e6620da014c54b0051029e05683c3014d02c608d85f91f0e009a04fc82f13822afa04ecd73025a32ba040c081176206145f64081831a060c69e406993ea02040dd4041808234345e381831b5501064c389e2807315fc7a98039001500a608c87f68037059c23b40038006097412c801b00520bbc034809d009602c476586cf0da6192431685bd03e6027c02040b1813a0724001801b00d202747ce85b9132501067c5821d01c202c42b28f6b037e035402087e705720142058c26900590276014825905de01a40e98ecb0da618b436786490006006c12e804b013a027c0709015016207c4068c08f00ae275a058c4a1094608840508150813f0bbc24784a9032e054407c858304a206540c9813303f5027626b801c80d3006c03480028053006c014800280d317f47af82f702360932014c1ff0b7a07cc7ce85b90631006e12c801b005201a40ff836f116501a609a82190b120aec34e86c903a61b1c08e402980d208a200dc01b04b200a4034c5bb118900a62b481d68037174c12c8589000608a40ff821905d204d415d86590cae196c32086490c5a00a42fe809f033201a40a885c7003607540fc84b104fe079412d8107053501a607c8499031d00a611485fd03e60b3409a81ff04b2086415d865b0c5a181c32c864105d2174c001809f004e06642ca80290bda06440c7822f04a203e41bf821b02a244ac0f28de080530ba424c849502a2088481c81890401000e00187af000616ec11b4003805201a4068825f0162027415c8002813b0c5c10a858904be15b416e81ff03a63bcc36886410cda45ac84882570b3a080404e81d507c2164c217815107b608841bd845e8007012c18283031abe265c02b8002816300a4068831704be01a41138103022a0ae405841158b12097c2b6822705ba045416b81ff03e63bcc75a86d10c8219b47608212820700a4068831703a60b7415c8e16816337b470c830d016204e2068c029105207b414b87ee816337b41398647169501a601480690952012a034c02902a208ac12f806903a622cc16e82ef01f2012c06881f109ae3bf486b895a80d300a40a8822b042a123c1138eff0d0e1b4431c8641212201a418687bd0206027402581f1060620da034c25f02a2123c02581f109ae25e4041823505ba0b5c0ff81f301f201a4058422b9052098c0f6402984560abc12c856d044e08b42e282d103ae00a2116c22b04b21654174856d056e075c32c822d03fd08ae12c821504be08ac2fe856d21c216541368229110a0c6c1b686c50c8245ac23f85c513bd09b608d912d1f26009c7c38fa903cd09660f685bb101909360138f9284570b8417b83030bfa0c14115809e845b15b432082ad0b0a0802115c22b04be093411482dd0459093612f82d1045b06646af422b83da0acc12c41d9895e1d548224189843216340ec83b30312096a0dac11b11b906be0f890fa834b046c77b4151845616ec49141278e524024452411b8bfa03a408d81510349046e08d8127088210f444a41a5824e12642d185c70bde17c471f82c31f0233cc0b881871b4e41245fd41518b8e210208dc5ef05ee168c0a881270b8e0b0c7c0811b061a0c2c7bb81b520921264116411b8932066408d415185ee3d6a093c1510b8e168c17b8f5b024e16c43db412782a216c40a88fbf0d8a1a8c31c82dd0b8a171c44c89631026437c78e81271eba09b429281af0c4a25720a8c5c70b460bdc7ad81510b8a0694126822b0ce60922122cced0cce338a003c1b7000d00ce1228032851f0624193422da0a607741478e191bfe0f7c169822d019d0a3e16c829119a6330c65d8ccb045a0a3c0674291830e2f645ee8be5045a0a4406742d99602061c56b42d5828a058c06a8f6a8593435c41b404f84d2013a021c0fd05d634d2003c007008500ce00380328573001c1a442b5800e240a03ac00700e90aae00382d48363001c0d842a9800e0c720eac00703a904560038114854f001c3f14055800e015214ec00710790a66003877c852b001c3e94029800e00a2149c00708e9) (ReplayFast.packedGroup 6 0x12a40cb80210606099418685091f0220da01cc01705520b6c105402d804200ec181830d017e0ae44cc4021816200ac010801d01c24054016803101a100b6047904b03e21c6a010c02b0952013c77e8049032e087426b84d3099e014445280710042448c0168fe5216209c401c8ebc8043438c00180ab044e0abc81a8b1503ee019c01e8c351b4a32bc010827906be212c32f85b105bd019e63a815b1b3d014e0018597008a173c725405180560d32027c4a9032e087416380dd09ae03aa024c197202a01245738e7e809301dc02484a71f750126015901502d6028a01cc1c1019900ae0158f8b027a013c2d0803b010500ae10e8eb5060600ec1348f9d1f163b6401683051ed6159406a87e7028600e445680e10a9601dc05b804b09a625e44c083d90b2e264447240178d6620cc17787e4800f001c1828007012e001c186801700560a64028904900910146003801721d227840a28671149a036c0ef83f30232014c028806b03e23dda024c02b000e0c3400b90e913c2051415380491eee0984026829d09360774043404d8dda438403c4049800e00ac00b9171028a17f4036807521ee0a92017c2a1009a334c0c38be48057001c00b82cb002e051400390e900561bb4870904900f100ae003830b002e0c3401581f11eee2784338824122e238641509015017a01240e5802f02621e1424d878a805705141c484731d1a0fec8c682410541001e003801721d2051403e806721c21bb4015864500f100ae00b800700fa01ec03385fd04c2066437690e1061e10a429f8859054e01cc4f4802b02be0a7a015c24f005640543564067802e001c0a2807f061e10a4033808380960ae4736407f802e001c03e807b0c8a01d48468123015e036c041829e80fb001c0528017028a11a403e883104ce02a203ec007002e051423480d5231a0b2203dc069231a464c80a80d501ad01ae2a5809f0485004e57c816f159d001e009800680032334000893f007b056c12a40018002230c2cb84968027005c0a2846f08d239b401340078606005c0a28671000e077c80a86270532275c23686230f3a08e42fa82b8800f001c181801721d227840a2867100f6004c452875b08da07c401e8ad900d601f400281490be2012a01ec8a503e20bfc1818243053200f40748199142a08c40b6407b802e19c48c680d5020e17c40f1406b8a96090c3fb90728027005c4f08e8f1d4e189c031829922660cda003c303002e2784338807f0532001c009806b0a96090c456807b1d4e0234031809f8fee073a035c27b03be02d4035842702b62142009c017028a004c37b8623148a038c1ce84728027001c03f82990606027c00b90e91d1e3a9c82580d513ae019402e803100260fc204fc30300fe0a641218007114a1cb40f882610332059422482a704a21ab2003c07f002e19c480a8007122201ea03fc303002e01fc8c6901501aa24440de407f802e27840a286710c4e3a3c06d8e9b03be019c03d805100fe01f426f82f90bea040436183a70e25019e0a286710b4211ac09d405b87ba236a021c08102f206345c2401780b6036403380431d1e005c04f80cb202a054a078ca1d01e903662478016813f016c0cd805b1d1e019c07e801780b6019c00b8e8f0086027c80a80d91281005e02d806712b607c400b80e881b307c4013405b860a025c033805b1a6a38640be81811d1e03645f2405b80ce016c0c1818d060a34b202dc09700ce03c408f805a81e3019c0788ba5017a4054182819f047e07c47478a6281e3019c0c28305047e2f7c747901514f5036680a8ab6812f135c013406781b2019c07980f10bfa0984013809681e30be406c806701e203cc14e84a105ce040c13081971282256c80a83768207066403a8d0281b30364013800c81b317f40ce830d0532135c081810515ba0362082c8ad01b1040e14e80f101e6128408240f381e62a640bf40f385b60b3410b40f1826a04dc0d882db106903660f8847680cf019c253802680cf03cc078829301b2051c03340f181e6033e0f8895a819703f45338e8f028d030608e80ce816300ec025409181620244060849b0385030617d86bf1cba126c0e887ec8123024405884a10142092c17d86bf1cba07443f540b1807604a2048c03b016202440d540b1894609242dd8802812300ec2d888290946054200dc389003500ee17b8091061200ec08d8f93014b17f4013403b85ee046c0da8f8700760b52048c09105ee17f40d285f301620c2c2fe8e711ed6009a048c2f702363e4c04885d7012b081c187402b805605c40ba824f170d0246048811b1f2606e41428836812317f408d8f930be602c408d84af1f5e038c0f380268103062c14740118baa0042024c54b07f9011e023804880f70c1411e406d88fa01b4048406980f601a45f281751c3101ee6bc8bbb031a360a03cc595014901ce102905880d305e489c404597b6331c0b78d6e807b07141f3815904f9005601e820c801b005408f819f017a0c1400680811c822ff40c08d4a802b0c1400a4029824a27ca00ac00d024a01a2006c2b5044a025402285a70b42083c0b3838300220054186800d0186004c0be8299061603c2006c2b5044a025402285a70b42068c10781670706004400a85ad1e1a0c348ae8287001a40140398013823218f2006c0450b5a169c2d081a322ba0a1c15a820f044a)) (q (ReplayFast.packedGroup 6 0x15940888ea700ca018c29c803504a6008c00980b300120d7c33d83e9048a05bc4054019800a005400580171f32134c0f88011001a0c0c4e38145089a00842678efd05fe042c053800701aa3ebc4c086711d22146c56c84fd04ea04841e68019003e40d40ae80248033001400a800b002e07c4008800701aa3ebc77e801280170014008800701aa006437b80c50015005e00780048027004c59080f715a9004e0098b18801b00340024015800e435c00280110952001c0db817b03e207844eb4007800a001c008c4d7060a00540174007802200140168011000e00140f8802101be2292008c0cf0009001e002819d000a07c400388a4801b00540164007800a07c4061895b00c2017c02e80bb018a030c3618007000a07c44eb800b800a005401082bd0002454a003c02d000b0014182800a800b012c0058005035207640144005807643a40a28005095e0132002c017000e01dc05e82fd000a4574143400b8096002c01380310ba600ec79985f30bde17dc006819b202a01bc04a802a801b3ccc2e990d700aa024c01580fb202a09ac14082cf061e05541e180e50f96045c00882ab0afe052a005c0b1001600c400e804b0036174c00685f50be2078c11d83a702cd007602580110289006e00d801d01d10036025801b001a43a4026401d83321c3486b81df1041006e02580311222464c03b85d3000e0034069846b0022006c00e4031806200cc45280d521ae012c01d8145231a12bc4eb4033806219c480a804b007609ec0ef813b0bde275a018c00b009625044ad85f7202a09ba015c0ad005500966b9809d034e0092014c225005100be005802d801e0512012c037054607a432780471b2100763e58315003a051480a918d01aa26a42348764803b058401e401b85fe0162008c3e1002212bc792801d003612bc792801d070600ec82290e900ee001474e833e803b12bc01d85d50b8e39ac1f980770059006e25785a1003611ac005401180760f842ca84af002210ba00dc4af01d209fc0f540118712059c00d8473231a16840084017860a0056058801d03e2005c2548efd002a0c3405c4015802e00742548efd03e200547a084d7106d005600a819d061e20c421480d5001e058a00ec1f1002e0074012802b21ae3ffc0bd8021002a049a012c01d001e07c400b80150076175c03b8021114613b47ff901501460e8c05f82691d6a15642b08ce9048e00cc1968089053d007600b9049033a005c165800f002a0c2c0108313054a0b548b84017802e00c400b80250016007401780ef01d500be24790150131009600b802521ae00547da8728803b005c00a823309ae06e200bcf87002d005600a80b0802f009c0054015802a010c0059049061a003c170803b0616007400b40158086003c170800b002a05ec488802b01b600ba00ac2e10086002c01c8041061e0b84021802b0016010400a9053017e41640bc818b0122327412788588073010c7ff800a805f00fc0a1401585c20054021803b06160c240108113005e3cfc015402f85c2044c00780bf122205e40c580910b26080c07c8c9f04be0cb200ac043001e0b8401d8021002a0674284800b002f0b5401c82c11fc6036c01780c105ae005a01cc021001e0b84138831100720114024401585c20084021830f0f7a1d3c02880530b460054162804f0081014e010874f0f7a0b8402182c3058200542e48fa7008100562b08559002a1472028c2e1061e414c072404f9e7e1b0c3de830e808707c426b803b0952013c77e8051202a010c50b8fae80a30b8441b404f824a03c2022c29522da1e0a01fc07100ee00ac86b80ae807300e401f4043801e012a01fc1ab05de082a012c4a90015000e15f808c8003000406a84d30086000486b819721c600040cb802521ae288c2cb84cf05fe000c02285cf0562026a012c001032e12a40078ed90fce0eec1b8803e803309ec01080de8003065c25488a5202a01c426984cf05fe00040a180c70dee0af415f802101be3bf48718053119a290c1b38577019a009472d82090a2606b2000c2ff114a01c433890150032036c00080ed000e0afc01080df148645bc1b34049805e010e7d7800f8bfa06bc25382b91be639b42d68043009239c41858205050e003c00340498086129c15c8df3035e0284024817b04ee115c7a0404992223bf40154043894e0ae40d78e6d0b42175418280430366435c0bd891113ad010e18282ff057202840d784a7025e001c09f810d13ae2444051845702f50106322802a807b335c0b98d8680730bd41798210801b05140064031832e002a015c039005500b60848006801700c401e800b005a07c4092403d801a00c401e8311000d00f6006830b01fd00c6182800d801600340188222801b003400584db0081003600690d7001607c44d6400d801a40540d0400d83e2002e0058225007a003486b81a1202a010201ec00b001a08944d6400b80160e2423d83f30115002e00681db0baa002a01cc04301022e3c0bb8ca4805b087c042402b80b62382010c021091e00ec016802b0606038401c9015009607c44eb8efd01421f6a01cc02b0042123c18180e1202a00b401d816901ce033c025402b805600b6010848f019100ae73f803b0042123c0158aab1e8201a4048804b03e200b41778038805b39fc010802b15563d04040805719b50086015802d004e) (ReplayFast.packedGroup 2 0x500220004003800503e2435c0754001800e00140f880d5002a3bf40088001001e0cea000c005002212d400a86711dfa001c06a81f109a6133c0058981001a005c001830305fe00047cc81451f5e029c4bc89c702160084226872b0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25218 : (runProg 6 (evenMask 217) (s25218,get4 s25218 0) p25218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h56 h58 h64 h78 h79 h87 h91 h94 h96 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s25218 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5255 u87 87) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z6186,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2151,Z7034,Z2151,Z2151⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7663 u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z225,(R Z5425 u91 91),Z225,Z225⟩,⟨Z1317,Z6514,Z1317,Z1317⟩,⟨Z2382,(R Z7168 u46 46),Z2382,Z2382⟩,Z3725⟩,⟨⟨(R Z543 u91 91),Z5673,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1640 96),Z6761,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2607 u122 122),(R Z7297 u94 94),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z4291⟩,⟨⟨(R u15 Z719 15),Z5838,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1903 117),Z6898,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2805 u120 120),(R (R Z7449 u46 46) u94 94),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z5079⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5297 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z6266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2225,Z7065,Z2225,Z2225⟩,⟨Z3420,(R (R Z7755 u46 46) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z304 u39 39),(R Z5488 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1398,Z6606,Z1398,Z1398⟩,⟨(R u15 Z2417 15),Z7191,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3787⟩,⟨⟨(R u68 Z580 68),(R Z5756 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1729,(R Z6789 u46 46),Z1729,Z1729⟩,⟨Z2663,Z7338,Z2663,Z2663⟩,Z4480⟩,⟨⟨(R u1 Z814 1),Z5962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,Z6919,Z1961,Z1961⟩,⟨(R u121 Z2937 121),Z7476,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z5128 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5356,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,Z6342,Z1121,Z1121⟩,⟨Z2248,Z7087,Z2248,Z2248⟩,⟨Z3540,(R Z7791 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z367 68),(R Z5545 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1495 u94 94),(R Z6690 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7234 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3874⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5776 u106 106) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1790 u39 39),(R Z6825 u46 46),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2725 53),Z7368,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4602⟩,⟨⟨Z897,Z6030,Z897,Z897⟩,⟨(R u103 Z2011 103),Z6939,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u58 (R u57 Z2955 57) 58),(R Z7522 u94 94),(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩,Z5171⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5396,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),Z6422,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7128 u94 94),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u65 Z430 65),Z5570,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z6736,Z1553,Z1553⟩,⟨Z2495,Z7267,Z2495,Z2495⟩,(R Z4178 u124 124)⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z5806,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u4 Z1837 4),Z6861,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7425,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4686⟩,⟨⟨(R Z967 u91 91),Z6102,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2030,(R Z6995 u94 94),Z2030,Z2030⟩,⟨Z3211,(R Z7594 u94 94),Z3211,Z3211⟩,(R (R Z5205 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5271 u87 87) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),Z6210,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,⟨Z3341,(R Z7688 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z248 14),(R Z5430 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R Z1338 u122 122),(R Z6534 u94 94),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2398 u78 78),Z7176,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3733⟩,⟨⟨(R u4 Z548 4),Z5679,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6769 u94 94),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2613,Z7301,Z2613,Z2613⟩,(R Z4304 u124 124)⟩,⟨⟨(R u15 Z723 15),(R Z5850 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6905,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7456,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z5086⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5311 u87 87) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z6286,Z1087,Z1087⟩,⟨Z2232,Z7070,Z2232,Z2232⟩,⟨Z3452,(R Z7761 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u4 Z339 4),(R Z5497 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1431 96),Z6622,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2432 103),Z7195,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3823⟩,⟨⟨(R u68 Z587 68),(R Z5761 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1738,Z6797,Z1738,Z1738⟩,⟨Z2668,(R Z7349 u46 46),Z2668,Z2668⟩,(R Z4558 u106 106)⟩,⟨⟨(R u65 Z849 65),Z5978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,Z6924,Z1965,Z1965⟩,⟨(R u121 Z2942 121),Z7481,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5375 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),(R Z6362 u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2266,Z7098,Z2266,Z2266⟩,⟨Z3575,(R Z7823 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z377 68),Z5551,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1499,Z6716,Z1499,Z1499⟩,⟨(R u128 Z2483 128),Z7243,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3880⟩,⟨⟨(R Z650 u78 78),(R (R Z5787 u106 106) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1805,Z6834,Z1805,Z1805⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z7388 u46 46),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,Z4616⟩,⟨⟨Z908,Z6046,Z908,Z908⟩,⟨(R u103 Z2016 103),Z6943,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z3039 121),(R Z7528 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z5180 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5401,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z6450,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2325,(R (R Z7133 u46 46) u94 94),Z2325,Z2325⟩,Z3637⟩,⟨⟨(R u14 Z453 14),Z5579,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u15 Z1567 15),Z6740,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2499 128),Z7275,(R u128 Z2499 128),(R u128 Z2499 128)⟩,(R (R Z4195 u87 87) u91 91)⟩,⟨⟨(R u15 Z707 15),(R Z5815 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1853 68),Z6875,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7431,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,(R Z4721 u124 124)⟩,⟨⟨(R u4 Z973 4),Z6118,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2057 103),Z7003,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7633 u94 94),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R (R Z5212 u87 87) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5276 u87 87) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z6224,Z1018,Z1018⟩,⟨(R (R Z2215 u41 41) u59 59),Z7050,(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨Z3355,Z7720,Z3355,Z3355⟩⟩,⟨⟨Z270,(R (R Z5466 u91 91) u106 106),Z270,Z270⟩,⟨Z1347,(R Z6550 u94 94),Z1347,Z1347⟩,⟨Z2402,Z7181,Z2402,Z2402⟩,Z3739⟩,⟨⟨(R u4 Z557 4),(R Z5695 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z6777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7305,Z2645,Z2645⟩,(R Z4346 u91 91)⟩,⟨⟨(R u15 Z729 15),(R Z5860 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1924,Z6909,Z1924,Z1924⟩,⟨(R u117 Z2843 117),Z7461,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z5099 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5324 u91 91) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z6306,Z1098,Z1098⟩,⟨Z2236,Z7076,Z2236,Z2236⟩,⟨Z3493,Z7770,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5506 u91 91) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1450,Z6646,Z1450,Z1450⟩,⟨(R u103 Z2444 103),Z7199,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3830⟩,⟨⟨Z595,(R Z5766 u106 106),Z595,Z595⟩,⟨Z1761,(R Z6808 u94 94),Z1761,Z1761⟩,⟨Z2695,(R Z7357 u94 94),Z2695,Z2695⟩,(R (R Z4577 u106 106) u124 124)⟩,⟨⟨Z877,Z5994,Z877,Z877⟩,⟨Z1971,(R Z6928 u46 46),Z1971,Z1971⟩,⟨(R u58 (R u57 Z2947 57) 58),Z7490,(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩,(R Z5156 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5382,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z6386 u46 46),Z1135,Z1135⟩,⟨(R (R Z2289 u106 106) u124 124),Z7112,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3586,(R Z7838 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u1 Z389 1),Z5559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u14 Z1508 14),Z6722,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2487,(R (R Z7253 u46 46) u94 94),Z2487,Z2487⟩,Z3884⟩,⟨⟨(R u14 Z655 14),Z5794,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1822 4),(R (R Z6844 u46 46) u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z7400,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4661 u124 124)⟩,⟨⟨Z915,(R Z6062 u94 94),Z915,Z915⟩,⟨(R u103 Z2022 103),(R Z6972 u94 94),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7567,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z5191 u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5407,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z6466,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z7142,Z2336,Z2336⟩,Z3644⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5586,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1571,Z6746,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7283 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4228 u87 87)⟩,⟨⟨(R u15 Z711 15),(R Z5825 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1860 68),Z6885,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),Z7439,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4727 u124 124)⟩,⟨⟨(R u4 Z982 4),Z6138,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2082 u120 120),Z7009,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u128 Z3244 128),(R Z7645 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩,(R (R Z5220 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5290 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z6246,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2221,(R Z7058 u94 94),Z2221,Z2221⟩,⟨Z3385,(R Z7738 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z5478 u91 91) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1364 u25 25) u59 59),Z6570,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R u15 Z2408 15),Z7185,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3761⟩,⟨⟨(R u4 Z564 4),(R Z5706 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R Z6783 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7332,Z2649,Z2649⟩,(R Z4368 u91 91)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5868,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1948 u46 46),(R Z6913 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2880 56) u64 64),Z7468,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,Z5108⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5337 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z6326,Z1105,Z1105⟩,⟨Z2240,Z7080,Z2240,Z2240⟩,⟨Z3531,Z7784,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z353 4),(R Z5529 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6666,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2461,Z7220,Z2461,Z2461⟩,Z3861⟩,⟨⟨(R u14 Z609 14),(R (R Z5771 u106 106) u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1765,(R Z6819 u94 94),Z1765,Z1765⟩,⟨(R (R Z2717 u120 120) u124 124),Z7364,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R Z4582 u106 106)⟩,⟨⟨Z890,Z6010,Z890,Z890⟩,⟨Z1975,Z6935,Z1975,Z1975⟩,⟨(R u58 (R u57 Z2951 57) 58),(R Z7508 u46 46),(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩,Z5163⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5389,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,Z6406,Z1153,Z1153⟩,⟨(R Z2293 u124 124),(R Z7118 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3594⟩,⟨⟨(R u65 Z422 65),Z5565,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1518,Z6732,Z1518,Z1518⟩,⟨Z2491,Z7260,Z2491,Z2491⟩,Z4143⟩,⟨⟨(R u14 Z663 14),Z5801,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1831 4),(R Z6852 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),(R Z7419 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4672⟩,⟨⟨Z935,Z6082,Z935,Z935⟩,⟨(R u103 Z2026 103),Z6979,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3158,Z7576,Z3158,Z3158⟩,(R Z5196 u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5416 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,Z6486,Z1300,Z1300⟩,⟨Z2346,Z7161,Z2346,Z2346⟩,Z3675⟩,⟨⟨(R u15 Z512 15),(R Z5667 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z6754 u94 94),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2576,Z7290,Z2576,Z2576⟩,(R Z4250 u87 87)⟩,⟨⟨(R u15 Z715 15),Z5831,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1865,(R Z6891 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2786 117),(R Z7444 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z5070 u87 87) u124 124)⟩,⟨⟨(R u4 Z989 4),(R Z6154 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2126 121),(R Z7023 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3263,(R Z7649 u94 94),Z3263,Z3263⟩,(R (R Z5232 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5268 u87 87) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z6194 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2189,Z7038,Z2189,Z2189⟩,⟨Z3319,(R Z7674 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z228,(R Z5426 u91 91),Z228,Z228⟩,⟨Z1328,(R Z6518 u46 46),Z1328,Z1328⟩,⟨Z2388,Z7170,Z2388,Z2388⟩,Z3726⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5675,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6764,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2608 u122 122),Z7298,(R Z2608 u122 122),(R Z2608 u122 122)⟩,(R Z4301 u124 124)⟩,⟨⟨(R u15 Z720 15),(R Z5840 u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u117 Z1905 117),Z6901,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R Z7450 u94 94),Z2806,Z2806⟩,Z5080⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5300 u87 87) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z6270,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2226,Z7066,Z2226,Z2226⟩,⟨Z3422,(R Z7756 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5491 u91 91) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1415 u32 32),Z6610,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2420 15),(R Z7192 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3789⟩,⟨⟨(R u68 Z581 68),(R (R Z5758 u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1734,Z6790,Z1734,Z1734⟩,⟨Z2665,(R Z7339 u46 46),Z2665,Z2665⟩,Z4488⟩,⟨⟨(R u65 Z840 65),Z5966,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1962,Z6920,Z1962,Z1962⟩,⟨(R u121 Z2938 121),Z7477,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z5135 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5360 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z6350,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2254,Z7089,Z2254,Z2254⟩,⟨Z3547,Z7803,Z3547,Z3547⟩⟩,⟨⟨(R u68 Z371 68),(R Z5546 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1496 u94 94),(R Z6694 u46 46),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7235,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3875⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5778 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u103 Z1796 103),Z6826,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2728 53),Z7383,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z4604⟩,⟨⟨Z899,Z6034,Z899,Z899⟩,⟨(R u103 Z2012 103),Z6940,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u58 (R u57 Z2956 57) 58),(R Z7525 u94 94),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩,(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5397,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1219 96),Z6430,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7129 u94 94),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R u65 Z431 65),Z5571,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,Z6737,Z1564,Z1564⟩,⟨(R u128 Z2496 128),(R Z7268 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z4182⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5808 u124 124),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u4 Z1838 4),(R Z6870 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),Z7428,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4690⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z6106,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u56 Z2044 56),(R (R Z6997 u46 46) u94 94),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7601 u46 46),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,(R Z5206 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5272 u87 87) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),Z6214,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2207,Z7047,Z2207,Z2207⟩,⟨Z3351,(R Z7691 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z251,(R (R Z5444 u91 91) u106 106),Z251,Z251⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6538 u94 94),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7178 u94 94),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3735⟩,⟨⟨(R u4 Z551 4),Z5686,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6774,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2623,Z7302,Z2623,Z2623⟩,Z4306⟩,⟨⟨(R u15 Z724 15),(R Z5851 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6906,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2817 53),(R Z7457 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z5087⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5312 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z6294,Z1088,Z1088⟩,⟨Z2233,Z7071,Z2233,Z2233⟩,⟨Z3456,(R (R Z7763 u46 46) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z340 4),(R Z5498 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1432 96),Z6634,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2438 103),Z7196,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3826⟩,⟨⟨(R u68 Z589 68),(R Z5762 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1744,Z6798,Z1744,Z1744⟩,⟨(R u56 Z2671 56),Z7350,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R Z4560 u106 106)⟩,⟨⟨(R u65 Z854 65),Z5982,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z6925,Z1966,Z1966⟩,⟨(R u121 Z2943 121),(R Z7483 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z5151 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5376 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),Z6366,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2267,Z7107,Z2267,Z2267⟩,⟨Z3581,(R Z7833 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u68 Z378 68),Z5552,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1505,Z6718,Z1505,Z1505⟩,⟨Z2484,Z7245,Z2484,Z2484⟩,Z3881⟩,⟨⟨(R Z651 u79 79),(R Z5788 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u103 Z1808 103),(R Z6839 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2737 117),(R Z7392 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4620⟩,⟨⟨Z911,Z6050,Z911,Z911⟩,⟨(R u103 Z2018 103),Z6944,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7533,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,(R Z5184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5402,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z6454 u94 94),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2328,(R Z7134 u94 94),Z2328,Z2328⟩,Z3639⟩,⟨⟨(R u14 Z459 14),Z5580,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1568,Z6742,Z1568,Z1568⟩,⟨(R u128 Z2500 128),Z7278,(R u128 Z2500 128),(R u128 Z2500 128)⟩,(R Z4198 u87 87)⟩,⟨⟨(R u15 Z708 15),Z5816,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1854 68),(R Z6878 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7434 u94 94),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,(R Z4722 u124 124)⟩,⟨⟨(R u4 Z976 4),Z6122,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2058 103),Z7004,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3236 u59 59) u64 64),Z7641,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩,(R (R Z5214 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5282 u87 87) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z6226,Z1023,Z1023⟩,⟨Z2216,Z7053,Z2216,Z2216⟩,⟨Z3357,Z7724,Z3357,Z3357⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z5467 u91 91) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1349,(R (R Z6554 u46 46) u94 94),Z1349,Z1349⟩,⟨Z2404,Z7182,Z2404,Z2404⟩,Z3756⟩,⟨⟨(R u4 Z560 4),Z5697,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R Z7310 u94 94),Z2646,Z2646⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u15 Z730 15),(R Z5861 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1937,Z6910,Z1937,Z1937⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7462,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z5100 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5326 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R Z6310 u94 94),Z1099,Z1099⟩,⟨Z2237,Z7077,Z2237,Z2237⟩,⟨Z3495,Z7773,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5507 u91 91) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6654,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R Z2450 u79 79),Z7200,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3831⟩,⟨⟨Z599,(R Z5767 u106 106),Z599,Z599⟩,⟨(R Z1762 u106 106),Z6809,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7358 u46 46) u94 94),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨Z882,Z5998,Z882,Z882⟩,⟨Z1972,Z6929,Z1972,Z1972⟩,⟨(R u58 (R u57 Z2948 57) 58),Z7501,(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩,Z5157⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5383,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,Z6390,Z1137,Z1137⟩,⟨(R Z2290 u106 106),Z7113,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3589,(R Z7843 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z415 65),Z5561,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,Z6725,Z1509,Z1509⟩,⟨(R u128 Z2488 128),(R Z7254 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3885⟩,⟨⟨(R u14 Z657 14),Z5795,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1825 4),(R Z6845 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z7401 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4662 u124 124)⟩,⟨⟨Z916,Z6070,Z916,Z916⟩,⟨(R u103 Z2023 103),Z6973,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7568 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z5192⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5409 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),Z6470,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2342,Z7158,Z2342,Z2342⟩,Z3647⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5663 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u15 Z1572 15),Z6748,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7284,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u15 Z712 15),Z5827,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1862 68),Z6886,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7440 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z5057 u87 87)⟩,⟨⟨(R u4 Z984 4),Z6142,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2121 121),Z7011,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z3245 128),(R Z7646 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩,(R (R Z5221 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5291 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z6250,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2222,Z7059,Z2222,Z2222⟩,⟨Z3412,(R Z7739 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z280 u78 78),(R Z5479 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1367 u25 25) u59 59),Z6582,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u15 Z2411 15),Z7186,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3762⟩,⟨⟨(R u4 Z566 4),(R Z5753 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1703 65),Z6784,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R Z7333 u94 94),Z2660,Z2660⟩,Z4398⟩,⟨⟨(R u14 Z773 14),(R Z5872 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1950 u46 46),Z6914,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7470 u46 46),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5338,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,Z6330,Z1108,Z1108⟩,⟨Z2241,Z7083,Z2241,Z2241⟩,⟨Z3533,Z7785,Z3533,Z3533⟩⟩,⟨⟨(R u68 Z361 68),(R Z5542 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z6674 u46 46),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2463,Z7224,Z2463,Z2463⟩,Z3866⟩,⟨⟨(R u15 Z615 15),(R Z5772 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1787 u39 39),Z6820,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7365,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z4593⟩,⟨⟨Z891,(R Z6014 u46 46),Z891,Z891⟩,⟨Z1976,(R Z6936 u94 94),Z1976,Z1976⟩,⟨(R u58 (R u57 Z2952 57) 58),Z7509,(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩,Z5164⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5390,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z6410 u94 94),Z1155,Z1155⟩,⟨(R (R Z2294 u106 106) u124 124),Z7119,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3595⟩,⟨⟨(R u65 Z424 65),Z5566,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u14 Z1519 14),Z6733,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u128 Z2492 128),(R Z7261 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z4166⟩,⟨⟨(R u14 Z664 14),Z5802,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u4 Z1833 4),Z6853,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z7420,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4674⟩,⟨⟨Z941,(R Z6086 u46 46),Z941,Z941⟩,⟨(R u103 Z2027 103),Z6986,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7578 u94 94),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,(R (R Z5198 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5417,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z6494 u94 94),Z1302,Z1302⟩,⟨Z2347,(R Z7163 u46 46),Z2347,Z2347⟩,Z3691⟩,⟨⟨Z517,(R (R Z5669 u106 106) u124 124),Z517,Z517⟩,⟨(R u96 Z1637 96),Z6755,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2598,Z7294,Z2598,Z2598⟩,(R Z4251 u87 87)⟩,⟨⟨(R u15 Z716 15),(R Z5835 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7445 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z5072 u87 87)⟩,⟨⟨(R u4 Z990 4),Z6162,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2128 121),Z7028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7650 u94 94),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩,(R Z5233 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5269 u87 87) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z6202,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2194,Z7042,Z2194,Z2194⟩,⟨Z3331,(R Z7678 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u14 Z242 14),(R (R Z5428 u91 91) u124 124),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6522,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7173,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3729⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5677 u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6767,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2610 u122 122),Z7299,(R Z2610 u122 122),(R Z2610 u122 122)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u15 Z721 15),Z5842,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u117 Z1907 117),Z6902,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7451 u94 94),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z5081⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5302 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u87 87),Z6274,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2228,Z7068,Z2228,Z2228⟩,⟨Z3424,(R Z7757 u94 94),Z3424,Z3424⟩⟩,⟨⟨Z334,(R Z5493 u91 91),Z334,Z334⟩,⟨(R Z1419 u32 32),(R Z6614 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2428,Z7193,Z2428,Z2428⟩,Z3799⟩,⟨⟨(R u68 Z583 68),(R Z5759 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1735,Z6791,Z1735,Z1735⟩,⟨Z2666,Z7340,Z2666,Z2666⟩,Z4496⟩,⟨⟨(R u65 Z843 65),Z5970,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1963,(R Z6922 u94 94),Z1963,Z1963⟩,⟨(R u121 Z2939 121),(R Z7479 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z5148 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5373 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z6354,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2259,(R Z7091 u46 46),Z2259,Z2259⟩,⟨Z3550,Z7806,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5548 u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1497 u94 94),Z6702,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7238 u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3877⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5780 u106 106) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u103 Z1802 103),(R Z6829 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2729 53),(R Z7384 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4609 u124 124)⟩,⟨⟨Z901,Z6038,Z901,Z901⟩,⟨(R u103 Z2013 103),Z6941,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z3036 121),(R Z7526 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z5176⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5398,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1222 96),(R Z6434 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2322,(R Z7131 u94 94),Z2322,Z2322⟩,Z3632⟩,⟨⟨Z436,Z5576,Z436,Z436⟩,⟨(R u15 Z1565 15),(R Z6738 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u128 Z2497 128),Z7269,(R u128 Z2497 128),(R u128 Z2497 128)⟩,(R Z4190 u87 87)⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5809,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u68 Z1848 68),Z6871,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z7429,Z2753,Z2753⟩,Z4704⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z6110,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u56 Z2047 56),(R Z6998 u94 94),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7602,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,(R Z5207 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z6218 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2210 u41 41) u59 59),Z7048,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3352,(R (R Z7693 u46 46) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z258,(R (R Z5451 u91 91) u124 124),Z258,Z258⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6542 u94 94),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7179,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3737⟩,⟨⟨(R u4 Z554 4),(R Z5690 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6775 u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7303 u46 46),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R u15 Z725 15),Z5855,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 Z1914 117),(R Z6907 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),Z7458,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z5088 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5313 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,Z6298,Z1090,Z1090⟩,⟨Z2234,(R Z7072 u94 94),Z2234,Z2234⟩,⟨Z3465,(R (R Z7764 u46 46) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5500 u91 91) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6638 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2439,Z7197,Z2439,Z2439⟩,Z3827⟩,⟨⟨(R u68 Z590 68),(R Z5763 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1750,Z6800,Z1750,Z1750⟩,⟨(R u56 Z2677 56),(R Z7353 u94 94),(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R Z4564 u106 106)⟩,⟨⟨Z859,Z5986,Z859,Z859⟩,⟨Z1968,Z6926,Z1968,Z1968⟩,⟨(R u121 Z2944 121),(R Z7484 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z5152 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5379 u106 106) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),Z6370,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2273,(R Z7108 u94 94),Z2273,Z2273⟩,⟨Z3583,Z7835,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z379 68),Z5554,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u14 Z1506 14),Z6719,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2485,(R Z7248 u94 94),Z2485,Z2485⟩,Z3882⟩,⟨⟨(R u14 Z653 14),Z5789,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1815,(R Z6842 u94 94),Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z7393 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4624⟩,⟨⟨Z913,Z6054,Z913,Z913⟩,⟨(R u103 Z2020 103),(R Z6967 u46 46),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u58 Z3067 58),(R Z7553 u46 46),(R u58 Z3067 58),(R u58 Z3067 58)⟩,Z5186⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5403,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R Z6456 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,(R Z7135 u94 94),Z2330,Z2330⟩,Z3641⟩,⟨⟨Z464,(R Z5584 u124 124),Z464,Z464⟩,⟨(R u15 Z1569 15),(R Z6744 u46 46),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2502,(R Z7279 u46 46),Z2502,Z2502⟩,(R Z4199 u87 87)⟩,⟨⟨(R u15 Z709 15),(R Z5820 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1857 68),(R Z6879 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7436,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,(R Z4723 u124 124)⟩,⟨⟨(R u4 Z978 4),Z6126,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2061 103),(R Z7005 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z3237 u59 59) u61 61),(R Z7643 u94 94),(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩,(R (R Z5215 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5283 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z6234,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2217,Z7056,Z2217,Z2217⟩,⟨Z3359,(R Z7735 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1358,(R Z6558 u94 94),Z1358,Z1358⟩,⟨(R u15 Z2405 15),Z7183,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3758⟩,⟨⟨(R u4 Z561 4),(R Z5699 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z6781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2647,Z7315,Z2647,Z2647⟩,(R (R Z4360 u91 91) u124 124)⟩,⟨⟨(R u15 Z731 15),(R Z5866 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1945 u46 46),Z6911,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7463,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z5101 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5332,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z6318,Z1100,Z1100⟩,⟨Z2238,(R Z7078 u46 46),Z2238,Z2238⟩,⟨Z3505,Z7774,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z351 4),(R Z5508 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z6658 u46 46),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2454,Z7212,Z2454,Z2454⟩,Z3832⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5768 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1763 u106 106),Z6813,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7359 u94 94),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R (R Z4579 u106 106) u124 124)⟩,⟨⟨Z885,Z6002,Z885,Z885⟩,⟨Z1973,Z6933,Z1973,Z1973⟩,⟨(R u58 (R u57 Z2949 57) 58),(R Z7502 u94 94),(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩,Z5158⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5387 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,Z6394,Z1146,Z1146⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7114 u46 46),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3591,(R Z7844 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z418 65),(R Z5563 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u14 Z1510 14),(R Z6727 u46 46),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2489,(R Z7255 u94 94),Z2489,Z2489⟩,Z3886⟩,⟨⟨(R u14 Z658 14),Z5796,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u4 Z1827 4),(R Z6846 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z7411,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4663 u124 124)⟩,⟨⟨Z917,Z6074,Z917,Z917⟩,⟨(R u103 Z2024 103),Z6976,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7574 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z5193 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5411,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z6474,Z1288,Z1288⟩,⟨Z2344,(R Z7159 u46 46),Z2344,Z2344⟩,Z3649⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5665 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u15 Z1573 15),Z6749,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7287 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R (R Z4242 u87 87) u124 124)⟩,⟨⟨(R u15 Z713 15),(R Z5829 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1863 68),Z6888,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2784 117),Z7441,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z5058 u87 87) u91 91)⟩,⟨⟨(R u4 Z986 4),Z6146,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2123 121),(R Z7012 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3246 128),(R Z7647 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩,(R (R Z5225 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5295 u87 87) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z6254 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2223,Z7062,Z2223,Z2223⟩,⟨Z3413,(R Z7746 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z281,(R (R Z5485 u91 91) u124 124),Z281,Z281⟩,⟨Z1394,Z6594,Z1394,Z1394⟩,⟨Z2413,Z7189,Z2413,Z2413⟩,Z3763⟩,⟨⟨(R u68 Z574 68),(R Z5754 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,Z6787,Z1706,Z1706⟩,⟨Z2661,Z7334,Z2661,Z2661⟩,(R Z4410 u124 124)⟩,⟨⟨(R u96 Z804 96),Z5954,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1954,Z6915,Z1954,Z1954⟩,⟨(R (R u56 Z2883 56) u64 64),Z7474,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,Z5113⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5339,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z6334 u46 46),Z1114,Z1114⟩,⟨Z2243,(R Z7085 u94 94),Z2243,Z2243⟩,⟨Z3534,(R Z7787 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z365 68),(R Z5543 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1485,Z6678,Z1485,Z1485⟩,⟨Z2472,(R Z7228 u94 94),Z2472,Z2472⟩,Z3868⟩,⟨⟨Z644,(R Z5773 u106 106),Z644,Z644⟩,⟨(R Z1788 u39 39),Z6823,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2721 53),(R Z7366 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z4596⟩,⟨⟨Z894,Z6018,Z894,Z894⟩,⟨(R u103 Z2008 103),Z6937,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u58 (R u57 Z2953 57) 58),Z7513,(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩,Z5165⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5394 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z6414,Z1182,Z1182⟩,⟨Z2295,Z7122,Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u65 Z427 65),Z5567,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u14 Z1520 14),Z6734,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2493,Z7262,Z2493,Z2493⟩,Z4167⟩,⟨⟨(R u14 Z666 14),(R Z5804 u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1834 4),Z6854,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z7423,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4676⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6090,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u103 Z2028 103),Z6989,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z3198 128),Z7586,(R u128 Z3198 128),(R u128 Z3198 128)⟩,(R Z5200 u87 87)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5421 u91 91) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,Z6502,Z1305,Z1305⟩,⟨Z2376,Z7165,Z2376,Z2376⟩,Z3696⟩,⟨⟨Z523,(R Z5670 u106 106),Z523,Z523⟩,⟨(R u96 Z1638 96),Z6759,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2599,Z7295,Z2599,Z2599⟩,(R Z4252 u87 87)⟩,⟨⟨(R u15 Z717 15),(R Z5836 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u53 Z1879 53),Z6895,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),(R Z7447 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z5074⟩,⟨⟨(R u68 Z999 68),Z6174,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2131 u106 106),(R Z7031 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7656 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩,(R Z5234 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5270 u87 87) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z6206,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2196,(R Z7043 u94 94),Z2196,Z2196⟩,⟨Z3337,(R Z7683 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z243 14),(R Z5429 u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6526,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7175,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3732⟩,⟨⟨Z546,Z5678,Z546,Z546⟩,⟨(R u96 Z1649 96),Z6768,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2611 u122 122),Z7300,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R Z4303 u124 124)⟩,⟨⟨(R u15 Z722 15),(R Z5844 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6904,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7455,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,(R Z5085 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5310 u87 87) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R Z6278 u46 46),Z1076,Z1076⟩,⟨Z2230,Z7069,Z2230,Z2230⟩,⟨Z3427,(R (R Z7759 u46 46) u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5496 u91 91) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1420 u32 32),Z6618,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2429 103),Z7194,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3803⟩,⟨⟨(R u68 Z586 68),(R Z5760 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1736,(R Z6796 u94 94),Z1736,Z1736⟩,⟨(R u56 Z2667 56),(R Z7343 u94 94),(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4556 u106 106)⟩,⟨⟨(R u65 Z845 65),Z5974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1964,Z6923,Z1964,Z1964⟩,⟨(R u121 Z2940 121),Z7480,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5374 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,Z6358,Z1125,Z1125⟩,⟨Z2264,Z7095,Z2264,Z2264⟩,⟨Z3574,Z7810,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z373 68),(R Z5550 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1498 u94 94),Z6714,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2481,Z7242,Z2481,Z2481⟩,Z3879⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5782 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u103 Z1803 103),Z6831,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2735 53),Z7385,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4612 u124 124)⟩,⟨⟨Z903,Z6042,Z903,Z903⟩,⟨(R u103 Z2014 103),(R Z6942 u46 46),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z3037 121),(R (R Z7527 u46 46) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z5177⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5400 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z6442,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2323,(R Z7132 u94 94),Z2323,Z2323⟩,Z3633⟩,⟨⟨Z440,(R Z5578 u124 124),Z440,Z440⟩,⟨Z1566,Z6739,Z1566,Z1566⟩,⟨Z2498,(R Z7274 u46 46),Z2498,Z2498⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u15 Z706 15),(R Z5814 u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1851 68),(R Z6874 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7430 u46 46),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z4708⟩,⟨⟨Z970,Z6114,Z970,Z970⟩,⟨(R Z2052 u39 39),(R Z6999 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7624,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,(R (R Z5208 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5275 u87 87) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),Z6222,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7049 u46 46),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3353,Z7702,Z3353,Z3353⟩⟩,⟨⟨Z264,(R (R Z5465 u91 91) u106 106),Z264,Z264⟩,⟨Z1346,(R Z6546 u94 94),Z1346,Z1346⟩,⟨Z2401,Z7180,Z2401,Z2401⟩,Z3738⟩,⟨⟨(R u4 Z555 4),Z5693,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6776,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2644,Z7304,Z2644,Z2644⟩,(R Z4344 u91 91)⟩,⟨⟨(R u15 Z728 15),Z5856,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u117 Z1917 117),Z6908,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7459,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z5092 u91 91) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5317 u91 91) u106 106),Z88,Z88⟩,⟨Z1093,Z6302,Z1093,Z1093⟩,⟨Z2235,Z7073,Z2235,Z2235⟩,⟨Z3489,(R Z7766 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z345 4),(R Z5502 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1447,Z6642,Z1447,Z1447⟩,⟨(R u103 Z2441 103),(R Z7198 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3829⟩,⟨⟨(R u68 Z592 68),(R (R Z5765 u106 106) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1760 u106 106),Z6803,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2690,(R Z7356 u94 94),Z2690,Z2690⟩,(R Z4572 u106 106)⟩,⟨⟨Z864,(R Z5990 u94 94),Z864,Z864⟩,⟨Z1970,Z6927,Z1970,Z1970⟩,⟨(R (R u121 Z2945 121) u122 122),Z7486,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R (R Z5154 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5381 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,Z6382,Z1134,Z1134⟩,⟨Z2275,Z7109,Z2275,Z2275⟩,⟨Z3585,(R Z7837 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z387,(R Z5556 u124 124),Z387,Z387⟩,⟨Z1507,(R Z6721 u94 94),Z1507,Z1507⟩,⟨(R u128 Z2486 128),(R Z7251 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3883⟩,⟨⟨(R u14 Z654 14),(R Z5793 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1818,(R Z6843 u94 94),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z7395,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4656⟩,⟨⟨Z914,Z6058,Z914,Z914⟩,⟨(R u103 Z2021 103),Z6968,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3072,Z7554,Z3072,Z3072⟩,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5405 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z6462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z7141 u46 46),Z2334,Z2334⟩,Z3642⟩,⟨⟨(R Z487 u78 78),(R Z5585 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1570 15),Z6745,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7280,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4208 u87 87)⟩,⟨⟨(R u15 Z710 15),Z5822,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1859 68),Z6884,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z7438,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4726 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z6130 u94 94),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2065 103),Z7006,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u128 Z3243 128),(R Z7644 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩,(R (R (R Z5219 u87 87) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5289 u87 87) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z6238,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2220,Z7057,Z2220,Z2220⟩,⟨Z3375,(R (R Z7737 u46 46) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z277,(R (R Z5472 u91 91) u106 106),Z277,Z277⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z6562 u94 94),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z2407,(R Z7184 u46 46),Z2407,Z2407⟩,Z3759⟩,⟨⟨(R u4 Z563 4),(R Z5705 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),Z6782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z7323,Z2648,Z2648⟩,(R Z4362 u91 91)⟩,⟨⟨Z758,(R Z5867 u124 124),Z758,Z758⟩,⟨(R Z1946 u46 46),Z6912,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2878 56),(R Z7464 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R Z5105 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5333,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z6322,Z1101,Z1101⟩,⟨Z2239,Z7079,Z2239,Z2239⟩,⟨Z3527,(R Z7783 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z352 4),(R Z5522 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1471 u61 61),Z6662,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2459,(R Z7217 u94 94),Z2459,Z2459⟩,Z3854⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5769 u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R Z1764 u106 106),Z6818,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2716 u124 124),(R Z7360 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,(R (R Z4580 u106 106) u124 124)⟩,⟨⟨Z888,Z6006,Z888,Z888⟩,⟨Z1974,Z6934,Z1974,Z1974⟩,⟨(R u58 (R u57 Z2950 57) 58),Z7503,(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩,(R Z5162 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5388,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,Z6402,Z1151,Z1151⟩,⟨(R (R Z2292 u106 106) u124 124),Z7115,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3593⟩,⟨⟨(R u65 Z421 65),Z5564,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1517 14),Z6728,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u128 Z2490 128),Z7259,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z4134⟩,⟨⟨(R u14 Z660 14),(R Z5799 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u4 Z1828 4),Z6850,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z7414,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4664 u124 124)⟩,⟨⟨Z922,Z6078,Z922,Z922⟩,⟨(R u103 Z2025 103),(R Z6978 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7575,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z5194 u87 87)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5415 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R Z6478 u46 46),Z1299,Z1299⟩,⟨Z2345,Z7160,Z2345,Z2345⟩,Z3672⟩,⟨⟨Z493,(R Z5666 u106 106),Z493,Z493⟩,⟨(R u96 Z1583 96),Z6751,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2560,(R Z7288 u46 46),Z2560,Z2560⟩,(R Z4246 u87 87)⟩,⟨⟨(R u15 Z714 15),Z5830,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1864 68),Z6889,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7442,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z5059 u87 87)⟩,⟨⟨(R u4 Z987 4),Z6150,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2125 121),Z7022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3247 128),(R (R Z7648 u46 46) u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩,(R Z5228 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5296 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z6262,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2224,(R Z7064 u46 46),Z2224,Z2224⟩,⟨Z3417,(R Z7754 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z289 15),(R Z5486 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1397,Z6602,Z1397,Z1397⟩,⟨(R u15 Z2414 15),Z7190,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3784⟩,⟨⟨(R u68 Z577 68),(R Z5755 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨Z2662,Z7337,Z2662,Z2662⟩,Z4414⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5958,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1959,Z6917,Z1959,Z1959⟩,⟨(R u121 Z2936 121),(R Z7475 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z5114⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5353 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z6338,Z1118,Z1118⟩,⟨Z2245,Z7086,Z2245,Z2245⟩,⟨Z3536,Z7788,Z3536,Z3536⟩⟩,⟨⟨(R u68 Z366 68),(R Z5544 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1487,Z6682,Z1487,Z1487⟩,⟨(R (R Z2475 u46 46) u64 64),Z7229,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3873⟩,⟨⟨Z645,(R Z5774 u106 106),Z645,Z645⟩,⟨Z1789,Z6824,Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z7367,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4600⟩,⟨⟨Z895,Z6022,Z895,Z895⟩,⟨(R u103 Z2010 103),Z6938,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u58 (R u57 Z2954 57) 58),Z7516,(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩,(R Z5169 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5395,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u56 Z1186 56),Z6418,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7124 u46 46),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3601⟩,⟨⟨(R u65 Z428 65),(R Z5569 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1522 u32 32),Z6735,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u128 Z2494 128),Z7265,(R u128 Z2494 128),(R u128 Z2494 128)⟩,(R Z4177 u124 124)⟩,⟨⟨(R u14 Z669 14),Z5805,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1836 4),Z6858,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R Z7424 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4682 u124 124)⟩,⟨⟨(R Z966 u87 87),Z6094,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u103 Z2029 103),(R Z6992 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z3209 u94 94) u122 122),(R Z7588 u94 94),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩,(R Z5202 u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5424 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,Z6510,Z1316,Z1316⟩,⟨Z2377,(R Z7167 u46 46),Z2377,Z2377⟩,Z3719⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5671 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6760 u46 46),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2602,Z7296,Z2602,Z2602⟩,Z4290⟩,⟨⟨(R u15 Z718 15),Z5837,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6897 u46 46),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2789 117),(R Z7448 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z5078 u106 106)⟩,⟨⟨(R u68 Z1002 68),Z6182,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u58 Z2150 58),(R Z7032 u46 46),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7657,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩,(R (R Z5248 u87 87) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25218 ok25218)
