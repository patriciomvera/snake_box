import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s30029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 990906280519008326) (lf 90117)) (node (lf 99517413531813) (lf 963857189192777758) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 1044959917515800588) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 7305793436785970806798) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 86869874556935) (lf 11476770955) (lf 11476770955)) (node (lf 11068262641749675245580) (lf 837765196658720814) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644900102929465414) (lf 1022424878290599968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056437) (lf 103364429004822) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 126452159528965) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409704) (lf 927843785336537146) (lf 97318457409704) (lf 97318457409704)) (node (lf 122609976631495) (lf 15235514558) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832075870) (lf 120960238960720) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 102265185853578) (lf 117653516222492) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150620029098) (lf 117655261069396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999920078052524192) (lf 8191183108030599725068) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3457327) (lf 855785096081768496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 7895990184446622285868) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1022405086275698708) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 103364428988436) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 95665833492487) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 963865986225324078) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 138003474579492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566549) (lf 855780696290361366) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 963857187447488540) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363446580124630417428) (lf 1035930177333149754) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1549287205720621080) (lf 124809335406672) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260685) (lf 7969822190140798730272) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282395) (lf 1035953265466703900) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475229728) (lf 117655261102166) (lf 21475229728) (lf 21475229728)) (node (lf 134705812644005) (lf 7969660050658608447502) (lf 134705812644005) (lf 134705812644005)) (node (lf 3350935) (lf 990899681972748336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 927836087278747692) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 124807187447830) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 6789149498030877360148) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 112157702848519) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328842320922066958) (lf 918833288486420532) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912858316945) (lf 138001327194160) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023639) (lf 8191246163922941165590) (lf 2023639) (lf 2023639))) (node (node (lf 711652314142883974) (lf 95665833492508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 112158508269644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451407) (lf 7674485122781442850828) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 1044939577892864032) (lf 3227927) (lf 3227927))) (node (node (lf 8191075032088930599054) (lf 774706005648179230) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 126451354222682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 846764700405596174) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 14765506748) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 8455946245) (lf 1646727) (lf 1646727)) (node (lf 3959808043) (lf 1026915281496997932) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 15235268762) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 936853186030469140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 117656066375685) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 98963563429940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327403610133) (lf 1022431476971077688) (lf 64327403610133) (lf 64327403610133)) (node (lf 1777849) (lf 104465417060400) (lf 1777849) (lf 1777849))) (node (node (lf 10268893333) (lf 102262098051100) (lf 10268893333) (lf 10268893333)) (node (lf 466969) (lf 963883577471844430) (lf 466969) (lf 466969)) (node (lf 14967087265) (lf 1044919785341386764) (lf 14967087265) (lf 14967087265)) (node (lf 3277089) (lf 8560118002699601379364) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 918821193858514974) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 1022399588180606988) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282160193960214593576) (lf 7305703364793423233038) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277145) (lf 120960239255632) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 8191327260602071187536) (lf 155659)) (node (lf 6641602578041397330052) (lf 86869740830750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352521) (lf 1022408384407977998) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 990900779202691086) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 918828887084204039) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 7896134300734210031662) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 124809335013408) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 6493974572352735019030) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 8322416645) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 102262098264122) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1022431477776384068) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 6125057710773940551712) (lf 3416479) (lf 3416479))) (node (node (lf 156132798865428) (lf 7516880924) (lf 156132798865428) (lf 156132798865428)) (node (lf 9224227823600260169882) (lf 126450683035732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 999902480765272076) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 882808892869345328) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 7600869300864496861228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 1022424877485293588) (lf 5167996995) (lf 5167996995)) (node (lf 7584194605) (lf 999883789604470804) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 1026919680013271092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 95665833852974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 124807187578918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 7969822184643240591382) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 86869740339228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 927853680941187148) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384921) (lf 138003475005528) (lf 14564384921) (lf 14564384921)) (node (lf 3211535) (lf 882808891795603488) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282383) (lf 126451354222620) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 1026938370301657174) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 6124994650483552600078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473729) (lf 999920075367235632) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 94565516869676) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531337228) (lf 1022431474689376278) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 990888684977258516) (lf 8523735143) (lf 8523735143))) (node (node (lf 6420178585566483398790) (lf 113258019799045) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 927840486801653812) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1022424879364341808) (lf 14027432081) (lf 14027432081)) (node (lf 2023609) (lf 8560289131788860375062) (lf 2023609) (lf 2023609))) (node (node (lf 963857191810515078) (lf 98961684070428) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 1035940072937799756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641437727) (lf 846758103201513484) (lf 52232641437727) (lf 52232641437727)) (node (lf 3375389) (lf 990900780410650656) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140077751713934) (lf 7896017198347805163550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 918844288368394372) (lf 8456634458) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 990879888481452046) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211601) (lf 999906882033008708) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 810734803405406238) (lf 1384593) (lf 1384593)) (node (lf 11611234467) (lf 94566456623148) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 124808529657936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 1044939577087557652) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 8926494810) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 1035926878664048692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308434414017740820) (lf 1044959920468590648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 120958091477040) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 112156226453532) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 113257214591054) (lf 101716906541208) (lf 101716906541208)) (node (lf 14966988961) (lf 990879888347234316) (lf 14966988961) (lf 14966988961)) (node (lf 3260709) (lf 8191327236412815376420) (lf 3260709) (lf 3260709))) (node (node (lf 12013854883) (lf 927828392173748254) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1022408384273760268) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 7305739393590442262542) (lf 15638241481) (lf 15638241481)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 1044956074325377112) (lf 548899)) (node (lf 8412526040113757855876) (lf 1026907584781385758) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 1022424877082640398) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 5903633724897170210836) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 94566926385196) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1026916379263664174) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945487) (lf 1022408385884373028) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 8456634375) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 963872582355566650) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 1022439174357893188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 6494001599448057430048) (lf 3178761) (lf 3178761))) (node (node (lf 18144022421519) (lf 1026938369496236060) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685050028) (lf 125351842578516) (lf 12685050028) (lf 12685050028)) (node (lf 64328477483045) (lf 7674737324360576057356) (lf 64328477483045) (lf 64328477483045)) (node (lf 3359031) (lf 120958896963632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 7600896322462261133356) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 120956211978260) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 7969714097152671875092) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 98964502642693) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 1035923579323858990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 1022431475763118118) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 972880883672088598) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 94564040146972) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447589) (lf 112158508220492) (lf 103916265447589) (lf 103916265447589)) (node (lf 1558312547588464714) (lf 127558584336488) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3326223) (lf 999902482107449376) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031895) (lf 8456634396) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 1035945570495938646) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8191029986742780477454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 999902483718062136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598033) (lf 98959536390151) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 963864886579478572) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 1130525562327777302) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 990893083023835156) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574514024582) (lf 126450682986501) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221903) (lf 98962086985780) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 120958091026480) (lf 6107603027) (lf 6107603027)) (node (lf 2007273) (lf 104464343318560) (lf 2007273) (lf 2007273))) (node (node (lf 3825410071) (lf 98964368424988) (lf 3825410071) (lf 3825410071)) (node (lf 3422871575) (lf 963883575726997582) (lf 3422871575) (lf 3422871575)) (node (lf 14967038159) (lf 6493929530858903093260) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 999920074293493792) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 810734802801426462) (lf 2214830105) (lf 2214830105)) (node (lf 1026932878649892996) (lf 125352782200932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273498697) (lf 7969732108252646506510) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 999913479102775376) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646761) (lf 86870478979102) (lf 1646761) (lf 1646761)) (node (lf 12550791339) (lf 810743596075876398) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 124809469182046) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 9060728922) (lf 10805715085) (lf 10805715085)) (node (lf 7583703087) (lf 98964503232564) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 124808529936464) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 12752224410) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 113255335444508) (lf 14563942553) (lf 14563942553)) (node (lf 172631513325610) (lf 1026933973194670158) (lf 172631513325610) (lf 172631513325610)) (node (lf 14832836769) (lf 846773496364531724) (lf 14832836769) (lf 14832836769)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 86867459080222) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 124807187365900) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 120958896685070) (lf 893027) (lf 893027)) (node (lf 3539291) (lf 7969930296323065118788) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 6912598055) (lf 1035914784170360862) (lf 6912598055) (lf 6912598055)) (node (lf 14564270277) (lf 1022439170734014478) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 990874391325884436) (lf 2056395) (lf 2056395))) (node (node (lf 81000833945388945089052676) (lf 94566926483500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 95665968021550) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491847) (lf 124807321780260) (lf 131406606491847) (lf 131406606491847)) (node (lf 1728691) (lf 6789149499130388987926) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 8456732679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 102262903619642) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 124809335324742) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 855780696961450016) (lf 3293449) (lf 3293449))) (node (node (lf 1288047087694561294) (lf 126450683035676) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 12819218590) (lf 8322416724) (lf 12819218590) (lf 12819218590)) (node (lf 107598678076771388835266596) (lf 990910674673270796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 936853187909517360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 7896125292435443646508) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 7231862348601457147924) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723237347941498886) (lf 102263507877946) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11142049619144025096206) (lf 95665968250926) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12396576851988690042896) (lf 1022418282294476848) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 120959030968342) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 927837185984806940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025301) (lf 963882477960216652) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 6051171644292049518604) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 936853186835775520) (lf 3293461) (lf 3293461))) (node (node (lf 122608365592731) (lf 7895981169550786134046) (lf 122608365592731) (lf 122608365592731)) (node (lf 46734412161093) (lf 1035953265466703962) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777095) (lf 999883789201817614) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 120959031246904) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 6040027141) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 94566322225196) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 124806382174256) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 972880883537870868) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 8926494804) (lf 3288473615) (lf 3288473615)) (node (lf 131404458746023) (lf 963869283820683316) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 124807187726392) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 828752501724872740) (lf 16443580601) (lf 16443580601))) (node (node (lf 5972893717) (lf 102260219002908) (lf 5972893717) (lf 5972893717)) (node (lf 1396180759026647062) (lf 113258154065998) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 122609909481630) (lf 103364428922892) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522847) (lf 846773497975144484) (lf 3522847) (lf 3522847))) (node (node (lf 10805829777) (lf 7896125284738862252062) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 126452293927014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 7305658328797149446158) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490135) (lf 122060556173406) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033271307) (lf 86869740339205) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 810743598760230958) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022413883174158368) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 999920073488187412) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 125353252061284) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 918836587021303866) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 124807724646468) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 14765506714) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 102815008776331) (lf 1035941170838618140) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648923) (lf 113258154393678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777873) (lf 990888684440387596) (lf 1777873) (lf 1777873)) (node (lf 3522861) (lf 120958896881702) (lf 3522861) (lf 3522861))) (node (node (lf 95119098552483) (lf 86869874999326) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1022431474018287628) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 936853185627815950) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 8191327254005001420868) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 8191327255104513048646) (lf 155653)) (node (lf 125905692598437) (lf 963857189998084126) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 1022398488803180558) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7674728318260832927758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 86870479323166) (lf 13624254603) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 918829989817319470) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929432590) (lf 1022425977802244128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007267) (lf 104463940632598) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 126452293746693) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 927843786141843514) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631447) (lf 16846127294) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902529118) (lf 120960775831640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102264984453258) (lf 6040485916) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 117656066375764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 104466222252044) (lf 827491) (lf 827491)) (node (lf 3522863) (lf 990893084902883376) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 783720899202629676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 1022413882368851988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 104463940616212) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 95665967710213) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 1026916379263713326) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 1044959919126413348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566517) (lf 990888685111476246) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 86867458637852) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741530148) (lf 102262903799866) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384969) (lf 1022439175163199568) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 990893083829141536) (lf 3293453) (lf 3293453))) (node (node (lf 122606352326811) (lf 125351842578460) (lf 122606352326811) (lf 122606352326811)) (node (lf 175925618933792) (lf 117656066408534) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 990873291411587086) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375425) (lf 990900781484392496) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 927836089560449068) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 124807321665558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 6789194534027151147028) (lf 8523751535) (lf 8523751535))) (node (node (lf 113810124955787) (lf 112158508154885) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155307) (lf 927840484922605620) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 104465416609840) (lf 14027448521) (lf 14027448521)) (node (lf 16577781975) (lf 8191291199919214952470) (lf 16577781975) (lf 16577781975))) (node (node (lf 7895918115861830975622) (lf 95665967710236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 112158642487372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909873183) (lf 7969633027961332547596) (lf 52232909873183) (lf 52232909873183)) (node (lf 3277079) (lf 990899680899006496) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 774706005782396958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943860034904068) (lf 126452159529050) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805189808295) (lf 855771899660337166) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 936856487249707076) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 8455946247) (lf 1187973) (lf 1187973)) (node (lf 3154468875) (lf 1035922480617537580) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629901) (lf 16845881498) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 972881983049498644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288604689) (lf 8926396506) (lf 3288604689) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 98964368736308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 1022435875017654328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15638143161) (lf 882802294323183664) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805780631) (lf 102262903357468) (lf 10805780631) (lf 10805780631)) (node (lf 3825639465) (lf 963883578277150798) (lf 3825639465) (lf 3825639465)) (node (lf 1827033) (lf 6493974566855176880140) (lf 1827033) (lf 1827033)) (node (lf 3178789) (lf 936852087592583204) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 927828390294700062) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 124804905664524) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 7674638246268285353998) (lf 15638257893) (lf 15638257893)) (node (lf 3293529) (lf 120960776126552) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 8560262142076933308496) (lf 548875)) (node (lf 8412490009117514285188) (lf 86869875048478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094345) (lf 1022413881966198798) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 990906276760911886) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 94566926155820) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 927837186790375470) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945543) (lf 138003474546720) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023651) (lf 6789122477532624715798) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 8926494832) (lf 12013707411) (lf 12013707411)) (node (lf 434227) (lf 102262903570490) (lf 434227) (lf 434227)) (node (lf 135804116066455) (lf 1022435875822960708) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 6493992592248802672672) (lf 3514795) (lf 3514795))) (node (node (lf 156132798865420) (lf 8322187292) (lf 156132798865420) (lf 156132798865420)) (node (lf 103916399665325) (lf 7516930132) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 1044938477039058956) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 891816092124102704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 810742496966901804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1022425976996937748) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 6789122476433113088020) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 98964972896308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 95665968070702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 124807321796646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 990893083158052886) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 86869874556956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716797751741415444) (lf 927853681880711244) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777865) (lf 1022439175700070488) (lf 1777865) (lf 1777865)) (node (lf 3244303) (lf 936852087324147744) (lf 3244303) (lf 3244303))) (node (node (lf 122606352326799) (lf 126452159528988) (lf 122606352326799) (lf 122606352326799)) (node (lf 13356277955) (lf 1026938371106963542) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 846759202847375374) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 936852088934760504) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598021) (lf 3506559) (lf 598021) (lf 598021)) (node (lf 11879653541) (lf 94566456393772) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 1022435872735952918) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 846777894947979284) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600770206283894702214) (lf 113258154016775) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221927) (lf 927840487606960180) (lf 131403519221927) (lf 131403519221927)) (node (lf 941365585509941392) (lf 1022425978875985968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577798361) (lf 792721505682587680) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253401) (lf 1026919677798285340) (lf 1253401) (lf 1253401)) (node (lf 3825623063) (lf 112158508449868) (lf 3825623063) (lf 3825623063)) (node (lf 69825364418591) (lf 7231790286609372577804) (lf 69825364418591) (lf 69825364418591)) (node (lf 3391773) (lf 7969930276531855818784) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 810734800385507358) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8456732762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 8560009904213916385294) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 120959568150598) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 837756401169678366) (lf 1646737) (lf 1646737)) (node (lf 12550774955) (lf 94566456721452) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 124809066528856) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 7969876226739257507860) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 9060712538) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 1035926878798266420) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 15235268796) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 999895884635029552) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 112157702848540) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 113258019897422) (lf 1531963) (lf 1531963)) (node (lf 1826977) (lf 7969732107153134878732) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 8560289139485441769508) (lf 3309861) (lf 3309861))) (node (node (lf 8338730055520019054755) (lf 927828392979054622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 792710506875322380) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 8560117990604973473806) (lf 15638241449) (lf 15638241449)) (node (lf 3440987) (lf 990900782826569796) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8560289168072744091736) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1026907584915603486) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 6789077440436839301140) (lf 1958059) (lf 1958059))) (node (node (lf 24740957921293) (lf 94565516541959) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 1035923578652622894) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1022413883442593828) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 990879889018322966) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 9060728944) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 963872583160873018) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1044959921273897028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 846768000148488224) (lf 3211529) (lf 3211529))) (node (node (lf 52229017165847) (lf 117655261069340) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911243935) (lf 125352782102612) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 7969885229540465754124) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 999902483181191216) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 837764094731173932) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 124809334915092) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 990879888884105236) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 98964973010996) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 1035923580129165358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434513) (lf 138003474595878) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800679) (lf 120958896750614) (lf 8523800679) (lf 8523800679))) (node (node (lf 98966248267908) (lf 94565516541980) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916265447573) (lf 112158642438220) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547387064394) (lf 1044959923018727518) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178773) (lf 1044938478381236256) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076311) (lf 8456732700) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161633475) (lf 117656066588758) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 720660612304338958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260741) (lf 1044938479991849016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 113258757996572) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 963864886713696300) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 124805308432416) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 8560117993903508357140) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 7516880901) (lf 1187857) (lf 1187857)) (node (lf 105015105904807) (lf 1026919677798547508) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107619411) (lf 124809335144496) (lf 6107619411) (lf 6107619411)) (node (lf 2007257) (lf 936836693758705696) (lf 2007257) (lf 2007257))) (node (node (lf 5972893719) (lf 98964502642716) (lf 5972893719) (lf 5972893719)) (node (lf 1396180759429398566) (lf 113255738146894) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 14967038111) (lf 8191029985643268849676) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 1044956070567280672) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 837756399626174494) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 125352782299236) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 8560027918612425900046) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 120960776110168) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7379454317793767374980) (lf 963857190736281630) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 810743596478529582) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784587) (lf 127558583795816) (lf 52232238784587) (lf 52232238784587)) (node (lf 974931) (lf 990906277163565076) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 125353251962980) (lf 11879456909) (lf 11879456909)) (node (lf 7583703085) (lf 7896125300132025040954) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 124809066807384) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 114361827016784) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 963883575726948380) (lf 14564139161) (lf 14564139161)) (node (lf 1414197357163462698) (lf 1035941172449427534) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1810641) (lf 855780695619272716) (lf 1810641) (lf 1810641)) (node (lf 3375405) (lf 8560118003799113007142) (lf 3375405) (lf 3375405))) (node (node (lf 88253503491431971867082756) (lf 1035914782559600670) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 124807321583628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 999902480899489806) (lf 893003) (lf 893003)) (node (lf 3277151) (lf 990906280384790596) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 86869741010974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 720660612706992148) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 95665028186119) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 963865983809404974) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439662223) (lf 138001461313572) (lf 122609439662223) (lf 122609439662223)) (node (lf 9224480056518695862450) (lf 990883187553255446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 9060728956) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 102263037837370) (lf 1482805) (lf 1482805)) (node (lf 12691760790363645214744) (lf 1022439174492110918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))) (node (node (lf 1288081172622204950) (lf 7516930076) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 3825606689) (lf 8456634452) (lf 3825606689) (lf 3825606689)) (node (lf 130307766132933) (lf 999920072951316492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 972881984928546864) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 918828890305691692) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 124804905746454) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 990882087907393556) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590043142) (lf 102263037575173) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11142328842871013457958) (lf 95665968349230) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396716465226540187664) (lf 103365904982064) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974951) (lf 999903580947988502) (lf 974951) (lf 974951))) (node (node (lf 118207768879251) (lf 95663149137948) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 963882478765523020) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909938767) (lf 6124958620587021942796) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326229) (lf 972881983854805024) (lf 3326229) (lf 3326229))) (node (node (lf 105014031999119) (lf 774706003366477854) (lf 105014031999119) (lf 105014031999119)) (node (lf 55530505183301) (lf 125351842578522) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 6125039686479826386958) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 999903583229689912) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 7516422151) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 94566456442924) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 124806919045176) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407076245678) (lf 120958896734228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957263) (lf 8926511188) (lf 5435957263) (lf 5435957263)) (node (lf 131403384938639) (lf 963869284625989684) (lf 131403384938639) (lf 131403384938639)) (node (lf 117661905731730) (lf 124807321944120) (lf 117661905731730) (lf 117661905731730)) (node (lf 16443449529) (lf 120957286170660) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825475609) (lf 963872580610506780) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 963883575995449422) (lf 1515577) (lf 1515577)) (node (lf 14967087321) (lf 936833394284298252) (lf 14967087321) (lf 14967087321)) (node (lf 3178785) (lf 990888686051000356) (lf 3178785) (lf 3178785))) (node (node (lf 88521290481808) (lf 918821191442595870) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 8456732784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 6789194530728616263694) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178841) (lf 127558114312296) (lf 3178841) (lf 3178841)))) (node (node (node (lf 5033287691) (lf 86869740339207) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 810743598894448686) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784527) (lf 1022418281220735008) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 1044956069761974292) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 126451354222597) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526761) (lf 927843783457488954) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 124807858864198) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 122058542628958) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 837756402512576650) (lf 113257214492700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399583387) (lf 117653784674388) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564335777) (lf 846777894411108364) (lf 14564335777) (lf 14564335777)) (node (lf 3359023) (lf 999902482510102566) (lf 3359023) (lf 3359023))) (node (node (lf 99517413499043) (lf 963857187716382750) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899528773) (lf 1022435872064864268) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 120959030902798) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 8560262135479863541828) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 999920076843630662) (lf 90119)) (node (lf 125906229469349) (lf 963857190132301854) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 124804905680910) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 8191237152325639897102) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 783720902222528556) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786292748) (lf 918829989951537198) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644899552838074382) (lf 1022431475360464928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007251) (lf 120956615049238) (lf 2007251) (lf 2007251))) (node (node (lf 5570224147) (lf 126452763705446) (lf 5570224147) (lf 5570224147)) (node (lf 97318457376912) (lf 927843786276061242) (lf 97318457376912) (lf 97318457376912)) (node (lf 118211661586583) (lf 127558584090728) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 122060555894878) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 125351037141020) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 117656200593492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 972880883000999948) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 8560118009296671146032) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 783720901484331052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 124807187431444) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 936833394821169172) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 95665967710215) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 1035923578652672046) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781587041621250719886) (lf 1022413883576811558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 8191147084731138834454) (lf 7852564565) (lf 7852564565))) (node (node (lf 83417800140907063963435012) (lf 1035914782559158300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530132) (lf 102263038017594) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777879) (lf 1044959922079203408) (lf 1777879) (lf 1777879)) (node (lf 3326221) (lf 8191183119025716002848) (lf 3326221) (lf 3326221))) (node (node (lf 88521357582479) (lf 125352647884828) (lf 88521357582479) (lf 88521357582479)) (node (lf 175925618933792) (lf 117656200626262) (lf 175925618933792) (lf 175925618933792)) (node (lf 130307497435301) (lf 8191020979543525720078) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 990906279042613296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 927836089694666796) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386380) (lf 1022424877619511318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 846773496901402644) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198697611) (lf 963883575726948357) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510351) (lf 7896134304032744914996) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 124807321878576) (lf 14027448465) (lf 14027448465)) (node (lf 2023657) (lf 990910675344359446) (lf 2023657) (lf 2023657))) (node (node (lf 963853893275631750) (lf 837768490630152220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 1026932873548824652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451359) (lf 990869992742436876) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 7674737335355692335136) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104910) (lf 783713204902936606) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311491) (lf 126452293746778) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 7674566188674247294990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457359) (lf 972885284268736580) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 9060728860) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 1035922480751755308) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132676) (lf 124807724351556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 120959030951956) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436088337) (lf 7516930055) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 98964502954036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 124809335210040) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019664322756792) (lf 936845489851727920) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12416393367) (lf 102263037575196) (lf 12416393367) (lf 12416393367)) (node (lf 12416622761) (lf 963883578411368526) (lf 12416622761) (lf 12416622761)) (node (lf 14967054497) (lf 855771899526119436) (lf 14967054497) (lf 14967054497)) (node (lf 3195173) (lf 120959031083044) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 7896134291938117009438) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1022405085738827788) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 990888684574605326) (lf 15638257865) (lf 15638257865)) (node (lf 3342681) (lf 122060556189790) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 999920077514719312) (lf 286739)) (node (lf 8412526037914533249156) (lf 8486529181489698734110) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 124807187382286) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 8191327224318187470862) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 1026915279751708679) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 927837189206294574) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 1022439171941974048) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023635) (lf 846764700942467094) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 8456634373) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 102263037788218) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 124809335308356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 7969732118148251156512) (lf 3547567) (lf 3547567))) (node (node (lf 156132597465100) (lf 8456405020) (lf 156132597465100) (lf 156132597465100)) (node (lf 12685099188) (lf 8322236500) (lf 12685099188) (lf 12685099188)) (node (lf 1859747) (lf 936853185493598220) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 936852088397889584) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 810742499248603180) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1022431474555158548) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 846764700808249364) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 98964368424965) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 1026916380874407982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1022424878693253158) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 104466222333974) (lf 2007221) (lf 2007221))) (node (node (lf 83572884127876) (lf 94563637493788) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916265447603) (lf 112156226519116) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696389844703002698) (lf 1044959922616074328) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 972880884343177248) (lf 3260687) (lf 3260687))) (node (node (lf 122608365609119) (lf 126452293746716) (lf 122608365609119) (lf 122608365609119)) (node (lf 14161584323) (lf 1035945569556414550) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 855766402102116366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 972880885953790008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 963864884297777196) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849541) (lf 124809334931478) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 855785094202720276) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 6040485893) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 927840487741177908) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 828750302701617184) (lf 16577798329) (lf 16577798329))) (node (node (lf 1677910037) (lf 1035926877187244060) (lf 1677910037) (lf 1677910037)) (node (lf 3825524759) (lf 112158642667596) (lf 3825524759) (lf 3825524759)) (node (lf 69825364353055) (lf 990873291277369356) (lf 69825364353055) (lf 69825364353055)) (node (lf 3440925) (lf 990906277968871456) (lf 3440925) (lf 3440925))) (node (node (lf 2214846493) (lf 810734801861902366) (lf 2214846493) (lf 2214846493)) (node (lf 1026930679425286276) (lf 1035953267077333092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 6789140487533087719438) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 972891881338503248) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384601) (lf 918821194462494750) (lf 1384601) (lf 1384601)) (node (lf 11611234443) (lf 7527082325669036064814) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 15235514522) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 990899680093700116) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 8926511194) (lf 11879456911) (lf 11879456911)) (node (lf 3288719405) (lf 98964368916532) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 124807724630084) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 103366442303544) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 112158508154908) (lf 14563877013) (lf 14563877013)) (node (lf 1414197357163462698) (lf 113258154115150) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832836817) (lf 6494001588452941152268) (lf 14832836817) (lf 14832836817)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 927828393113272350) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1022413881831981068) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 104466222268430) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473755) (lf 8191246189211708604484) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 1035914783230836766) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 846759203250028564) (lf 1859787) (lf 1859787))) (node (node (lf 42334217805837) (lf 94567060602924) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 95665028497454) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 8456732677) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 963872583295090746) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 1022431477910601798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 990883188224344096) (lf 3227913) (lf 3227913))) (node (node (lf 52229017165839) (lf 117656066375708) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819316910) (lf 126451354222676) (lf 12819316910) (lf 12819316910)) (node (lf 107598678076773038304280644) (lf 7969930265536739541004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 1044938479454978096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 837764097012875308) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 120956212174868) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 6789140490831622602772) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 98964502642695) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1035923580263383086) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1022439172344627238) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 999902481436360726) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 94566321848348) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8412679180088710447180) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 5460875833932270125068) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195157) (lf 882809991307231264) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 7600833264370896437278) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 117656200806486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 104463940567054) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 936853188446388280) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 5637373957) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 1035922479141044268) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 124805576867876) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 104466222317588) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973581) (lf 8926396500) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 98964502904884) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 999895880944042032) (lf 6107586579) (lf 6107586579)) (node (lf 2007225) (lf 120957017735200) (lf 2007225) (lf 2007225))) (node (node (lf 2214797333) (lf 918836583665713180) (lf 2214797333) (lf 2214797333)) (node (lf 1396180759429398550) (lf 113257214541902) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 14966972575) (lf 792718206208180236) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159))) (node (node (lf 10625473221738958618640) (lf 837756400431480862) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687948871) (lf 126452159610982) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 6789149494732342476814) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490133) (lf 999917877149286488) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 86870479028254) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 8486313017503677579310) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 1022407286104293408) (lf 44535523139599) (lf 44535523139599)) (node (lf 974899) (lf 8191291198819703324692) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 125351842578439) (lf 14026940557) (lf 14026940557)) (node (lf 7583703081) (lf 918836586081779770) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151174) (lf 15235514556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915598884980) (lf 14765490330) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 7969822190145161576596) (lf 113255738097692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 113258020077646) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832771233) (lf 7305703363693911605260) (lf 14832771233) (lf 14832771233)) (node (lf 3391789) (lf 936852087726800934) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 86868935475230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1022424876948422668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1044938477173276686) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 8191291225207982391364) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 127004935774371) (lf 86869875228702) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564335817) (lf 1022399588717477908) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 792718206745051156) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017453136398098436) (lf 95666572230702) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 963865985285799982) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 1022424878559035428) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8191102048734865047574) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 927828389891653660) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 1035930176393625658) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691760790363645214744) (lf 1044959921408114758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 990888685782564896) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615255) (lf 8322236444) (lf 88521357615255) (lf 88521357615255)) (node (lf 21475295280) (lf 8456732756) (lf 21475295280) (lf 21475295280)) (node (lf 130307766132901) (lf 1044956069225103372) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506491) (lf 120959031181360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 918828890439909420) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921925) (lf 1022405086409916438) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307430383788) (lf 8560027921910960783380) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 113810124972175) (lf 102263037575175) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328842871013457934) (lf 837768495193604148) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226405969936) (lf 124807187660848) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974935) (lf 1044939577221775382) (lf 974935) (lf 974935))) (node (node (lf 118208171548823) (lf 963865983540641820) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 963882478899740748) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364451415) (lf 6789041407241773760524) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 120959031050272) (lf 3162391) (lf 3162391))) (node (node (lf 122608365592719) (lf 8486276979910565527582) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042086981) (lf 125352647884890) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 6493974567954688507918) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 990899682509619256) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 9060614172) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 1026915280557473836) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629957) (lf 15235252378) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 999902481302142996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 8456404999) (lf 2214731789) (lf 2214731789)) (node (lf 131404458745999) (lf 963869284760207412) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972369429) (lf 1022424879901212728) (lf 48933972369429) (lf 48933972369429)) (node (lf 1908953) (lf 120957420388390) (lf 1908953) (lf 1908953))) (node (node (lf 5972959257) (lf 102260621656092) (lf 5972959257) (lf 5972959257)) (node (lf 466997) (lf 8412679181188222074958) (lf 466997) (lf 466997)) (node (lf 14967087313) (lf 120956614967308) (lf 14967087313) (lf 14967087313)) (node (lf 3211553) (lf 8560081973902582349860) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 918821192918990878) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1022395190134030348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 846773496498749454) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211609) (lf 1044957171957956702) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9597722763) (lf 86870479306782) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 837765195719196718) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 124807187529760) (lf 52232104534031) (lf 52232104534031)) (node (lf 111830139851395718072385586) (lf 720660612841209878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252850316) (lf 126452763590758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526737) (lf 7896134307331279798330) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804250415303) (lf 124808529952848) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884832141422) (lf 120959433654340) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 86871821664394) (lf 113258019799068) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911276699) (lf 1026938369496236116) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777825) (lf 7969822179145682452492) (lf 1777825) (lf 1777825)) (node (lf 3408175) (lf 120959031099430) (lf 3408175) (lf 3408175))) (node (node (lf 125905692565667) (lf 8412679154799943008286) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 124809334849548) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 999903580411117582) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 999920076709412932) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 990910679236673616) (lf 155655)) (node (lf 125906229502117) (lf 86868935524382) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 1022405085873045518) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 7969885230639977381902) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 810742499852582956) (lf 11476787339) (lf 11476787339)) (node (lf 11068532859376786243596) (lf 927837186387722286) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858300615) (lf 1022435873407041568) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 999883789738688534) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 126452897923174) (lf 10134659219) (lf 10134659219)) (node (lf 97318323159184) (lf 102260621869114) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804653068487) (lf 1022425980218163268) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 127558114033768) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 126450682986524) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 125351037190228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 120958896668684) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 104466222546992) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 1035920284480454790) (lf 783720901618548780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 124807321649172) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 120956615032852) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 95666572345390) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884109) (lf 95665028546606) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 1022418281623388198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564533) (lf 846777895082197014) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980732527781374738436) (lf 86868935032860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 102263038115898) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384921) (lf 124809335472216) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 104466222415904) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282391) (lf 125352782102556) (lf 105014166282391) (lf 105014166282391)) (node (lf 1597507) (lf 8486529212276024311894) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 693636815516778510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440961) (lf 990910677089189936) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 94564040474668) (lf 12416524455) (lf 12416524455)) (node (lf 12249124496039062568972) (lf 1022425977131155478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 855780696156143636) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198828687) (lf 113258758094926) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155303) (lf 927840485325258804) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 104465416806448) (lf 14027432137) (lf 14027432137)) (node (lf 2023641) (lf 999920073622405142) (lf 2023641) (lf 2023641))) (node (node (lf 963857191877664902) (lf 918833285130780700) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 1035940072803582028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418639) (lf 6051198665889813790732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 7969885240535582031904) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843072142) (lf 783713205037154334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 8322416730) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 7969714093854136991758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 120959433932868) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 774706006386376734) (lf 1253521) (lf 1253521)) (node (lf 11745468587) (lf 94566322405420) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 124807858569286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 999903580813770772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 8322236421) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1026919679543509044) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974708232082422267924) (lf 1022439173552586808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1024123) (lf 972874286870757424) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 963882476215304220) (lf 14563877015) (lf 14563877015)) (node (lf 12416622745) (lf 1026933971449757774) (lf 12416622745) (lf 12416622745)) (node (lf 1827025) (lf 7674566187574735667212) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 8191246171619522560036) (lf 3227941) (lf 3227941))) (node (node (lf 11476983971) (lf 927828390697353246) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 1022407284762116108) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 846777894545326094) (lf 15638257833) (lf 15638257833)) (node (lf 3359067) (lf 127558114328680) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 999920078051590232) (lf 548883)) (node (lf 8412526040113556504708) (lf 1026907583976079390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 124807321600014) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 999920073085534222) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 1035922481221517356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 95663552102446) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1044959918857977888) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023603) (lf 855771900197208086) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 8926511216) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 963872580879171642) (lf 483379) (lf 483379)) (node (lf 8191327264458147414166) (lf 138003474841668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 990882088712699936) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 117653784674332) (lf 1302559) (lf 1302559)) (node (lf 12685099180) (lf 8456454228) (lf 12685099180) (lf 12685099180)) (node (lf 1876069) (lf 120959030886412) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 972880885416919088) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 810742499382820908) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 1022435872601735188) (lf 6107521035) (lf 6107521035)) (node (lf 7315693613) (lf 855771900062990356) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 98964972994612) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1026916381008625710) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1022425978204897318) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 936852086653059094) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 963864884028997660) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 112157702914124) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547588464722) (lf 124809469722718) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3293455) (lf 120958896832544) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 8322416668) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 1035945570361720918) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 990874390923231246) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 120958897029176) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335889) (lf 8926511111) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 963864885774172204) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 1022439171270885398) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 7969822183543728963604) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574581174406) (lf 125353251864660) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 963869282075836468) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1022435874480783408) (lf 5839167571) (lf 5839167571)) (node (lf 16577667257) (lf 103364831690784) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214797335) (lf 98963563118620) (lf 2214797335) (lf 2214797335)) (node (lf 7986421783) (lf 112158642765900) (lf 7986421783) (lf 7986421783)) (node (lf 12913288357382309134366) (lf 6124994649384040972300) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3490077) (lf 990910676015448096) (lf 3490077) (lf 3490077))) (node (node (lf 2214846481) (lf 810734802667208734) (lf 2214846481) (lf 2214846481)) (node (lf 1026932878448541828) (lf 125352647983204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 7305649321597894688782) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 120960239239248) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646745) (lf 927828393717252126) (lf 1646745) (lf 1646745)) (node (lf 11745452195) (lf 7600869301964008489006) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898083468) (lf 16846127258) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 8191246162823429537812) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 8456454151) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 98964503134260) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 124807858847814) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056379) (lf 120958628347960) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 112158642372636) (lf 12416458905) (lf 12416458905)) (node (lf 172631513325618) (lf 1026933972255146062) (lf 172631513325618) (lf 172631513325618)) (node (lf 1810649) (lf 846767998806310924) (lf 1810649) (lf 1810649)) (node (lf 3227943) (lf 846773498109362214) (lf 3227943) (lf 3227943))) (node (node (lf 55528894308389) (lf 963857187447930910) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1022418279878557708) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 972880883135217678) (lf 909421) (lf 909421)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 1035914784036143134) (lf 6912548903) (lf 6912548903)) (node (lf 14027399365) (lf 124809334865934) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 7969669061156398088212) (lf 1859755) (lf 1859755))) (node (node (lf 80999653353768227677749252) (lf 94566321848325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 95665833803822) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 124807187562532) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859763) (lf 8191093041535610290198) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 8926511228) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 102262098313274) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1022435875957178438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 846773497706709024) (lf 3260681) (lf 3260681))) (node (node (lf 52228882882575) (lf 117656200593436) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819316894) (lf 126452293746772) (lf 12819316894) (lf 12819316894)) (node (lf 107598678076773038304280612) (lf 990906276626694156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 882809992380973104) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 837764097147093036) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022439171136667668) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 855774099086278676) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370651179753903570950) (lf 102263507779642) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 95665834033198) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1044959919260631078) (lf 62127843418129) (lf 62127843418129)) (node (lf 1040503) (lf 936853186164686870) (lf 1040503) (lf 1040503))) (node (node (lf 5838725143) (lf 94566456066076) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 8486466156383682871372) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810636) (lf 5903597691702104670220) (lf 1810636) (lf 1810636)) (node (lf 3277077) (lf 891817190561988640) (lf 3277077) (lf 3277077))) (node (node (lf 122606218076303) (lf 774706002963824670) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 117656200904790) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 120956614983694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 972881985465417784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 9060384796) (lf 598057) (lf 598057)) (node (lf 8560118009301034123428) (lf 94565516918828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 124805711085606) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 936852086518841364) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 8322187269) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 963869282344288308) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 16443580633) (lf 999887088542007328) (lf 16443580633) (lf 16443580633))) (node (node (lf 3825410069) (lf 927843783054671900) (lf 3825410069) (lf 3825410069)) (node (lf 1396180759429300246) (lf 113258019848270) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 122609976598687) (lf 828747003227209740) (lf 122609976598687) (lf 122609976598687)) (node (lf 3490079) (lf 6789194542823244169252) (lf 3490079) (lf 3490079))) (node (node (lf 10805829785) (lf 837756400565698590) (lf 10805829785) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 126452293828710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 846767998940528654) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424599) (lf 1044953873423073368) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 86870479208478) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 810743597954924590) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 1022408385615937568) (lf 52232238784583) (lf 52232238784583)) (node (lf 811091) (lf 990910675210141716) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 125352647884805) (lf 11879587985) (lf 11879587985)) (node (lf 7583703057) (lf 918836586887086138) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038389123694614) (lf 127558584074344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208915598884972) (lf 122058408411230) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 102815008776339) (lf 1026933971449659420) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 113258154295374) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810593) (lf 7674638245168773726220) (lf 1810593) (lf 1810593)) (node (lf 3457325) (lf 972880884745830438) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 86869740781598) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 1022425976460066828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 891817189354029070) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 86869875327006) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 124804905730068) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 828747003764080660) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 95117487743115) (lf 95665833492485) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 963865986091106350) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606491791) (lf 124809335046180) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566565) (lf 846773497035620374) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 86867055984668) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 1035930177198932026) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854838808) (lf 1022435876628267088) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244301) (lf 846777895753285664) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615247) (lf 8456454172) (lf 88521357615247) (lf 88521357615247)) (node (lf 21475295264) (lf 1026938369496268886) (lf 21475295264) (lf 21475295264)) (node (lf 134705812644037) (lf 7305577264003856629774) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522875) (lf 999903582692818992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 7896134299634698403884) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 1022408384944848918) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 112159112429644) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142328842871013425166) (lf 7896125296833490157620) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027448525) (lf 103365905178672) (lf 14027448525) (lf 14027448525)) (node (lf 2023655) (lf 8191237156723686408214) (lf 2023655) (lf 2023655))) (node (node (lf 118208171532435) (lf 95665028186140) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 112157702963276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232909938719) (lf 846754804666581004) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211543) (lf 999903581619077152) (lf 3211543) (lf 3211543))) (node (node (lf 7010483411371519295630) (lf 774706004842872862) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926090784102505085681668) (lf 125352782102618) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 6789122473134578204686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 990910677626060856) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 9060712476) (lf 1384583) (lf 1384583)) (node (lf 3154468899) (lf 1026915281362780204) (lf 3154468899) (lf 3154468899)) (node (lf 121509793800333) (lf 16845865114) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 1044938477575929876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288473613) (lf 117655261069319) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1035926877187555380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1022425979412856888) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908921) (lf 103365905432624) (lf 1908921) (lf 1908921))) (node (node (lf 5973155865) (lf 1026922976333217820) (lf 5973155865) (lf 5973155865)) (node (lf 466985) (lf 8486466157483194499150) (lf 466985) (lf 466985)) (node (lf 1827037) (lf 999883789067599884) (lf 1827037) (lf 1827037)) (node (lf 3244321) (lf 990893084097576996) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 918821193724297246) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 1022398488668962828) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282160193960348811304) (lf 855780695753490446) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3227993) (lf 120959433949252) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10403029131) (lf 86870345105438) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 837765196524503086) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 124807321747488) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 792718206879268886) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 126451354222599) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 927843783860142138) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 124809066823768) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832141406) (lf 120959567872070) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 102265185853586) (lf 113258154016796) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911211163) (lf 1035945568885194836) (lf 105015911211163) (lf 105015911211163)) (node (lf 1712289) (lf 990893082486964236) (lf 1712289) (lf 1712289)) (node (lf 3440943) (lf 846777896827027504) (lf 3440943) (lf 3440943))) (node (node (lf 125906229436579) (lf 8486466131094915432478) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 1022439170599796748) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1044939576684904462) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 1044956072983199812) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p30029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4082889c035006e1ab481f477ba2261dea8b1d019073d458613090248deb1b9c37a428b8516187a857c4d30a7a14ba37ec6f3215e1bf23e2c81d0f89457e29e86fa9ab33b3c0c38d58a2bb20fc3d5839ca293137c8a4515b84ba40928acc30b06ba0d4a8abc8430ef545561178cb6a28f451c02c5153858a0b341c4515180b2451c04e47ff903a1ffa393c03b105e1c9c05b512d8c9216ca38ac82b0e2a016225dc4bb225a016289ac059226a07ca3fec7fd105a20e28a7c16500e545361638224a2971f6c39ec82f0e79208e41b88230cf945268a481270fba1cd64188734a293101429051478e3a1c4a8a2c1010271450e0b38140a2830fd4255513f86aa211c3c9c82d0f2544f63538825905a209433e478b906e1e2a3efc82b0fbd44ee4178726a24744ec8918ba2a27714f42a38b6a8f931f2438ec8310e3944e607c8072a26f01640fa91358eca1c4a896d12d0e2944ce204815d0a4244c625e912f8fbe44b641587caa257056438bc0590e2e204c894c7e10a41449e02182e88ecf20ac3b3512581de01ca0cdc13503351fbe80c839c8e071ad429e84d30a5e1fbc3fb879d10960dc42fd870283031a4c344912482ff060400e817ea24b149428851238a822d8a890c29b071d1be681086a10df114d61b8879f0a69447e31986f68f3f1e7c3d687f0a2331af488c47d7905a1f5a420c7ad0f3d201e40e88068f2b0bb415e46fd90821e541b6c6e90dfa19d41b65051a08e20ca812c6ed20494076376901d06de180482850c38c52430a85bc585216d447635986490df5446e07680caa23304dc1ac511787aa16ca86cd05321b144562e78664a227210c3d1511185da0e82887c43108c9443620d8072a2171d84853d0a700b11bc632186f09023414c37d46039022180a41ac6e70d6a1bfa384c70910691f9e25786668e1f031c25346f18dd6414c86c87e70df61c3c33488330de1442642187e6a1b31bac298852f0bf24362380c64f0e01441e373863305da1bdc1d09105906a20dc3d251038d6e1bfa829c6e710822114387870910661fa48294303821e0522180c30300d20c0228ac63121f5143e28a868d0a1d440632890ff8dd21adc37e50fd887210dc01450fb8dd21bc43c190f98dd21acc32486fc8b6f16142db50f78b1219541f786c30b9543d621890c8a1e7092412185a8a1e316242c68224901b1c3c4068602a1df161c343902320ba09242d4470b8e161fba876c63121d7150437490e90de220cc38787e7108240ea874c541085a193c37486690cda1bec822852ca1cf20dc3f450e5886a10cc0145045a08a1fa2871c02502f90ece04683b3022e00a2870c2c70609437e1798664a1bb173c2da50db900a211a86cc6730df5435e2c5858d0051435635a85470df5434e41d87c1903a1f02868c629095e109c04a8444a19f1994866c835106e205a1abc36106ae053c1d150cba02e2052864c63b2111431e32190c58dd21bf2861c2f30ccd4306063827107260b9285fc27105c942f62c3863921111e0e85788408e1b1c343c150b38dd2096c85950bb8efe20164168804a173096c17782ba901f203c30150b787aa16da85ac0f3060942ce1768703215a0aea37dc6e90df542c63f390af908620ca3c0c81d0f0142b63c0881d109142ae1118657044d42a602382230cae4172095c033021604aa853c8130e2d42961d583f2869300dc12181e304190cfe19f86870691428e0238245058e088a052c03305360292085c10d02161a6a850c3110701427e01a86ad02654276208848d09953d1e34786990a193d167a28f4707fa3d2a7a2c3ff08123d1284dc03502d601ca283c5bf082a141a84cc5890b82187a84bc6af068542560f1820aa1271ab41a150918686167c1e6508f80920ebc21883f0a11b091412182aaa117320c1fe8c84a1131bbc135861ea10f1954842c4310c3d41ee133907a9e1308c411b8f08a10700cc152845b0151141e0238506a103011c12380728a0f089c01383f48a03141c280869aa0ff05bc0ed507d872e0e641bf907b8cae0b8a83cc049082a01ca83bc5e3041941d614d8306a0e70ec401450718dde0e5a837c3370d560832836c2a120bd41ae1b490698d5a0d1a833c33106d1419608483350255418e82f80a720c318ec155505f806602923b2c8310ec94176121804703c6089a82dc2c720b3011c12282288003002c002800100b20f5c38887b7905e1eda82bc4c700e5415637387950f3a1c3c38588330fde414e29785310cda1be62f986f8a0a319ec299504f8dd21adc381504d883e01ca3ccc7990df220cc387879510420db42ff867c8f3317c42fa867d06da20944168798a097041c09850498cb212aa823c8430f2941163848844a0870fa4014504186ba0e7a81fc311068d40f60e182cd0381169e2c385a6a0771ba4327842d0df619cc2965039909a0e843d5c70d0f5540de09b819aa06b0f1401450338d4618cc379502f86de19bc8175031908a1e5e41b8796a05f0dc42fa86f2a05b1ba43f387e90e1e1c2441988450de217bc37d502b8e4e20bc3e350298dd21bfc42287090fd210ac31a90290cee14b2814c6e90ca2096c37e90278c062114407c837101d40961878372a0470c5c11350218dd61344296501f8756103c35583cca03b1bac1b8501b85da19441ce86fd20331e8c80bc84310814056033806d060d) (ReplayFast.packedGroup 6 0x414c37f51038ca6440a8fbc5cd0b8d47d635186f4816702cc32982bca3e71c6441951f18e2a1caa8f7c61d055d47b626984d1170147ae187836e82cf059c0a351e9848e08a28f3c06b07954796176839ca3c70c441a151e18a9a1c02151c2a30c3d477e0b18140a3bb081c8edc6390b5947662f986f2a3af196430f51d586ee0e5a8e9c26b07014746188869aa39f1e0c37a51cd8d3e1bca068c08701a1472e13590a0a393020482f51b589a246d2879c6bf21e5471e1f784a0a38b0eb41e4502da05a14b42f985f923871bcc3c186faa36b1a8437c902d0a5a21148da51c18f5a1f2a8dfd017237b14b48dac5f90df543ce2f185c50b92181432b90f3236a088a8ddc7830de546e632b85c4a36f1f5441e51b583c616a23ecc6f320a20dba33ec7d90cf946ce1248222a36305ac1b443c78c6e0f1c2d351af904621128d6c27105d146ae04280c8a353043c8d3c1650281469612a85eca34709441b451a189ea1f5c3f5519f82d604ba8cec2710701466e04280d0a23f18b488f5199840e0d028cbc6330de51be687387090df1465604280caa32712fc21884a0a30b18c43795183a1621bd28c0d0b10de5454e8289024819f03bc06751518f8a1fb28a6c42b0a59451612985eca28310b42965133821e0502896c50f0a1a13640a0511f877a165288bc0ed019d440e12d86028947184425150ef87560fd285cc42b204141f60dc907ca16700ac8a845358dda14d2848c039212141de12690768f331b9c3cc50af8086464a294c05d0a5141d600c91408e071bb438146f98dce1be2095c1690255418e0199062a05f1b9c817501b8dd2406a837c0e52265419e35c9116a0cb1944859503b849a41ba421c541207520de2c2918490631bbc8a9482f807a4512416c585225920ae023914c90531ba485748278dce447a410c04721dd20760b283689037191c85c48138dd2440a405c16b20c91fee12690668fef03cc83a45958b061652092c02d024916ce2c285b283eb00bc0fa41f7805e07da0f9c02f03e50efe01883be878300c41e0409b8056026a04bc02b012d02660158098813b00ac04e4139807a04e2094c02d025102d601d80b4817300ec05c40b7807602da05dc03b0175086e01f821a878700c41e14127805a049a1ecc04107b10f6e02083da87af01041eb43dd80820f7237fc6e90dfd16d62c285b48eeb20dc3ba474b906e1d2a3e6c8370ff51c6642187188f23210c3c8475390861d4a3d9c8130f651da640987688e43204c390472d90261cb23dec8130f991eee40987bc8edf20ac3b7474190561d023d6c82b0f751de63d687788eb31eb43ac47518f5a1d423ecc7f70fb11f563fb87d48f871fdc3e147578fee1d5a3a7c7f70e9d180e40e86028fa7207440d478d905a1e323dac82d0fa51e863d087b490131e8440547e58f421f923e7c7a10f9d1efe3d087be8feb1fd440447878fea1e1a3b8c7f50ee11dae3fa876a802720c400947b190621ec23b6c82f0ed919f6414867c8e37209c33e4719904219f202cc71b00b11c4e38c80588e231c4c02c47078e220162009c70700254376320858521b90dc62a2836f0cf61ba41b886010cea17ec37d87e9908a20dc3f4852c8e031ba4380436f8dda0dba1b9c6ed06e51bde37386f68a631bac298452d8dd614b2297c6eb0a5d14ce37585328b2f160c2cb45998b0616628bfc04922fd45f60249180a2f3010c8be5143808a450a88dc043223542a612190a8a157011c85540a581e60292879c58721e5429602490a4a18319648604303808a0c0a86ac64f21a9428637790a0a12b090c84a45078492141a841c0f5210541b603f906c8447011c1114225808e0892113c047044d08ae023822a87eb01241fa43f780920fda1f9c04907e50fc602483f08453011c114420b806e082a811c04720450e263778388815700cc05540a78066029a0f5c58d03d50ed62c583b4826300d4098412d806a04b2066c0430199034602180d08b9716242e5504b806a412a0a1c045028505160228144829301140a44147808a051a067c043019d032602180c88197010c06540a9806602a2056c033015904be01a812e828301140a04133806a04ca2d4c5870b5116ae2c385aa8b9316242e445c78b12171a2e2c5890b89082601b8208842300dc108420d806e0832107c037041d0f2e01c83ca879300e41e443cf80720f3a1e6c03907990f4601c83d087031bbc1c043838dde0e0a1c2c6ef07090e1e3778386a0671b9c81945ad8b0e16b2878c0432305407e37391788e0b011c87842638072407a12fc82f04be098c3828012a327032404391918112187a8c7c059024a1cd4389518da31a0bc41798a24a31b2adc1768a66a3170fd42c583b10d3509de30b827704ea1a6c8c4c4d709b200a28a4c159006245228c3cf6f1efe0d3474f51858c9216d28c1c0ef091245f28c0c48722ff0ebc1f9517d8112032a8bdc043008e0b8a8bcc6eb0dd22f2a8bad17522ef01242874529827a14a48bb5141804210e48a051758d82143c8ba8510a2ef1b042878511082245d61d883f2a2e7363c73281871e7945c621c80c3011d45be0c38d5c9ceb05cc1b44e6f8a52143a6d2ce751b4a11e4737516d8032006c0be516b8b0a193435d82190b691bf637386fca17742ec15d51698d3e18ac379c6e70de5459e0e68e2c8eef20743bb5165885a)) (q (ReplayFast.packedGroup 6 0x320426f8c86a73b161c2c583cca7371fd43895399856e1e829cbc453082e0f2a9bdc03526f54e560b58132a723161c2c4939113114e4e18f8c9ea723261c2e78984a71f161c2c48b93271b2e6c2e78b9686df21143cb836ea717161c2c4806100be17b29c4cbfd030e30ca9c3d3770dc933a6674839b19ad4e166448ce50736334a9c1c24d05594e06126820ca6ff1a9c2c98322a6fb346c69584f1189d4dee084937980fe435a9bbc5870b124dd6037806d0bd9480e3579202a383470425c53738c0a182c172537187fe0ea426f83db0a3a1eec3f0536f8c72169a9b6c73b0fca146a9b5c3ab07994da60a293678a0a142c34d5365848e089a9b1c10702c205129b0c1e304114d7e079905ea6bb08341a4824f0b8d4d6e18b8275070146ce2e591b30b894d662d6824f0b4d4d5e31d82b0a6ab1b2436a869aa6a703ac8d55351808a010c0e4534f89a614b2108c24d0421250e4a1893ea69b008c106534b870e4d260dc8398a0cf16148335347a16214ca9a2c6f3216245029a1c7d321bd4c8e8cb90cd21bd250e99189428ec708ec3b1534182ca051a99fd01721f14cf61f786c30a19457e35a915ea67718e415753238d6e2504312864326464ce6379930fa61e20ca843c589210d4cde420884d21894cd62e7864121bd4cce135839907014cc686285fb06e54cbe1798282a1bf18a486f532d901a1dca38dc6030e354cae8e283c907561432994c7ff0fd91f0e2ca84430f862002991d32312814c9e2f186e4a64b0f5486a854710921f1424053238d4224ea990c2f307394c7e2e682eb0cc94c7625f910ea6070bac981531b839a40e48625319862240fc1a0816b02594c5e31286f6a62b1a3c1c35313840e18e415553118cca165c3e68816a61f405c862530d8c6e119423685a701ea17ac2f48072a617173c2ca530981460aba983c68d0dc94c1686586faa60707b415552038c72480a36bc11102261b2e36b86ca8277008c00e813b25094c0608592e8a4cf0c7c0f9508f87ea0fc48479266a5ff051497ec11302221a6a97dc07d01d2417c05392ad01924be62188659244d4bde11092f58cae0b82979c023034a477a978c4df020204a2977c6050c2211a2906d20d0bd911be237860908cd4bb623184510c3d4bae18b8275070d4ba60b4812ca5cf0b6c9135085879a0f2431b9084a5cb00ac070870689fb16ec27e83f4a5c7182c30e846aa5c3008c00f8182813b061c04e52df830e049a097c335025d4b760f783c0a5b71abc2d644a98f7e1d1a1dfc4df07520efa251c4a309513b06020803d1d811e86389878705f11d8e01f802f03be44dc10d876d0ec61c1c2ec81f48e4b0efc3d08724a4a701b492952278c76489a96cc16f0ff544de01785d50b9e44da96bd273025a1ab408550cf8c4a433a96ac4010e294b4e0388304a5a3410488292cf8c4a4822966c6090c3a0aaa965c44b08b6187a964c48f01994aee22b80f50042029a959c11500fe0de40c14f359e6a3cec95d8f4108164aca963c5a307994b1608a869aa5870794106433d849e008c085833d0e73168410647238486088a02ac05500a2015c0f9876b0e721c8c0928009012d4b0631b92bf8d5616a2365c6cb0d354af6084812ca5773cd436e8f3a9e6f123c07784ca9e6b3cf42028f3507f20ffc79b83ab08123ce422983c8a57301fc05352b7811605f295ac077016e026438e8728a56715e479c5269824a49a409c52b180ee02e2957c59f07994ab603e80e901950db680b904706d94aae37692ab0c061e6c424836ca55719c433c92a9a18a4a9e8188372a54b0204951c0f5014d410e8c492850a1a04fc82152a184960832867d0cf0de54a7e87e9266a53b0934105529b86160d74191510d8072443294cc40901ca12ea94bc395018e0e5a94ac4d3099e2e32949c5ef21894a4606c80d71e354a3e07280db1b794a360168031005e38e2945c4091a494a2638987f50bc14a1e62484ef1a451dee3bd839ca50b462428852838d6643e486d882ca5031a3c34c8510a4ff0464014527d84c20af2877c40f21dd49ee0ef81f2a4f30a5c10543c78b4e0f1c877527781da0bfa93ac02120bd49ce0b68132a4e309ac1c251af8b0646ba937c7830ded49b64199017102549ae0b18146a4d31cd439f52678caa187a932c07f02f9498e042817ca4c303a4056525f8f1a0c9292ec6a924b70d74185925982460c9292bc3890632052292ac23b214d488e3169222a4a7019c18252518762136a927c42b088d493609184e8a493429c9244749a2121d22925c11709b600840be52498fc21472923c6310ded0d561ae830b06a902ce12d80b2a48b212c41e904f0dfe17bc921c6690de549068298812a4671fc43858841109648ca91fc067025948f608d835b068548ee0f68596a473195436183ef0b8948de09189b0a46b18041b95233a09e1bfc2fd867506e548c6328904ea45f1a8437a522d84ce0aba915c26705c948a6357869aa44f099c30f522589a214ba911c3bd0b3148861038346a43f0de434d51998d5e466290ec6f30f061bfa90dc2b108be16b290cc277070d485e25f92158862471e32a91c6a4271abc2d352118d5643ca907c07d0051483635f85caa417194455852098d461bca903c633050548160b08140a407081c2d4520184320aea8ffd0db22d547f636185c6a3f7161435d8824a3f3) (ReplayFast.packedGroup 6 0x514236cc0232122083418a86d8a5bb04d400d80170046034c039817302e2461c78b822301ae50d2848c1350046178c11386e3230d16f61ff83fb1f1e16f47c4507789e640ee7c9855b1f211b663719092895312a41ed45bd8842008c01285a3041a0c543719090867b053401e8053003a107c20d8f8d1f124b94a018d7080a7014c7bf82411f2a08e47ac82331ede08b40118cbd19821b642de833c8db3014c7bf82331ede08b4011822700a63dfc11c8f5904823e54011822d0db2178c106473982e2501a36cc053062a424a366c4f10a39014e39c8e9f004a40ec7c586cd06360c5483b92dd1c8a1b641a392c71f12014c3718f8ea5bb41dc3668315045a008c65e8cc1021a0ce4a14869b21e73dbc2dec5bd044d014e278805700a64bc426f936ca0ef40ec11680231f2a41dc11a8f6f0d7e089a3dcc19f25f51b3681d822d00461b643668f95047608d47ac8f6f041a43cc11346cd8db240ec7c587391d3e015c1168023004a32f466086e31f1e13c43dc858f21e6089c7b7822f1eb24b1c7c483a90d9a391426f83c10f5e1edc10b83da8d9b1b3408547b98e723a7c1168023004a32f4660820d1eb208bc7b782270b5e16f40858e4528b20ea402b84f107b61ee439a87b125b91b6681d80230cfe1b6483bc22d1f2a08d47b782272156171281dc22d004641dc7ca823b1eb240ec35586ad041940ee116802320ee3e5411a8f6f044608ec7ac903b28be0824106936f0c72099c207943f055e028c00c545f845a008c83b8f95046a3dbc11386bf04763d6465e8cc128be0cba83bc7391d3e015c029822d002e008c0128cbd19821b3420a86d90dc651740858f8f1ede39141178f59258e3e2426f94630bc641dca0e831b25e21cec3f294610a39518e00e801b002e008c0128cbd19820fd48c4869b022a3b7a81dc6df207551762df8226a0770d9c1168017004633047ca823b046a3d647b7903b041208349b78227044618e4133945d287d51860128cbd198213aca2a85bb0d36517e08b8edea8bb0abc2279098a8b7088c7b752dd80ae014c97884df25b951667c4945788360f32a2ac41507e94dbe104936f04194ffe22f80a68e7308b49ff8f7f02ca1ce41b454538036005c20b9138a89f03c405353ff84723d641208f95197a3304116802304663dbc11385bd25fa1ab49ff506b8d9e1b6c97e4739a89e044c65e8cc10e723dbc11794531eb11ce60b294551f2a513c0838111045a32f466085bd0e7241aaa1ad4351bb95156a278113197a330411d82411eb23dfca29c6bf065d513e1168023289e3e5411a944aa89f32f4660944f0d5a4bf2a28c0cb1bb9513e08381110cfe1b341a1544d887611040538d708e73044c01192fd065e1ce2a25c2271edd51260c894479d3e51160878edea887137ca20c3c91f1150fe1d5840f079150f60708441013150ee1fe83d6a8731824255543780ee035405b543585ae3e1aa19ccbd1982063c0c892fb1bb950c60878144a85f01f407480a6a85b4ab41c99398a857093c83c487f910621fc0395429846608bc7bf83351eb1509e03f9062a84b04249fc52d580824b5200cc017003601ca00ac015003201ca84fd09f02590cde085812c865f0cdc197869aa8470ff423b84b89007208c40185b6a843107424584fb07e1427e84f810aa83f1b0435f83f4a83b0cbc106541b83264e9aa0cc3ab21de0fc4a0bc6550b8d5056199919e81030204041861ea82711ec0ca80b69b7f039406d8dbea58f106c963536184864d829ebc02d27ad5046016815908124f5aa07c3a90b620f62a06c1b52355502e03b84410135247648e89230a8224aaa04c0e920bd501e01980f100e5122624484930c3d0db612e836ca80b1adc1ae87ef218912761d683ce85a3125424e861e858b0b14168861ea8070fe403587af077e10ec053540189e204e2143c27d01350a0614085f5050d45fe20a85bf22fd4ffe2d08348a7fb01ac03483cd004e083292ac02f02a600f42069254a7f74db409353f982da04b29fbc49b07e14fd600f80c8a7e708bc0ef81f6a7e3095412685a8a7df126c8ca53ed810e0b14066504d81f641329f5c2c9044a007c06653e985560ac407980a68f9b165c3e68802813b037404e53e7826204b419a816d0dc94f9604290d6a6f34ef49bc53e38086016c9f0c2e906094f2e9e58cd8a7bf035c60953dd8cc232129edc4df27214f1e6108159190d4f169e28d13080634928aad3c722aa328a9ecc15d02aa30ba9ebd0a70e6e049a9eac0e900fa03229e7c6170d2e161c2c68683055e0aac9bd93cea7a733641cd8cbca7a3161c2c692a0a79f0d0c10653cd82c2041c09653cb984a0c7c64b53c988b2029a9e3c23b046a32429e2c40b080e342289ac1df22694f0e06e80e517f14f0622f83cea77f00b40188c28a77b006402d80a696a31a2c34a850d0c1a18542508c21190a320c643939f16a232329ddc3352701302601f803b18114e6603e80cc99af19849cc4ca5994a335c1188cb6994b08fc11a8ca4a7731d0c09c53b79a4219846694b5188ee13b45a853b582c64ece0d381daa763309c26f8cf8a75f05a4099514b8272452c28d53ad821204c29c0c5870b1a4e029d5c01d014d4ea62c98c80a74f053c09c53a5808200f462353a38d161a542c4858b0a26144424583f2817b02f425353a18b0e1634127820ca73f))) (q (q (ReplayFast.packedGroup 6 0xcfc7c680e5081613eca2281871d3e35c401e94330e0e44ec39e813909d60fc41fa84710caa19f411182b50176377406392fa8cfb461c36785c689f700447ca833f1f1a102c1598f17067a3e2c209851902e63914016805309f6511c0728f8b005a014c07f8025197e32ec01e8707214e4f5c39e8737024a1aa43658f9327ee3774a248139099e1af427a830b0cf91b2e07286ca89f7039427f84fb1d3e3e4c365c03d03261ac6853876103a90cfe2b68f90867b511c19e8f8d083a4b741598f17067a3e3400e8e450b760cfa1e0c18f078116ee0c38d711f22167e07a93c8878300740c994491f2637741dcc49101de032a19fc04100a600447ca840102e6391401690a70e6e03fc092831b06ba39d47bf433d8082014c0088f95080205cc722802d05663c5c07287070e7a4b543af94451d3e0cf40e69077105d0cf678b81d5032640ea18ecd71105e37740c792fa856715c47c841739c8a05340ac81571d3e3e3c7bf8cbd198241aa03cc16302de461a008c0791c8a009400886dd1f1e137c7c48f910836117c1e4401182e6004436f8e451eb23dfc19f831f129101e63688e45197a330403c814d02b20ee474f40799ae201e40088e4501fe006c00b8025024e0acc069805101ba038406a8f171f1a377420f87af00e63e3c0b183c11f16123c18e833c87833a7c39d87e50d990cf600e801b002e009424783f1019606ac09d42b39ae201e400880ff1c8a0f04029802527ae0fe4159843b067a1014a20433d9c8a00446b88079056610ec1e080ff00a64f5c1fc81270e661cf40128f8f28820fe40128cbd19820fec2018f8b1f1a13f43d792fd1e2e3a7c37187b285670f0407f81270e6e1c8465e8cc10132002c03b8edf1bba043c08b81151d3e1a6c15980ff00a64f5c1fc8127005a0094a0886d71f1a3e2c247831d8b760fca03cc3c1002205cc7ac8e45005a014c07f8025197e32ec65e8cc10dba3e3c0ac84df09c213747c48f9108360f341e4859f0876114c7c680e10812429c388871521661cdc38e87cb04fe09ec0928099063a01e476f8117022a1a6c358871b097a191425c401182e63d647228cbd1982004408f81230d961b646b88edf1f22043c08b81151d3e0acc19e803d005a014c0118025197a330426f94431f12114c1e68f8d0b1e167c07084090d361c443b293f321e51b6600e801b01e2029c36c8f8f09be3e2422f8f908db3108439c46cb804a32f46608f17030e3b7c6b88f91021e045c08a8e9f067a0acc2d0c4df2886117c7c440119c8a0074a228e9f00223c5c0c38edf1ae23e4408b81150b423e3c2de86cb081210147c68f8908a64a8a365c14d007a00b402987168b7b034c07292b908b23e322d0ccbd19821b2a094c4eb274d004672285a1288a3a7c0b98f59197a330476f8117022a004400c812905671b2c7c7412981f23e34069814d007a00b402980ff0812429c39b8129063e1b7c7bf40119c8a05cc2d094451d3e16f46b88f91029a00f47ac802d00a603fc011817102de3e3c7bf831f02521cdc3b482b303e649ec0088f6f0dae51747c546d787fe4db2159c0530126429c20485751f190aa6154860b056516f60a68f5900a603fc00e801b0046501c078905f02de418c13c8f7f04ce0c7c09487370ed249eca2d45a1a88e0cf62108f8f02b2106c7c484151f160ea420f8f8d07f201ac07f801d09e20cf43db873d287650042388479212105ce0b994468783008c020803f1f1651747b743b98dae3e3a0b9ce4501fe005c012813507823e2c20a85bd1f12168420284031f1e3e34a108f930f5e3c5c3ae907902e60ee46ee848f25920fca1dcc14d080a3e3c00b80ff004a100c7c694211f2610543d78f170eba41e4a01873f09fa00740118cbd19820ee46b890830db2121c246861f1dbe0a4408b8115041248a410546d9802e41e420a80250db10ee603b83b88ebb064c2018f8d00a2053407780f51bba35c40c3807707721d740ea43b9830e014438e873501320ee496f47af82e203e400c45a187823e2c2de8f89082a39140a6803d005a014c00d80230b421ebc03380d30e0e1c5439e871f0dc61ecc78b940701f203ac6b88f8d1bba502c13c820904160c5484b47af829a00f40168053002e009483c94030e861ebc853540382e23c5c0b987b3882a04d407f80250f663e4c27d83f5259316fc8c347b3826a506c2758507230d1ebe0b88f17082a039406b8f8d1bba123c36cc52707e116861e08f8b0b7a3e2472280231f1e1b642d082090f5e16742c784df082a053401e802d00a600740128cbd19821ecc1e187b10fba1c449648291014e423c275851ca59335c415780e101aa099c7c692c91bb91ece00e843b014e35c42208f910ae63e323d7c4df029a00f4016805301a61c5a2d0c6d90b42163c72283c11f1616f47c484df029a00f40168053003a005c18d8315040e4bc41a187370f66429c1e180d3087641e4054816f1ae2037478b46d987823e2c2de8f891c8a053401e802d00a6008c106831b062a4bc439b90a72126005c069907900460d9c10645bd804a4b1a1e0ce45004a16f436c8f8f01624b1c7c440b189e2053401e802d00a603fc00e80230752137c9b692f1063608342c783c10f5e1ec43db873d01621c429b6c4f1007a014c07f801d0e661cdc3db873d214e02c61eb940101a611c40589091831e) (ReplayFast.packedGroup 6 0x1176075919487bb204c81b875710950f06078833f80fe417a19ec0a104da023a121ce0d201211e480140bb8c76417c2374011a88e32f46608011029a05440a98e451efe02ec7c7401180223e3c36380111f1e090c76f42b3a7361772121ccbd19821b4c029412787e2505c1fa4053822e4b12008c12709d60044038802509e213bc7c58f9307e212641fa8053048e0954a0f85c6835701dc15940539efe049c2778f9309e23e2c012801100e213ac1f8848b1f1a1024029803d03563b7c0848e45005a429c39b8115022e0fd409a8cbd1982461c12185c31eb21a6c18f92f104c63e220fbc0d51ae1049e0fb81270afe3c5a159c0d5013107de7c681f7029a05440a98e451efe3e3c6608cbd017507de0fb82b31c890a46148861e83ef00b401e801100a6009419e8769067e0c748538f8908163e54124824f04aa3dbc7ac8f7f03be0c7c0fb858f28ad0cfe06d8ddd01c235c40938f17067e06a47c3433f997a330497d433d8e8620bc0c781271e2e00440b9c06d00d2076a093c03d026a0044034805301fe0074012814f1dbe045c08a81091c8a00b40938f8d01ca05cc85387070e861edc417941b031e51247c98f871bba503416b80cb27de3dbc8c384711f16095419e83dc824f3b7c0848e45029e03fc00e83c10b764e9c39f873d0e6a1d6c093833f08ba3e2219fc4df067e3e3a22ec01100e200941e484571ae203740ea4453a596029a19ec5b11f290c760188403214d004600882b382123b7a00bc01b002e05b420e807282e70fe420583fd1f2a3e2c65e8cc1080610247c48f8f255e13f434d40bb8d9e1b6c08540b18aee3e42008d445002101e6208848f07e100460088f9505663e3c20681731c8a014c07f80251d3e00f405880791f12137c9eb80bb09d613bc2788f931f1606ae19e84111f1a039407080db1e2e35c46ee849b03564ab205dc40d27f501e60588e9f007a00447ca82b31f1e10340b98e45005a014c07f80bb00f23c5c18e81270d961ccc7c6873d078220ba18ec40d08a602ec01e831c88a702ec01e802d00a6105c7c680e505a50c767c8840d005a014c01285a11ae20374169d0a70fc2147a05dc03d005a014c07f802509d613bc2788f931f16103c1f8833d08e2122c38a93d71f1a1f2ca21843b097101e600e80791ae203c422e407980f23e2c20780b11d3e00f40088f9505663e3c20681731c8a00b402980ff004a0b4c7bf816f0032034c075871127ae377438e80ba85a73e2c207840d005a014c07f8025197e32ec9fd84e109ba510c1e6858f05a63e342298f9085a700f407087130fea17742f0834b069a0d3c320880280f339140088f9502e60acc7c78e9f007a02c4169840d005a014c01185bd063a35c403c8ddd0d9a3e3423c80db07ba1efc02c46cd803a147203cc02300223e542de80b105663e3c20681731c8a03fc366918700f23e1c1b481a906364ab409284710e661edc1ee46cd80220f4c01190ab044e19f635f85c4863b008c0088f950b7a02c474f82b31f1e05cc722867d04460c7406a9434863b00f4169840d005a014c00e87070f6e1cf41ee882f1f2211c40c7831d28a119f60588e9f007a00447ca82b31f1e10340b98e45005a014c07f918700f2514c1b48f8d063603848c745bd8b5e16c4a25431d832e15847c942d3881a00b402980ff004a01ac06980f101d64b549eb8d711bba1c7c05dd44300ee10ec04c40b19d3e00f40088f9505663e3c20681731c8a00b4029802301763e2c278831d1e2e02c47c482d301a603c407580f925aa1c1c6b88ddd1f1a1cac3db847925620f7415a85b128b502c61598f8f00223e5420681731c8a00b41d480b126da3d64978831b063e3dfc0b7836885a70b4c7c685751f21147622b80a685a700447ca82b31f1e05cc722801d0b7a0b4c6b8845da7fe3e42169c0111f2a0acc7c7806f007a10340b98e45005a014c0118025197a330407090a71f221f8428e8079288642ac1118f87089a1174169861e8b7b00f42068053003a3e449ff8d7125ca1cf441783c3831e076a18ecf951f1e103400e81870b7616f46b88f91084601ac9ff40bb9d3e00447ca82b31f1e10340b98e4500a6007405d806b0822103c7c68f8909be513418e84ef1f260f0c072867d1e2d0f0e1598f8f1c8a137c01e80111f2a10340b9802d00a6008c85387110e6e1ec497883c30636163c2c9820d1eb10c7601e802d197a330428d92490fb6038406d873d06391b2e07292488cfb32f466080e101b635c46ee81ab25f502ee74f803d00223e541598f8f081a05cc722802d00a6007400d8017004602ec27585bd1e2e1b347c992850d86089c3658743214e034c33e46cb82e63914365882e8b7b00b40298025030e3b7c6b88f910b7a168492444fb82721d1c3f2851e81773a7c01284fb01761b2c7c993f71bba512478b86cd8ac23e42365c18f0036005c0c981971e2e3b7c6ee8f8701d646ac16b867d80f201ca27dc025007a00447ca82b31f1e10340b98e45005a014c3a18747214e1f9419e8f9309de103428f433d87e2122c9fb8f8d01b6377205dc02507ea0fc42388e9f007a00447ca82b31f1e10340b98e45005a014c07f8023027213bc7c9848b27ee3e346ee80db0e0e44ec05d8edf056a088c83e8f86856705cc0088f951c8a00b402980ff0046009465e8cc105663c5c19e8f8b0826)) (q (ReplayFast.packedGroup 6 0xbcc2c386ef1366459c9b88a1f2802073479383a1059e1e948738eeb1e5d4dc64d98393206a4eb457881231ca9459e4d9830104e240543778387070a1a3c1888393213e2bc450f94010246459a090ca6b05e6048450f80b1936607340588f16824329ac17986ab122a24642c78f8700220e4c55d941902421ea4578839d06224c641ad86db06864f348c350e38042438a81ac39326e11de61c8831113662f6c53582f30ef2287c0e683a10f521e948738a1f14d62f6c3779419157609c481a8377283a500479e855f1e7e2f2c77585430cb22de2a0fc12d22e5507678c85771f3940d613886ef07123b9c16794011daa3bae2c38bcb0a6e134431b8533084a187a773cee90aee3b2a3bcc39117b629ac1798915123226cc357903506022aeca0c87a90fda0e741d0835b06be0d840e9877906ee2f2c2688f9d0a6615bc2b9842b085a3e6c7cc84091cff01643e784b88ef326cc0e98a6b04b60bcc48a89191dd2157c2b785730ef24f3c0c38ee51dd63b9c70e840905a613bc9e68e7e8ef3191c3b9877922ae207c40d90df043217345ec941b8d7e1b9281acbdb06221abc2c3839326b22de45e58645206950663c087770c52096c40d828304322f640f685a98d56178c90885a90b56103c1d586370791504e035806f03b54fce2e681ed0b511e2e3c587a4a7c74fcc9f18a688567102c159412184b6191c354862905e60d74185839d0f521e9c3bb87810fa61e349e782830576199c332832501c208ec10c840b02420acaa08c04907da00a2a07c0f5067d502e12590d0a813173c5ec45c58d7e171436b540385c20b7c32c9194a80340549fdc0f703b54fde1298306a7e70bcc1768ab89f7f023403f846a9f7b3efc72884df1f794fbe2688532a7db011402181c6a7d703ec1835237a46e2bba9f1c2f1144d450e7a391430a2d4f3e3148284a6d31bac2688822901b10b440650d181da0c1a81ac4d114d62f6c48d89170d56161c18889b3279205dc0bc935916f210b429987ed0f821f4c86890df169e17340ffc6370b4e4afc0ff9034a6b34f240bb82710dde155486080c7209a4054122830701f603dc0e39369094541ce2d6935904113e9e7d38e4909be3e8241ac54b10691c3e32c870e8b8b09c49e483930cae4c7c0bb81790b8a088483953c984e20e4c1c446ff8a8a1bfa9cdc545209d1fa68af84d30a7a1fa29ccc0232539203686f880d10294a761889379021240fc94e8342a6f30c4498c820b00da09340968342a63f195c170931f0b8d4dc613890a0a177193417890ba8287041c0a1536d8d6e405c82390c50bf640929b5c62b0d3e165a2f0c6470bc14cde138831104424cb60fd81eaa0af132482b532584d60aaa986c02325d542ee10c90bb2591494635685890d7e172c92886d6a617190c1799404a5e309848a99168a5bf1bcc41990470d6e40942fd93388a6b151482786ff0bf617e43398534a22b0bc488a52a18c764d5c95082ae8047007c011817ca5bb0bbc12d932d05091f3631185cf0f9a4b262e7916aa26f175c89b52c58d564c3294fc589253d410e2ab9042a4331bbc90c50278dd2409a81dc6252075486e31b921aa56b017c9f152b18c0e4f3a94cc15d253109de3778276a31701248c54f898d6e3e223adc4090eb51d6620687588e7f0ffc39f46cd8c4a1b322f0c6250bc112662a58498a55f05649b8413b80ca04ea902c10724094a8e3279324878f18dc1e352918c8643fa36cc0450db10a1e06f8286a51f036ca09527b880e503a93cc40f2831499e0a99400a45300cc9bc521381da4faa8eec0d525690efe1ff83be8f7f08e4933429781e60a5a2d2c4150f7d123620a848c886b105c2d2433d886a0cf28e8c0e9285946ee126941ca3230924a2e518f845e49ea097c16b025d419e3259066a2fb03549585139849649e2879c0db252142ce073928e906f1acc41b482f829a20ba416c6b3105920ae122882a901700d440547f784a21fda854c07d281142960b492bca12f103c9b5509581d24e62848c4192739420e35791dca0fb10448be41e383c642a283bc40f214941ae01b9094a09b196406382e8a04f161481390f88e270bc48ae92ce862b0c54389503ba37643fa815c1871c9540260ac93faa00707341cf4f8b8a8214c27c4d33720493dfe2f785f525510a5e1258297060d0ce60b5813306720cda7acc40901ce1c1a73ac0f50159383632c91aa99831b0c2e44cbf807a054c38a4cbb8412484c1054a0583be07d2401c0ed019a4fb48c847f58aae143a3dfc5bf07e51ece07784910f5f06dc8ca47698c12129a3b0c5250a1d1d7632c84a48eb711ec25c47598482057c38a473f89da147a39dc0f3067d1ce606a807708f6504c81584b888b303d422c92b88e67181430982aa8e4703bc066472184a6413238dc08d0116187a246c5b9091a0fca28ec0f50a391c4e18980288b4b11542d283ca8db7078c39146d982c644e236bc6ef23a11b3e21384428d9b0bcc8cb86cba19a199a2f0c2f10cc91776904830b23e5170e2c585890d2a1a2c28685bd88220fca2ddc549140a27b429d8a0a8a9315245b28543174915262a4853f16d90b9e0b481da85bf0b9c30982de8b43191c15e44fd908a1e5c8f54499a06e1d64426904e817702ec23243dd8a960f72233c46708d618dc9b54263a1ae098c1d5869b062e00a2245c6232615) (ReplayFast.packedGroup 6 0x1e043e9881b1c96437a731c6b9104939363c087d305761994725c21323ed38be1898e2e9c6f134421685329c5f09a4996444f8862113a233c46f081e119a21fc43f0ccd06160108184968b189c3118b449c4710c42354185804a0612357c6af2441386e78e8de503223a8a6b2c1cd074130d685481c4922f025431a82848fcf396c6c381871e5d1f366e08e8d032e3cc23c5cdc91d26065c7a847898f123ad40ca8daa8f13064c0c88df28ef705ac95e474b84d60c441c583868bb70e2c8e5454989a2150c8a044618c8a1f9a227c4bf094d0cbe35781fe83474f340e3410d889e118430f40b181622f6c08681a30ae615dc48d89170bb61d2c356832f02124af498c806f040e07ec5e986a50a6e18ec872854921c605f41e6807f08d1152631186ad263207b481a8abb05e2191c3e68bd90d7e4f9c2e69310865f472c3568311136615cc2bb856f0abe246c48b86ef207e0d0c10381fb0d921b7c1b38bd30d4a14dc1978a1f073207342a4801d021e014c94294431879152631d826b028243940be807f010a0abc23482cf212e422425387610a923232197c1ed1236245c377903502ee05e455d86db21ae00a43e6832f076217245ec474b93662bc49d686a9024638b40e68a1f26e21e2a2edc9b304d60e1c1c2868706220c645788131179614dc091878906ba134431d8a1f1c960e4c36f877b1575068e3a5810d01622f6c48d89170bb61ab40d18109257a4c64037820703f630d431d90e51aca40d4871817d079a01fc2364d6597b62aec92982f11f2130d65e98b4f07a20ef47e341a38bb6472c35683111236245c13586ef207e0d0c0f6820704021b24370836717a6188c5e581a3169e18ec82b8fbf186a068483f839905fa4c2261ac9b30b0206e450f817d039a322402941a38d4a0ef40d1881f89a216622edc9b315e24eb42ed474b821a02c4135838706220c6457889b30262176e0918e5a821b02c45ed891512320e2c57889b30d52048c2ed855f0ade15dc2b9810d06ee4eb47338e611cc638bc20481d103a62f2c29b84d1087618ec3a583630e2a0b4c3e5853b09711d2e72686df1cd219841ce8e470f4e0a543da8e37257e13a42c98bd2821b176c2bb856f0abe02c44d9838b15e2048c3548bdb17961d2c40f8a1f039a1e2476b904b026214fc0868bb718631b04288481fa7921e2e55d82f106ba0c2c1ce878b06491e260e68e1a8ef71aa41788647073a1ea43d387d30f6a1e34274832b076e169c5e986230b2619923a5c38b06ea0c640988e228bb702c44d9838b15e2048c2ed8377275a39922edc0b113660e2c57881230d52176c3a5939506ba3bba2edc9b315e2048c2ed474b93662f6c48a89190dde30cc6188c3506ba0c2c72883250d921b5436f86e10f121e3434d8e7b1cee1e9c266840d073a0e7c38c82f705ea074435e82d28e1b494c9fd45db86ea0c640988e648b3310ac29943ad8102029a090d3e900fe0ac2058c121075a176c57883110d5a02c4138942083474ca42cc40b18bb62bc435683ad034615cc2bb856f0abe29ac5ed82f302420c0455d8915123226cc0588a1f1f263c5c7c380111f1e3e340e881d326324de4204906b25d63dbc0d882151d3e13bc16945db94d62f6c179812128522f4a1d6c1a30ae615dc2b7855f14d62f6c179812117a6188c352891512320e4435689b3075a0c0480a870d06ee1cec3bd8a1f039a0e8479a8f3f1e7635943d487a501261ffc3a58189023e137c5e585950a7e176c169477b979614dc268877b16f22036218870e8ef70bcc322842d0a661fb43f887d30f564cd486f839d17b217341ad941a8e1b09c44d986ad06220bcc31186ef27920e2450f82cf058e07341d087a90ffe1f4c99a8bd90b121afc2e3909f0b9a1b7c91d8344875b04845e98bdb03460e444d983110ae615bc2af8a6b05e6245448c83ad15761c341bb941d1f3e3e6c7cc81d1039a074c2048a1f21822de45e58645085a14ec26882d30a66176c9a187ec8e1b50ec4d943ad94d6096c0908bd317b6068c1c889b30d5a15dc2b7855f05e642ec5ec85890d7e1b5c1d6877b06ee50747cd8f97039a137c3868a1f1c8e16849e680af038d1dee0908bdb14d6068c2b78bd307221ab412d90bb17b2162435f86d7075a26cc2b985770abe0bcc31185830a6e3b8c386881b0b42084c057877b03823b9a3bdcbcb203e1ab42c486bf0dae0c4453586ef02261dec92884db028a4bbc03392748ef7162412d864726ce330425185cd101a2de2386c25b0c8e0bcc311877d0e1a1dd440f82830b26437a1d6c6bf05e6425c1d694570b921b94109835b0ef6206a0d1c12117a629ac5ed81a3285a2bc43569433060240d418882712731510e09b8bb6a86729ac1798f90834704845ed8bd314d650b457883112866405418089b30d5a510c1bb873b0346287ca0081cd1e79068e4d9891b122e05dc0bc812d21ae45cc9ac81a30afe067c5bc8fe51fc211ec6fd544382422f4c5ed8a6b285a2bc41889433060226cc9e48a1f280251060e68ed4a86b03cc056543394d60bcca1a9432a8774f24773ca1f039a3b9aa1ac3771f3950ce53582f31dd150b617994298d4a07c4a1446118c0a1844232542986ba4a6c3c5839ca84340d49ccd399070d50663238664a2cf178c775c6bf0b8d1de66f88f2f03223aca090c77917b60484180827114d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2aac44082f11aca1d2c2ed81b9141506660cc8b1b101a12dc0cc80b10d421894379883f0f5620ec3e988f111da296c5a182f323e20e8444186ad0622267c0e68a0b10362aac1c293c916da05dc0bc864521ae437c2e681ff177e4cd42e28bc490370bcc3e987810eee189432385e125b6206c12d86670b9a2f141098285240e12b435f8e4b0b9202440f692ef0c0a4afc84b480d9196066405886a10c4a1bcc41f87ab107a1d3c41c878d0f92267c440839d06b62032465c19901621a8431286f3107e1eac41e874f10721e3446587c98d42267c44086ad06220e2c81a87c891970bc40cc8aaa896f066425b80b10d421894379883f0f56232c4e3818b074128f632c84a693af3e741bb8f90831710ec4cf853714b6062c0e68095286a282c1c98d8e938f0bcc52d48cba7c60c040c5c43b133e14dc0c58a5a91070d7457244b78162066425b86250d421bcc4cf883d0e9e20fc3d5888310721e3444048838d5a0c441c59035133e1f263e481cd14151f261cf923d031112de0cc8aab01621a8431286f3107e1eac41c878d10761f4c3e082f10c8e17841ce83a10cce0d6c12084b7096a1f244068881a4b62b92406c6ad06220e2c3a5834106861b6c95e93cd24a6461a3e4c15b10c2442c1ae818f12a60e642ed442f82b60bcc3e987770c020a14217932e8ea7102c25c442f81ba08e48a34201a76233fa0ccc42f01621a8431286f3107e1eac4199109283a066457c89651502080451b82f3074207344eb83851c6e2c12100c0b103321a8431286f310721e344b2925b157a10bc540941d15f21344419910904ce18ec79a82008e3310141694385897e2032100c4d10a6638dc2128b050cb212fc250844f0e1e425c94b817f08d24c746318c6125d90666a0e842f016208040cc434f84e20e4c1c241998d42189437988390f6a1344194883f0f5620cc884883b0fa614cc71b84250bf217f43e48199073a0e84332866702b6074c0e6840b048212b425c87cb0e2a2294440870f119506663a986e705d60bcc9f18a3d148a1964860844f138602bc0e6900303320d2c1a787188f93180441f87ab10761f4c3bb862510c624dc17991f1050a0e840ad835f01ba451a100c6ef283a10bc05886a10c4a1bcc41c883322121b9c135820109a21e3471b925b12de25fc185863b210e47ec4d642018d4218943798833221209e441c87b509a20ca441f87ab107a1d3c41d87d3100e1ffc2998e37084a17e444186ad06220e2c3a58201073a0e84332866706b6056c205824101ca0d0c25c811b0f961f244318714910709ac3778ac114f62b3431d8659097e421c85e84a115d62b9c1e985cf07bf1aec2d9420185d609ac37786ad06220e2c2ed911326265084a148a850c760abc15580910142028c0f681fb0402063408d834306ce0f7c81a888313da284c82b92f926d6198467843df914e271c546940d20ae01cc0bb84a307be00a2542ca85206a2782a14d003247a49f2a10c2eb128625bc4bf89a70c764be425f82ab19e207b4330936aa83b50740584f358c721aac3da86a10dce480c10386df0bc63cd4590830923f510be05886a10c4a1bcc41c87b5107e1eac419910910761f4c3c082f10c8e1784333842f283b1a84312941b8de64e66419928fa212207a3e3c15b0d6110be20584d1065248942998e370c0210bc15e82bb01b608d425c93990f8e44ec94783a302be055c27253e7807e00ec15f510b83aa218c885539989a214cc71b860109720af43e5803b0e294de6343868f0dc9414682891968ca7194c30147998d7a1e629b8d047221213448fb532da08e442480e5107808e01242e54e4780e208920d1c25b220e0af40e58187015e068c723532187a616da222c42b0889451e17986010bf210bc9e790df0cce02642059146a5b7086440d47c989a2207c2998e37031206342fc842f0736074c04d86670f9212e293ec1cd031148861788d64a3e3465c8829320896f12dc06e86670bf21112224c031005611227dfc39b1e791d3631b85a6865300b401884e8831702547df40b1979602c459389b3122a24645ed92db09a2062c53582f306522aec3a6915a831726cc0588b2709a2245448c8bdb25b6062c1948abb265a1d36268879d208e1c2c3d18e370a6614bc5bc84250a7212fc3878d65143d0ca6130864722c248843ce877d0f4a205c38582bb24fa0e741d085330a5e08cc06b81d10be610bc3338665251e102c8f8418b97b64b6c31d89b301622c9c17582f11576099c0c58af1071a1aa41868123055e0aac04881ed031a0ca43c6874c83172f6c1788abb04ce0bac96d863b13661344356932d0f3a411c385874f0f4638dc299852f16f2109429c84bf0cb212843878a1f039a14fc0c5839f176e02441ad85250d820fa4156846926874b1c372532d816247ac5934e638b0a398a994c10b02611e3e3ea878ea62309cc1378028a61312bc36752db81622c9c5a78bcb24eb207c928c7f1108247aa32ec3bd0d4a160c21586270ffe1f04301911f0cba110a8eed1dd050948ee26f8f4e9f7f3efc6bc45278a4e05d2910d0e70f2e47de29991cb8c024092746c6451d1940fe03f81829f7f02ac03f8ee89f2f00740964f6f8342076a79ad2db068a0edc08d84e89dcf0e6c7994ee38cb21282751c05303053a3625786629cd315e42bf8f4e9ccf44242994e4b8c8e) (ReplayFast.packedGroup 6 0x405c88049efa90a27c429e89eea90b15142a58b7aa37f44248df5421a8422cc2317c62f2205520e7c88df1056e3de2922c17f257209ac157427b8c0209ea810d0210e164912a40c6b5230d125630e849505d1194e1308652a8ff13441de84e88fb3155425147018a821c0233ad3390cea1f62869c623077a434c8dd51c78d6a471aa3ec643209d51ee17785a0a613173c83350d3a1a64c228b0c833208e45820b0c161232d51e640385b2a8ef0f4c1099212a8eb432c862427b84f6111aa39c643273551c6321854b0d6a1beaa37c4a128db104c1fa546b8d821b92a34c0f7060d4c6e32182f32635519e2b58f0488c30bcc2305465818e1c3c82484c307e9518e18586a910452c8617883a0963f413c37c8844963b2c745908b1ea8c30bc412d93ce9643189458f8b1d1642517e9379290a8bb1c2437b545b87c6128aa2cc35d0e25514e8228812a26b08bc89a545180ee02d2a27c29b0e7551360a381410d824bf2a25c0f3060d4dae18886ef04e240d41c3871b02f9475e13891d6a283134c29d91408ffb4dac3fe91688007452c0019248a0a341448ad53d78856180a734c5731cd11d6e06d875a8277017409d52238d4a488a909c6b3242546ee3509184a23f1a9488f4b458c4a2d120f2c1e52375177635185dc84c70124131482582aa4f5a2ffc7eb0fe2209442085ff06e551160379444a893079c1155447818e4122a22c0670995232e2a888caa4d3040493444618c4e1182a21c7fd0de550ee1348222a8670eac1e552358f2e439c91a542d8c86198a8a5c153229512ce259848086b300fc01e8358a46b48d4296533b8dda09743148602a0630e540e24535a6761504885437186e240c429a54298a962e8a8dec841109a1e7438584d30a7a46f2a10c4af16ad507e30e82e2a83b1924983541b8c9e2b2299dc64f0a821bea949c26705c5171e36186570b8d0a2614482990c3d485e2a89216878b18dc87283c50051454e135933a878b0f1423246cfa2a61bd22fbc4d10be105261db86ce822304440a445f1a52617c42fb9338a4c706dc93154198c4a1bca84dc25121354ec6188834702124c628f9c58323e645a20dfc045008606fa92fd25f10713e2612e8f88a6e34bf40a445c584de17129acc165028940ee321903aa693092411452938dce208c412884510724a4a13fc27b04fe180a998c651263f20a4822915ea627190c8af531180fe513a954c65104c24aa2983c36f2189194e2168652a5a7184c1575293a5261bca92dd017208e4cc2909c6490b6d47668ec93eea403188c30151e5848a484a3b9c36d0ee546ce12d82ed2401058688291e4828705840a14f1987de1b0c32a91b29d433c6475081911bbd02ce17680b2a47b1514919852ea40f08642db51f18a8245928e7cf7f25bd220637687971101471e29e91b4a30f194486251478c86189499c46ff8a8a41cc37f510ba08a4502839d045244940de0e381c3010a033279ec651239e431279ac63326713b962a291b485ff091417f4e378a22143c349869509b2135c0248e369d4701ac96948ed91da0e22440c881104538de988861e9acb37ec75c81911e792a362188468950b1c6c75147918f221e8a505c3f30a1d275e1789418883310641e849c785e2191c3334917807200dc2d6491380b600a2487c5850c9610b430148f187363bb23ccc25b05da245a1efc30f0d421e620c5c40d05a502c605886a103160f7c57786f510721e3447848cb897e16021efc18b034702c45e486a103462c9437a93711065068e058818b11962d345e486a113621bd4419910906221ab4487891307be28740d183932792176c0bb81791c6e435c9ac8b7683471a844d886f5107e1eac419910910721ed441d88070f021ddc18884d1121a244455c89c714d24f8c18086332222096c903839d050a07b41ad835f030e14cc2978e37068213942fc853916ee4a640d184bf06ee3b924e3c6ef09a2243c489826b0bb61d2c1c5863b02ee06d40dc85331c6e4c642fc8b7703f612fc94f84a317ae0f4c10c86bb0b6d0f7e35086f5107e1eac41e874f1066442441d880706221ab42688549039a400ca1485330a5e2ddc1d0835b071610942fc85390a7e12fc9f18bb50cb2149436091c709421b945eb83d30b9a0f7a478d25b136123b613583909197062c0588bc90d4218c4a0d43858aaa0e12441c6a10dce133c73148818bfe19e41b94799899e1e620c5c0b10d4218940c588638de62186419881ba08e47aa406c80d0abe15ac797480d9e6215dc7ec45c584424c7a0ffc57308d906663559072831702c431286a10332062c3798833221207fc58d44b7839a40da217c685260d062e2e2818b033215ac2af80b10a7210bc35086250de620fc3d588390f1a20ec25b8b4314b62204179881b06220e8455581cd14164f241c989d702ee405439d941e885f1a8431286f3107e1eac41991091076267c49b886310c2408417991f1085e0e823e4c40b0e2917160cc80b10c4a1a843798839107a20fc3c6874f0f5612dc4cf86a111021f243a593490bb512de35086250de620cc88481ff8a7248920c5c199016207fc29c86a10c4a1bcc4199109217220fc3d5883b0fa6296c4cf82f3096e0e840c58aaa896f0bc46b28461141615545b641ff833202c429c86a10c4a1bcc4199109217220fc3d5883d0e9e20e43c687c9133e)) (q (ReplayFast.packedGroup 6 0x42362c4858d198b09141134907920e011c6624ce995e245a45734cc58c1a185c1c99127120d303e1758aaf157645741ae8a7b07160c024d6c591071a164443194b3042e1a5c34183450a562af49bb92bd279a26b2431c2170c1a185c43194ad181e33141cb8ce905c606d40d494ca99d3085c3458683157a33a4828c57d0dc914ae10b852a998b164443194ad181e0ddc10b8cc4920f1a5c4834ceba1221b92459c4c11165336607582e6998b31b42bb94ca996f185c306917b0d2a1a5c2c4858d0b16417419d82e305c20e5c06081bb036a49fa651c0350b1a162c04281090051316e1bb838c988718943158bd0981f183430b82e1157a3412431c8a710c6289c55d8587155e162455a916910761f4c99a8ab890c7218c4538591042e0e2c53d835d19b60ddc62d4863914e2aec2c38aaf0c561a7c4318a8095d752e49fb4abd8b121634482c249044d16464538ceb042e33642c8835d042e241453d839313a2254c0e68cf50aee31f2482c6970c2e0e1c66c8aeb0b121a0c26083410686534c82e89048b2316446208397036231722c8cc0f042e336430b86970b0e181c2c4858d0d060d34654822720ba09248468341192e33dc5178ae715e22af42c89050981f085c1ae8cd895d701140238cb6935b315c61d834d18b524169028cb6914f16242c682b50456229c1ca8cab04322f642c4858d056a08ac45383951956161c10c8bcd25e2328a453c2170b12229c4d6821915d624124d6c5890b1a0ad411588a718ad241660782b50601229e2c4858d056a08ac4538cab06ee32a2453cc0f056a085c2c488a704322414a698399143226b466d81cd069a31fc621816327f5303e15a82170b1244a44538219120a4e3ca698399295633149a982b7181d4e3e62c85890432085c1768a6515d71d2c575835d18b544a62c4858d056a08ac6558ca906ee16242c682b50456315a65bcc41069a32a2651cb1d04322a0210bd0dd0dbe4e3c8aa82170d161a542c39091273a425c1fc8417295a32dc6518d2d1a3a349401f802f29c244a42868d3309da11dc5b251298ad6323c0ae80e5214e02c489454e18c1a1854250855f1a61537e037807106d15376a6e8c82a5174a2c206840b1a3d4a2e9458d2ca72f161c2c59396a9bb31dc2d88c8ea71f085c9ce82170dbe02c4a6e94df0abe4e3c69854df881e105c306861509424e3c5ac8d1d08ee34caa6ec217082e4e041988cf0a9b702c45c954d9880e103468550dd8b1216349b24907a9a64f22453c9070432229a290c25127d5085ea56821685ef4e7c6104217a9aa1b7c2c385891a2602c45c988dd172e188c32086bb19ee535c61c8b9d0dc245a4696883b080a056440387d30a42437433186650fc2085c17b831ca9af0ccc9ca54d581622e6aa69c17702f2435a8d2c5870b12107c8d254d198a6533e0c38c1e92272f9463c827d18e9018e2c6858b00c6244aa66c2b718ed532e62c8c5b0736314aa64c0b11495531e61d8c050322314aa62c0b11739324e11c823d192552562169494a987115c1e554c18b12162c27f83f4a813058c0ed515da2ba45a29d4d3a918e94e4ea048bd299cb30cc9c98ce4a97f1ae42da54bd8186129aa21d4430b2952ee320864516e5338e85482e298f70924382484f992a338c63d8ce1005e057420485210fc2429c020803f109e337c653824920f152e62c38589296f01ac03485eca91316242c59488a96b09141834ce999d2323a295c68b0c1a185434b86910b121a0c37294b50a5615e42b1918b094202c49c78d33170a2d6429d8b8ea96b1a2c34185250dc94f4e9e98c7ca967161c2c682950496082a9dbd3b71a614f7664793dd18f152c664f85931a1952be30a85870c0e162c20b846b88d60f3a9f2c10f27c952b6058938ea957336c662839b18fd48de91b8b9aa24b107489254a98c4a43aaa52c5250aa61604a5280ef038d23b63ba877c870723b41c147698c0a1da2a53c6390bc64afaa52c5530a4a16043b081c7091e40da92fd25f0de550e63029438a947403470784792009528625f84a2a85700dca15460384b618cc32886e90856209c41d88330c06405c33891868f2b096c3ca48fd8d6e456245fc63324de461a28ac8d50d4222fc28a88fca93f1a8479e51438d1e450a98ec63b263952768b386390bc61b6c95f549b858a42ba84ec411213a132c243861ea4fb3f1c72d84df1fa54966091927c857f10ac29842b9857e17ec15c50278ca21bf231ac64904ba18d481352358d5249628a8c42d228245442424d83830e360a8dec53d09a646f491a8373108a17ec37d4a3d886228f241bd0f921b620daa4cc6692189525e20883f4a16f1ae485b51cb8872030c255452d8a7a1ad4269852d237a472aa4ac5430a6148062c19200a90b03b418244458c621112953d48510651bf637e94950cde4a9aa4ad0c50cd21bf2a3bd44728ee41328e6c62d2399524e35686db0446091c1a05491849e082a756c31704ea0e226f6cded1e4e064475650b78c9642da968c4d30a7a1ad48164f8b885a3e2a8ccc1cd25a11abe1c5874b06221abc3bd9198a39f01fc014467b8cf619cc33691cea91f070c04281c689831ab401b8035068902f626080bc868f1ab41a08339068d4186135838b20c1523601f9134a91719ec2965489882a0fca317c5830c5d521e07682c905fd11760cf845ca90b) (ReplayFast.packedGroup 6 0x162c3418be529a2424463e94d728ae1b925fac06f27392d7e83b90ef0aa2129a462c065116715dc63648518b1211c483b856b006908562c3858b082e530a032c0af000e183430a8589042a0194459807f0a3a129c83b80350d1622cc04b86950b12001c3068615015e01fc28e84a720ee145c42888c50b12001c83b90910b2926b66978d1909e63132462c60d0c2a02bc2538d2f189a065c4f281a11a0122ce0038577295e4e7201ac0351a4611e468d45d38d3e18aca214595a6fa165427684ef188d165668b84f31895019610a8065007602bc003868b0c1a185434a85870b123234610802d109e129c642907701b611ec641908b2122321c286815909da2d745af8b630c561a7c8b4883b0ffe16542e785d3097521462c3858b00fe117c8f393fe812f01140878096909f4e5c64442158ad608523b6c5870b12451227dc5870b16515a10ac55f19110196003805582124e74037812c806b11ec23f8d14800f001c686400d82a613ea003c00d000e30a463294251a1600d42048054806b00d402ac5731a1100d60038c2918ca5094032855f0eda001c614820f1822344423d80550c1a12b430a84a71a16042401a80d70d161a542c4858b026a14441fb88c51a0e1cfc01d85890b1a1f6c3f0913b0e7a429c09c822d0012089c05a821519591cde204851e80cb001c0328c288dc7010c907441387ee108a083c10721ad083e0218ca2828716242c5949680cb053c3b640359a22001c61480350c1a18542c4858b09d633842768c451a0e01140a183f7297a435a02ac007185200d40c98195188a304402293e4800f1b8c66e800719924234427400d8aee3202003c00d000e1b8c66e85890b1a01545fa8187190226b46628cac80ab3254632400d8dc6337408d823d047233241a18c9c800f01543718cdd02ae001c622810100ca2fd4107812511660032107c6e319ba161c2c6831b063e327467682a1041d01960038c450202015468486e319ba055c2c380e1001a049418d831f193a0d241a68cac801b00f43718cdd02ae00b439b90a7278a0d3455e8cac800f015468486e319ba055c08d802d008a104c428873719f2001c608803b0e221d940328c9d063e049463280ff001a07cc04b8bf504fa303c66440978b1a162c01991ce80cb01546848cf9005a104c3718cdd02ae001c608803b0e221c744288737008a046c30686170b0e16342c5803706863324032831b024a03fc004802918ca01fc5fa809704f252448358d13195a0b8c33082b7127d0196371811b0686332401d8cdd02ae00b42c3858d06924e841078cad1a2609e466b4007808a001c64e803727ca3192003c8510e6e019466480551a1233e420980450dc633740ab802d063e04946328007001a4f9438880330eca2fd413e81f280cb01143718cdd02ae046c1a18c9d063e049463280ff00ca4f9267cc6e319ba034c07380db01c203946648c1117ea32044d6807d034a32b416480c890a30154459885098170914164870490a300b402a8d0908261b8c66e8157214e00fc65686e319ba161c6058349193a0c7c4284c0b82361a5c2c4868320ba0d12209c3f908120ff46058d0a80ab31946df86e319ba055c08d805501c6037406b8cc917ea30441a18033289e010c3d993e5279634446228ce1032649a202ac6e319ba055c01685890b1a0e6c6768cf9199252cca27882b193a2fd4656831f03be104c15a830104f20154a4647c38c5a1f0a64ad44f19d9019603281af0281218e166940c8dc71b8c2b98d0c8dc731944318cc921ba32b4016803f116608c48468c8102aa342467c86e3056e304415a8c95036a466c238929920711b8e6848c950dc61e8413c8ced18ca0ddc1c7508d8aee34327b7c0f1194f05bc7b748a781d641fa431c863190203dc453816f1ede3192453c863190203dc453825121ba183430b93e090c742345fa90dd195a22cc01f86e3005a05544318187193a08bc38a875f03aa33e40c78ca7188a46a4632508d8fee33b2453c8a70c2a181c23485371a1941460b793fa9167342407380db01c222cc66448a7914e33b2371c6e31a1140e63708d0a8dc710249e286e31a1532563308c949b7f15fc6404ce981c21c42670c4eb0b12162c27784f31a1651b46834ca7994e304407682cd281a3192653c191032e32042b58d10992b1b7c6894c0f9852423465686970b121a0c1ad84130686086464e8345063e25324d6c9ad06b61a2c3419050935b03dc20982b504a60c12209c413069a1db66228cf9240a06c4632441386b60d0c1a68c451852327418f81df0d06055c9df8233007e1a2c4d68c0f0e0e44d43b6827904362bac68985b11a0e325420986e4992b16242c583f5298213ac1698d0a981f161c2c483f9181e45146894c0f87f253642008c0ba982341a1a1c6970d0652cc1a193d0935b034c6058cc9135a32041a68c4502c64ecc67c4c0b81c6039c640857f1a1126b606b80dd116733b46088bf5114f01f40524863a96633b2427c39b1901164681c90f88a57035c0718c0a842f218c84685912966229c10b85870b1226b460780b1224e22cc66d8c95194e0b341c9822f0a5617b4a5c93770dba107c9fd884f1b7e3382459c587114e164443189ad181e0bac10b869706ba22cc483912907421e943848ce907162bac29551298a562bac1c58953039a2742893c2530a55))) (q (q (ReplayFast.packedGroup 6 0x1f486b80ff009e0b346268d2f03260852166c68b0d2a025c28b8007289e010c019807d21ae302c88d8177042e0b346548d310b623462166c58d000e161c89c8001076e162458e82cd296234c2166c5870b122e9c3818bb883ab16242c585bc802f001c03e801701a630ec63081bb059a0322027c41f0ed9005e00b818f03264ab42488c70802f001c03e80430066435c05280ff1816013402880d30002013c06684710922123c00b8cb5195e0ea427981d50271005e34a8697026a046407f800701a6106c9d38595069a005c1288ce709e6337a20dc00700a21d0c3dd8cef026a00041d483d724f613cc2ca8d33083a1db21e7c3a907ad013e003807d008600cc86b86950d2e04d408c82cd009e03fc0038c0b00864e9c275814319560d3467d8cdb24ce09440b5912519fd013e00382cd056a01f4052804318161d143b88ca90b1a161c89c8033009e034c1a68c9919b6077c12891a502d6086c0398d05082216c467d4215826a0134028800108e2124424789ad1a3204e41d481d58e861eec1eb400781c603942958913199a01f42cf8cd28003001c848800083570ff48534001800e13ec000409d8b0e1634652913922a90006000809d046a214c86e8ca521ba4554a598ca8813b0004429805527020cc467b409981da218a03ac0550b0e163489c8065a1ba329202ad0dd22a90006429800100aa05ac95e8c6a80ab00042e98d1710a6213c0328007042a4e5c68f80e51a5a4a2c2c3858b27b230bc01692d50e221d7c38f87cb0e6a0f3c21d845f09722fec23880748003001c2c3858b000210ec1e74001800e08549cb806512ee085400393972516214c02a85d30002213c032815d06b6026404e841b00b21f3c0d58c2b0ef6319a0d5d39703564eec0b5939d08d64af40358071097a11e462a8c050cc231641838c0b060a09e462b82b50ec506ae2388c2d183e12f423c84770cc2300c61b8c2301da1eba04ecc11000d026610a8007272e4a2c42985d3000211c4427806502ba161c2c5802d0e22016438a871d0e6a1f3c3af80752782001c9cb8bf917ee508c2af8bfe80eb01940038187013a075404c81ab04f2063c03a8009024a0c6c9ce806b01960e446064001909e01940ae835b000e4e5c01c85870b164e741e7806100de117c9e1841b0e22016438e87cf097234545fc846b18d2061c04c81ab0002304c27893e51891106e016802f0056106c5ef484fa1ba213a4bbc0d301724f0c03e93fe8ba725dc0034055800e161c84b8065000e08549cb8d2501ca057494585870b16347402085d3180200ac02a871100b21c5438e87cf0ebe07540c7939d079e01ac21d8099035612e403a8c1b08e2032a2e9c0071822085202ac065000e061c61c805518e511ae61692bd18d1085600385d3000e161c2c58607042a1854235441b97ce4eec5f7421580ca001c10a841b01ca038c05c8ccd0e0b01f40528cf08837001c4bc939d00d6161c84b841b042a01946988c6d012e0cfc9d287051a4e4f649458c33005a33d41508c9f04760b4a5bec5870b122dfc5be85cf170125e64bc813317da0ccc67a4107808a041a5f6c41b10a525e65fa80069267102425c912f0a35106e03280070836072c49c825504a64e12489c0e301ba2fb2462c15d029e312a427c041007e32ba382cc451a310896116870522a902e607293de80cb001c112884f00ca231467a86170d2e03ac5fa81db0352067c1c4857d008600e434586830dca0e341b2833300e602e4a5748c58aee0892032c065044a15dc60b484f89f6001a112c00700ca301c2c5858728ae213c112820f18a508961128c5301da218c63f4225990a25e45f280e11842323c20588c518ea08ec017804300721a2c30b86070b1216343418c7927ba244c156889312664f9461e814d0f420ad463e90910dca0e4418d8365226a089463b493397ca53444994b5f8d2a1a5c08c944f18f925e6a17845f19112316462868b0d0633aa462d381066231f2428c33b274102e62c6858b008601f401486950d2e06940cf811880cb001c03280b9000e15fc42844ed829a49a205cc58908e241dc6418479188d01960328007017213b446249778b0e425a462c587212e320a276c57f015e001c30686150b122d7c30a860d015e129400384ed118a001c20d89398b0e16242f648c5815e183430b82530492332c65782e3056e24e2276c0af0c1a185427684a51a3a161c2c488c489db183430a858916bd02e603280af000e183430a85870b120f4c2768c470172174c2528d25118b25e4607897690a71a2c34186e481730f4c20d80b901aa036442982150eda2fb2429c41b015e183430a84a517f22fd4429940704a609244628ccd056e32c205cc3d3015e319463d80b900ee320205cc0af07a631ec63285870b16106c1e5843b01721ca438e8099190315fc462c41b0c1a185430b84a517f2214c5fa8939118a501a63dc41b0ed9319620d82b518f615fc65882b70eda3332623cc850ba7105c9ce44ed87a60194057860d0c2a12b425284ed0b0e25dc62385cd0ba625f2623c58912f2161c4bb8c0f191d13b630a83d30c1a02bc25684a500ca001c2bb856b212234bc1e9868b0d2a349c28684ed12e5311669384f11899303e2e7897a918b09241714065800e01944628c0f18223222614c62b0d3e43ea608c5870b164f02607c68b0b0e) (ReplayFast.packedGroup 6 0x102c7f7416d82da4b5a443c4d30a764d12431c4270c8a120242dc08520e9200e15b8f7c85df18a412d82ef05051ff6010802503051fbe356838b06811ede40e86ad28991e760d891a884e7054c09c408f84e6031404745f38f3a2104385883f0a6617cc37b47af84e20b822d4c65722ce4d842d4479fa3d61e7c2cc412787e2049c1fa85b9094d1d1601b8045229d178e7f08d8f08823f7a2cec6a123024fba27dc83b0ded130630e84688953134c299441b830e3552028c0511c06381423b8e008583188c3289115219643e2130c261204d096610c88fc80730c2c27d40378b3a106c01c80370982420c16084a9121623e445c86b72522160c352830f04b112a601b84c105821ab42ce841b0d4212a43a292df116d174e0e7859f8d425062260c5d3006e167420d85e30d42167c45c8311121613043b8c35b0c79167e2cf841a8bc7174c3b880370622178c20d88b90b3f167c7c447718836174c01b84c106b6178c485863d85e61fbc94845e38bc6106c81d88e28bc7167420d84d1232e20cc88486330d6e4ce42fc85328ba7167420d88990d4240ec44844558fde413a01bc4550b3a00dc352841b22d220cc80b92910b3a106c45586b7061617dc47145158c86199222ac8af006e242c2ce86a50b06106c35b830b218e0966422936911d100de2ce841b006e00e412c88a90d5616ac22a88af1156173444386a10c864c8a12cc51504b223cc47c81d5083509662ce86a9083600dc01c86ab0b56178c22a85d3111e096444c451588361454985890a8a2b00dc01c903310761f4c31e86ab0b5a18dc28a463d88364c2c479451584f2106c01b80390c7a1aac2d585e30b9a14543afc64321bd115601b803908a91d1620d871f8c4a517a382d291108a1b8e38488268ba700dc01c88f30b5a18e4448459d8b3a106c01b8039119e1aac46a85ab0b5a173431c888b0b83190c86f90cb252116762ce916911b1167e321890a8b3b20cc80b841b0d6e431c46a459b89be3ff2295c42b0fd107c60f887fc89f7160c89e44a98c4218ac312891711e512467a1923b1c65115635591da883702c446d42ff82b6393a160c38b2225096631290fa83cf079c2a2854d118d079e437854110e9021e01f803b1d823a746d880870922079c6a9841b058218dc835846b1d2e3b2417f8ea504fa224c44682590b263b0c22a8ebe85ff03b417f42c1807636c476082c11d860f6e07783da85830b04764825909510b06160841b03ce354c2488087007636c401f8e9d0492166c2ce8ebf1d2e1104444827d24ee3a92254c41b03ce354c44988c1012a216a160c41b03ce354c01f8e9d1d8241ac2358e971d92096447a88c10b260b04a198ebe8837079c6a98087007e3a74760863b0c7211ac764841b08220b0476182591181106e04386390c7600ec6d88ec128663afc20d8f371d85106e760803f1d3a021c31c846b1d9218ec0f38d5304b2110446041e78922021c01d8db1007e3a747609095091e3b0c20d863b054a18e474b846b1d9209640f388f488d7092420a85bf0bd9106e01d90a91b610b06208840f1d86110475f41e78b263afc044c40f2865021e01d8db1007e3a74235803b1b62021c0778ec301d2354c0768ea500d200fc74e8ec1044608a436d81e70b7e3a5c1568ec904fa09644494087807636c401f8e9d1d8231446278491010e0b440f380890445096620d86611d490226760803f1d3a02242df8ec918a200ec6d88491010e0fbc62782d104b2123c76182451d4a198444d88df0d7a244401d803f0ca20b0485686fa81133b0401f8e9d0922314401d8db1010e313ca2482d0810f0334010801f010e022484c8e4707e5124601d8db1007e3a74235c2d71d7510760bb83192791106e01f8e9d007636c4164824529090f6e208848f09950ea616482d123ca170440142cd81b60c7210ac6ef0719083e14691c8817302e44ac41ff92ca2584356894512c6075696781cf9066405c94840b9a38e2572028c0511fea11e47f6405188fe11ec7f4404d809a15fc028404d809a02e400083b70c2a181c232942f1a42036c60b40b98aee01460038c53000e013405c8051190902e6026800701b6039c6038c790066083c5af405188b23222019c0330b1a162c37140178d161a5400b8512809b02e4003804d00a215ec2b68c8880a30384003857d1909013605c80e1000e1a2c34a804d0a2614442a881d50ad63212026c0b9000e073c10a805103fe013461e8575189907fe64385751a4d014600083b70c2a181c0ff404d81be0354003804d00a200042c385890afe301c63c8c83009e302c1d484f129ba0f6c59b8ba70f6e0ef43ed851a842b073c05c80d501c2001c3068615190a304c1668d210ac2128410a42cd835233f210ac0d3232a31a20e7c0b901aa038400085890b16050ca2a83f71892304c68f8d250936348c2778c69041e30b426f8b7c8173001c5f2857717f9005e20893a2800f014406e80d7000e005c9e18bdd009e302c6008be9042a2fdc2d880b917c22f8c000821517ee0ea410787b317be2ffc0c984f3095220ba05cc01701ba2fc400b80dd000e035c5ee8c0b17d24f0c0278c01042a2fdc2d880010b0e1624a598be70b262fcc0dd81cf1419005e00380e5002e1c1405c401781ae005c2b98c16802f005c10ac48f03a9005e003801708b2010c3d980970066)) (q (ReplayFast.packedGroup 6 0x221617982f11109335e0d8830297eb2f7c5fa4ccd8c72169e35585a688431a4c3448421082a1432665c6070c2a11a2664c1bb2409331601f803b1b7532de11b8f5e996b08e411e8f5a8f6f069c83887b6995f32bc65a823f04623dca65accaf1eda08d47c24caf8466090411e8f7092ef4d9c4bb45038a0625da3e4c2410f9132b61648245044532ae32d861e922f0c6448b4ca99ab23882651ce831da206446da47259b6639f40cb8ed689e70ffc279400fa292137c004800f0e49327e118823d1d3113ce23f84f2993b07ac5f34c9b89a646848a048239046211264cc6a9249932565ef90c89907134c29f852e990347fc8804c7f82124992279c0d509e531ee1258295060d31de206824105a531d60ac815d02be38aa639c08501160b92634c4f102024022466d1bf10662332633c65722cd31967b28fb9063e399262bc6a50d52252a0f4c1e9044d315676a81911b6d314e321941a808f011c124807298a31314261807295cf1a943548ae6989b24742a2854d12e925ce29e854112e5297e52f8f268b2f1a942cb4c499b1239740c38f30988f3f2472e84df1fa93116278800c987716c49574c398c8614aa617d3f50445006682c81ea802b005400c8182985b3a1c0c88db89847164c203928894c30b54878861e94bf360c72a4a5d94ba298435b90c7108a1c2498b8a5e983f1a848ec4c1b89fa4a42609d30f245d304603383688ee71934903443f83da0d6c1a0436d8c860974179836d0ee64aac40a843e981f1adc42ac30f26da3dfc42a46fd84ba1bf212ac24f04aa0d12606d1bf106525e632486432415242619882089207099ca1d490184a2093415448f788ae0f22229c08108a5239e0a983ff09e2147a392d43d08821c92470c25d26761e6c81248d78a8a14ba469c5870d561a6a468c6690ce625e2466c6f70dea17bc3348810919318e495f48c383864a5c0e0477384ba190c1798773279d22b621593472309122e31291610ded10ce37593d6864f10cc1da40ad815602b400e923e850300ac0178031005a38ec6a3845f1c710636140848b031a0c9c46948978a76204242ac8330ded063644b88550c4a00ac01686f7107a1d3c0c648978d42240c8db941890b303d42654519849a0da2273d0c5108a1e5c384902e8917216414088cd005600b40c68751107e48ba193c6a112061ed441c922e85030c9c48488d70a4a2384267851911a200c40168281112e230c42488470ffe1ed424584e711ee1aa445686dd2405230e60688d085032344179802b005e0a04606432791a2232419388d6850321243bb8280864f245419388f7121200c4245933f0ff10c9e46188e1005600bc6068849108e1ddc403878d064e24244568c0f0aa21b0448a9203210617342f4932b22d64a0c44f83d31201230e48a86490062303442488450ffe1ddc40387d31212122c47b8c110b9a437c44b90e7099e245435986e90b0a00c4000802f28c645ac456889f040e239c29e90b911864be43578385072e326a608c4cf122a1acc3748585005600bca3188ad2406303e44b82f30501122e352848a981b43e448a4327805e00b41ae830b0d520c9a602c1d703b201ca464c8c9121126b64d69066919324544649291108a439c47391f111ad220ea0f875c86a31f5c267888306a213da480c6592325234646889009207134419448fb8dee42c48a048d191f6234481d890291a31a8446847b782ca069c3db4c03845208ac038802707e530060a981591c3100de01b8cb6820f00dc0834907806e241a5ffc03729a50f1601b83c497f700dc71b4bf9806e5042197c037065d2fde01b90568db300dc36c4315806e0c52131c03704c51c8601b872097eb00dc9624bf3806e4a7a5f7c03720852fb601b921897d300dc9424be7806e462213bc03704ed0ece01b83b297c300dc87e4bdf806e43925eec03721ad2e9e01b9080970300dc83c4029806e00a2039c03700e52df6377817e96bf35e47d284411f41283610c8a0c966f08c411e8dd4941b42dc4d6d0db21a925e68c1852e9047160c353830b104525de34a868d0d261a149b846cf8d421b3a46fc64711bd06ae02081aa8753302c1d449458a76454249cc6b52379245e34c9142922700bca46427b8bea09ea329c6eb0ca5236e34f88da91b3188c46c488fa7b600022abc557111d242e349816c90c712bc43148fd8dde475a166c03b059923e620f8938817b10c405e48938d4a51fa24ac65909291fbe0778892879f0fec1e7443986221fba047c439011d23d606a945091e71ab48f146d78d5a1b5a1a0c6ad0681021e01e808691d3067c9a948e38d5a4a7246fc62925b9177637385dc91b71b9c8f945f78d4217da46cc641222923569ce90848967191425948cf8d5a4ec2463c629265d1976375865c91833efc7ce48b9808e4ad245bc6ad263106ae07281aa89e7065c0a6810109e6002c9dc48afa54e4612252c6050c121292455cd691e9a11047a14127806e01241f890fd024d22a61c7839106f20d1635683448f771eec6ca83ff1b211eee1fe84091b250f5e118803d02a610343b187a080171cb43dd80b700160f5a44dc10124cd04be1268335269a04ba44cc02b01aa1c1a449c48f019522460638659072646b2447c0370cb21b0c1f785cb288e472c11090fd231204fc28b488d8a8e15344fd488b8d921b5402948898806) (ReplayFast.packedGroup 6 0x413a787c65905f648aa40ec81d03810c4e1c6838f062607ec1a24d839e1e3cc26a4cd830389348e01d8d229a6734cc6a48f61046e3e1279dc62524dd3c3e7d8839b1f253b7e66e8cdf1c613af698b922f13e9352611f8ebc999700041db8cca863f3c8c719831f1e1d00ae016802b1a9114869f585211d77094c3724417882e4712706c4a11c1a128a741cfb71e760e6c7cd40798fde008403c4df39f2637cc15b8f7a9a83350474148f191e23b7a6fecdfd1d76064479f4f5d8bca1afc1f291b89c2f18e470b4f5b9ff2404c2c98f689d17054c7454ec5852239d607a8ec51ce93a2e0af8e8a9d53056c0a78ea89d8b47249654d8b9a12362a6a2c15d029e3b1206bc0dd01ae3512340c6810d121b927abc6d10d8a1a6a7a9c0f52571397e72f920c9d233eb47bb834d1d6105460a88e9095a71a8434f86a315a53d3611082e29e6f182c17148819d263d242788f4e861b0c344404f338c864c7a37ec6330df93b1e1b38ec6984708ec6114f2b83f60d1a78ed253234502ae3a581b90bb5020e85480ab1cea020c2534d899b123722714d163230d357e76b8e29030e357a65bc23d196d23064608fb8880310042038fea9e372ffc1c445f78d6e0c2c2fb4f178a8a1be681086f90bf221148274efb808601242514635885618d2773c6b318253b8e35b8534954b440487c8aa49da7071c1bb81c09d971adc6094ec98be647aa763c36500e53b0e87486f51066442480b88429d8344045534ebf868a0e42707d179058936be5fc865a85d3364c17446f18c4a1bc2161c2c3059e187a3c5c78b1b5e3b1c0c88e0e8d97189436593169433190c3208a189aa74bdc81b4c2d97c23b8a392c725185a064c6a94ebd8476090465783491ead1f3608792648f131e243e64341a3d20d0270fc24521c10bfe0aa82fe921f1bac487436d8c4e0db244cc03b113122362a0888c82f703c470f4115822a05ea699c23d1a6533760aa8cdc91ef105c47b4a05845e2812484c24d1211242e346890a840717ac1014e4d8c8e3932001c15300050f5e01783d69d4b1a8c92f42638dde098a6d7c193032a36ba74ec1951b6d391e723817e9d33071c9f6810f00513a5e1bb83949d0f42a414984889cfb010401d8e089cc33e0c18f8f5a81c7038c0728fa48c1f183c30c84aa9cbf093c0f54517a38a50fc28b4e5d9e0211ec6db4e5586ee3872601c5bf1805394e30a860d094d391e377921e9c071a2c3448e0320bd02ee21880ba9b3f11dc23d8d9e9bcb035c0718de49c8b40346cd84411ff938f66bb8fba92e738f44b989750a8e263a71ec997133e14ec4bf4e39876e000416e82d5021938de86390cb0a2928862c585890c2a1834a3742fd85e20bcc51042fb85fa0bec0394e359f263f743308fd086831b6c11583130681365e39d87e69aab35e46ce86611aaa39cc0c38d968407080c4644e2b8c861adc712d3050ccd388676a8f0503263a1270fd3ab25d111fe23f90009c3b0e3c1c682a106893866150834518b5385e0fe85ac9b3b36747a94e0b8c4a1b2ca0c447f88fe382a6adce251ab63b4a0bdc07f06f205ea709c069284d36366c68f389c0b028408c8e038c760a4c30f441b88363b2a3aec4310eb9301ea668c069c03010c97d807d023133f631d82ae99cf33f4673490392061b6c1564df9895e25f224bc4972935378e14d9434985f0b5c6174da99b523b526ecc5e700e5200e4018f9c9bab47249764dc58b0617726c6cd8d030e39826b8cf171ae239126dfcfaf07363e426ddc6611a5935c60c38d708983182c2604d8f9e72363c7cc41e9a0ba07a41a24d9d9cf6061c6ce4db9a91e060c0e14d799af23c725f2cbe51e65356e0c38d5a9b1336246d14d799af2061c72444658c0e185423241198d2e1a5408c4db5862a424a6d9d2cd094d36c6189834498ab3154742428b853a0a2a6aacd551e9936a68b78e269b174224542441b883638726abcd57030e387a5f2cd8b030e397a5f1d4d117ca533c5f14803900637ea696cd2d1e55369e05080a30175364e12281e88563181c30b82b09a4b34947d94d918176029a68ac60923dd342630292d28547342468a428f851e0a8a6c7c39b1f6936260c38d449b0750c40e34d779f3e0e6c79f4bcd8b0616145e642a58c8652ea148c2a5052135a67d58e57063e3d8a6acc041007e00ec6ec4d4b805a00c40158d4a9a6f4dbc9618d369a2334446ac4d67832237e268acd151c2205447154d63845a08a46574d1181c634426accd1101ce037c6b3488987fa222208cc11917b9355678e86611ea5347601e8d1c9aa706546d34d2d9a5a3eaa6a3c4a7086f128c21b83f499fb038c67e4ce799ce33f26a0c1931df534260aa8d0899cf039c6734d378b1a1a6a699c23904823d72696c39b1f1934967738f949a47226489d917c9a3b00fc01d8da89a37346c729823b1c69346e11c82411c79346601d8dae85ff31d417f4d1582ae05540a68e8a9a271ab41b286e49a23344406e80e51aed34466b180e11e3534365f090489a17342c68680e101b634da686cd6701aa3712685c0dd01ca035c6a04d0982b6053c7094d07808603a40394cfda1e642cc6f14cfb849609441a24a2385e60bc45114cf98c8633b6a1686b728e933ae32b910699bf055466f4ce781b23712670c049081e01ca66fc159029a3a4266ec14f02ba385a66dc1911d79))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc5668add11f61894577436fa3ea20cc884836f228217fe0588b8486df2d9426991f510721e3435186eb16ee1af4185929b23f60dbc0f694a716e5120e03883d51d86120c56286b50a7a314c408448380e20f548fa8833202e3b0c35192d125222d821eac3d509062b8c5e58a5926162f1a241c60f090617fc5158ad70c6649bc86a45ff8bfe18663519197259e295a241cac714824c2c5b443d58c322f2c5b591230c9e2f1c32f8aa907262e8c571826b21aa211c3c988490f8a1ad4327940522b20bac10992f505be2f0c05789ad07aa1984241465f9ebe2b8a213c42721aa21243e987c5178e189c25788632546271ca1683d317862aa42e686538cae19f230cc6190c1e17fc325d1f5262e2b8230ccb6d158e2d6c35a86a3228e2da2307c0b1171d17fe419901721aa4a445d045d7a62e491c59f44f59ab636a224ac0b11665121e0588b5889031ad499c43df96c220a45bb42e58cae0b921b7c4d30c4a236c4438b708627038473f426f8c9e10b42a0836e846b19ac240407187be01c411a8b2704de0e1457b8b131632134c29e914d0e16212c9488b2284df0f7c0388b2714fe01c41ef8b1326622c62038c3df046a01c427a40d784de3d32038c071095a19641c280c701ae0db4189860e86db196435f91070cbd035e1c28071095a196406394c501ae0c4e1b68703167649d45c140d78af2130c2628659070a155435f821f220e31440a580d723721b4418940d78d7e196429b80c7090e50fc06b8ef51ea617fc3f381b10ef64eb435686e50b7e3acc7d7834d1ef1035e35f91070b120e3c1c6827906361ab476386e50b7e4a4c1458de318f6322c6948d0f1966328406b8405122501c61c280c70aaa128ca1f83d30a6e1c3c30c8e530ed23bec32c85d7039607641d6865f086e01c424a94c50c9635747828f011dfa14f4329465f8cb23d7410f8c048baf15540638e531df6160436386d30bad194e2208b3a89eb0f7c27a453b8a762aa21f2c65507ca179433e44f5a98a0c3c27a86b72551179e35f85e7043a505a24ad2e10342089c24a464b978e2f0c1b692830cc21642307cbb70c1e2f2a1b6cb41178e2f0c1b6936d0c4e190c67c8a59102a17342e78667177a0bac464905d2525183e3cf8b4e862719648838589018e1554a238f951a1a183ca1c8053062517fe0e3936322e5175e32c80c70aaa1c3c3b48619150a0c4a10fc21f0bce3baa189c6190cb20e14063855503824d8c97e92ff17c24d640338313075a32a22d9cc1b178d14ee5e58bbd178e0b045e144f5861e2aec54f893915510f7e27a853b176a2c941ef8b9a8b0b02c4586453b89ea206c58a823508e24c5c58d883b106620fc26987d322121eac29d8b151636134c98b883322120e142cc8af88a7722f445d86251502178417889c708160e841ce80e503a20d7c296c5991cfd13f625687d889eb1c7c6078b1109662c5a273d36d106512ce35a853d09a62332258c0c70aaa3c3c13384c3209a128c109932086df48cca45836e890b19ec76444818cee19c433c85ff0a650d4635b949e854b17342d34235846a0a945da8bb716ca18945d2842d0b3a2e12152c23509fa0a945b18baf224644745d1830d908a439c7c542a5846a2bf2132c833202e447441d87d3100e1acc2d98477285908d627e818f054a08d45ec8b79122a2c9c5ed8bcb07aa192c35c858509a614ec21691410fda1fac3e288070fae121424084b320ce13d427b865f0962175c65f8653121e1cac13280b4846b0a9427e830d16ee2f5c1ea864b0d7224344888bc909a614ec2169141128a326c3f687eb0e161f1440387d7107a120483390b709ee45a420580db046a054c944430d861a3ecc582430d8c4a3eb45b684d3262e17cc419910923ed0a961a882a516ea193c44b8bc6854b13f41a882a5061a2c0c44b8b18861b0a9489186b50df6212442288070f2e439c35a852d22b62f0c5b58a59135a4c242e68bbd24062e341868ae286a313f42738b1d0c921ad47c68849108e211440390e715fe151c1ea9141216e0d445834aff9f1a2bfc29e905289cf13f435a8f831f0a193c2734f83854a3e0a7c2c70316d13e0e35a84e690ab192460944fd90aa13f458a8bb7176a206e40d8f8289fb2bf48918b630c9e2c4c35b84fd0df52bf657e8ba11d862d8257ec625181e2c3c8758afc90ab21547c28b79164e2f2c92891409f0b3e145828b251f67189447d8b1a9f0b3e147d98bc90a7641548f54fb38c4a3eb647d83df171d3e165b684d31d91215642a86b51f0a2c0c585864f0a8e1bec42290e723e22c627cac6570442172a7c2c6b50dd2448c7ca864f21aa2114873879722822e341868ae322b629641038f849f2b1c0c5b54f3b8c9e225e21687e890ab215444b86431e763e368af90d515fd225e5808897162d081e10394a690ab1ad442a4d5b8ae6356a7c2d2950d7a0c3c49c86fb171a2ef435291ae9f0720cc98b48978d6a193c44b4f7f8c9a1bb240cc8051032275a733c6551dd5177635186f30bba20cc2fe8e669eef08648324f738b0a17727b8c649280923b629e90288ddb1e6447691b2899f102c73f430d899e0c322ffc6ed0bfd3db6a5b85ed1702107c2514ecd8c563b327b1c6bf0d564c9a766c69f2671355e6ab8ecc8f3f134c3cf4f6189a6236a186c6a906193d7e17894049e1f031c787436f86de) (ReplayFast.packedGroup 6 0x2a8445188a50312289a12cc6250d7e532412d88271c9a20ea0d5c6250d7e2aac52d8e4b09f5047632a86bf220e15542ed874b21ea05dc0bc81b50356172c717811c83570e2c13586550d7e441c18886db292610e49f485e706ce31443b4414585e2086415c82bb0b6e02bc2fa83d309fa199a008c01104fe01c40d5828b17662bb412c90c1028a0bac7b88bd484b30d7435a86e9156e440480d884714ce1e4c12c8bd50caa52745e38bcf09a600e2145c07104fe00440d5864305162b6ca0282eb05e2430454f428b80e209fc00881ab0c861554145832515d24a44424880706da09c41c99477084a0d1a1b6d29110921e04574864314f20bc410c836d05750c96038827f002206ac321832521820baca02432580e209fc00881ab064a190c98988470f1a5014178925d152d0a2e32185890caa1afc0a2828b14f24a4417888491c9628b4a4e90f5168a39341b6c601068f1fa4571428b828a195435a8555068e134c29e828b293a0e44180918d1f250d1e0a283258c861204554428b8dd20a2c556882325210a2e3218f5e83572edc5788bdb0d7a407c5e584d303562f64320828b15760e4c8608891070a364c5a783df20ba084c5ec84d30d7a16643f687eb100e00e4a5f8bd30b9a2322145c35d05e208641ce879122b106ae1ae86550d7e051455d82f1073a1ea43d38e4b007229aca4e8bd282c302bc1e994a0828b195435f91070aaa0db208ec3eb00510046008827f00e2051486082eb023a05840d584b315b23dc45d641ab95c23dc45e0411d80e20514138839304fe196486088b9083a1bbc0088891048a408c8ce890707220a2c5f081dd0aaa109410982eb018e0634312811d0c861adc0d584b30b3a4c5c365883b095a201c21b806f09622dfa0d5c6b70c8618941c280c70aaa175c41d88070fa6199c256843700de12c4a028ade823b09e41c28471031e047498b883b107220cc41f88070f1a44243d584a90a6614c456e8bb10cda19cc2a7835d2536190425885b50b6e382c3f983a50476052c0d5411d978a23bc57285d70c821a8c41c883f06160d748678e0b0f1a1eac1918325074a039408e9136828b00440a28161068e12cc54e8ad9175a1a8c3598f3c868f3b044238793154e2b8412c8bc082c31b9c5778bb517ae1a8c5e484d30dea20e41858e62828b058438f814482c31c7c0b0430d88160d7c1b081d31cfd0586008827f031a11c40b09317107e1eac419910910761f4c3c084d30c4a1af41868ab51ee629ea186c64705e2271c4eb93e7073a0e84072840b06be0d8429641618b8a2aaa008c01104fe01c432a85550d7e441c1b686550b1205845da8a9d15b2194435186b71e6a0c3487a8a4e82c319542c4816109663b0442283470e1243d430c8ae082c319545778ab90d460c2c1ae86bd02c229a4a4e8bc91ec22f42008c27f0caa155403886bf220e00441b6c41d0726031c448836d044214bc0e240118c4a0044a2f8144839f073c379414595ba5164550401180e209fc31286550b121554377866b07220c042e486f71066405c98993e31f2600447c885770ade3e3c2778e9f209605146b880671baa020a2e4c3010caa1afc883855514461724008844f2326030c1f5802925d606d49ad466b8caa19aca4e84b309a618943388a7b155e1af46e246718c4a1bdc41f87ab01620bc41ce835d15a919ae32a858921ea1722326c0b1153117261a385c925222aaa2e4d4810b8b5164572452f82f23a641f58d0c831318cc26982f3104e20ec419883d107e1ddc3e991090e9e1eac25485990c0217e4463828521be199c11d8093081639fc0e8818902ae0e92241c64d236512065e58f5f178d109e5508b3d0f32294a1efc39123390dbe3898a98868f211438485d6861b22bc59c427f84fe0d1ca62836f061a448c409436f96c6134c89194530a5d0d1e13f807106de0d1c05883df090e2e1447d86330c4a29a21efc0b10d5e121c5c288fb0c562e4a1a3c27f00e20dbc7618347096628fc41388332212405c94883de87ab1adc45f43479d86176c357839309662a245ae8651090509fe1b7807107aa2f2c188834716d62e8c8918a5904fe241c20e8393279205e486a88490fa6193c4758427178e2d0431482f30a2a17341978bbd266a2f0c32b86bf0cfa1b5c2e283b1005109fe86a88490f02296432786e915521e541768aa90fa61ddc52c8bc7060218a4a30866705de11d413f8cd10abe33521a3c5db07161abc3a5839302ee2dac4758bbd17fe2aa488088490fa62e8c5068bc306221bbc35f8bc70dae0bc431185150b9a0d1c26d86db076217221eac60f0d6e0f54240866b0c9e304c5bd466ba1aa211438485dd904e4c5c52b448194821c145b443d586de01c42ed86af07260f543278481173e120e35b8ecc8903193c86a86b5108a304c3849169170d0f565ad8a8b16ce1944315869f09010dbe03883d506de120ca6285dd15b63cec56545dda246197c521930b16e9120e1b7807107aa120c2ee8a2f159a2b7431988fa8bbb120c05891f5106644242ee9141170917765228b650c66134c35e85dc89073b0c2418a29158a209c26986b50a7a3032241cec30d464b4451f930b16c10dbe038836f298a0f54891848315b62b2c269910b21a9120e1ea91230906197e186881289070f545b18b752626211c3c6925d16ad0dbe03883d50906)) (q (ReplayFast.packedGroup 6 0x1b041a080cd06ba355a066c28d00221b0410783410aee357c1c6839104d618ec2b985250dbe1b54a6f81bf061a3c74036813d120645d4775863f019a0b14177d0ff108a1c24177854105f90b160588ad4819b083c2b9839100220e3414685770a4a1b540df826b019906fe1c682bb29be0e4431d83932792070c0df8f470e8a4bbc9f89096819b0aeca6f86df06b60044360834109ea18ec292830d1e3a01b40a5813d08363444156881d120614448ba81ed019a13342d78eeb003e18fc977820d076e163c195830b04221adc87f8847109a1e343c987ab064245641ac839f005a061c11882b31ac108465ce836f1735083e00886c108760a342bb85250ae60d04654845f058a0844377834f23a2109462e820f08ab23c476744258022070409e834f09d6537c15d8f1d103a14645d38ce7045a4a347798421848e0fac210815582aa38b40ac8f2c87d710242018fc4848f00fc01d8dd68423004414685770d820d0465482c508c6114422f85730a4a10ec2758c5d1de60e54108824707d6317c16143eb9dda42cc478880d1b8238b47948f2d08f6055c26f8932848f06ec16e8bfa84231b7c2d3821107d640f2108c2bb29be1b041a0843b1d9e0394123821102ab05740aa8e58848f0aeca6f80a104ce109c831813d0692171c8ba421189d642a482f8211103a0084946822d048e171c1f988891ab210861698e7f1faa11ec6f742c58aee004414686c1068232a423184510a4a070c9a881c5027e04f485480e900fa42540198267084e109416282fb08421a02213d1a30a32418a1efcfab07be3aba19ec02917ce0ed2146c5530021083e9758301214642d4146820f067a094c1c3865b0632109a21cd395026649cc9c39328886f1b0436e93751702144a219c271233a0b7c81188210692384a213cbf919810826127820886571aa40918c990f1e0caa212c8f11e4d0fae09e91a287cb39640c38d8484d309a45f343df869a3dd21d3c5b90cb50db679281871b010da67908e4f030e35f21a3c40924910d06099813124e604ea192d1e9193a4d52186cf1d27060da217ecac9262e2b2a13fc50f22ea144420a842e837f06fc13f420f81e6083c97642ef8c962b8a15dc06918210a2e0ac8e1484ff0e341c883831d5a1a5c18c8c9484bf444480c918684b339dc7a781871b3106ae061833c831309a40fe921a828b05142a0853d16c105165b48547174102f67288f23030e35fa057c0af0a7a02f208ecd7b20563c7a05ec2fd153902be5118aa6812736a41bb9172810701c413f85550022062408e81ab010602bc4bc86b7031a46342388093153e2aa455b88a11566289429e862908aa38ac2958591061a38da049c9790d6e096405e843b01262ecc5338bd50a7a3dda049c471218a212442687770f02201c3e987ab27ce0514314901b28c21d7c88886670482024c0e884ce828b051453140bd817a299c5ea86ed169502f635b80bd218a21243bb87810f324b6c5a342599786296455290ad090502be08e85550356463418086550d7e097c0578a9f155214f47cf40af9f3e02bc29e8bb304b2294212fc5890d7e1b5c08e85550356463418086ad0dde097c1458a9f15522adc61c8a828517195414580ae84bf1afc32a85890aaa097a145c28b1766299c5a586bd11d90a2e32880bd04b3392c4249100817b29442958a3a815f19445d18bc714b21ad48628e4b1091020e038827f0022062408e85550356463418086ad17b62aec535864704b6020c5ec92db0dda42ec3bf877d169e2f4c40287750c6e45ac9f982ee810701c413f801103122f6c535825b1236246448a82170d5a1554238865507ca1afc36b828b198e330c7c38bcb0106096425f844f017a3e6405790a91d8e16846b98f810efa024c1b0835f0eea39fc177840903da3b847cd890b11510a2e35f865517b6085c2aa86ef0106097e2279193215206a40da83eb0836042c26d40839796407c5358b4f010602545f58259812a10ac46f411d8bb61abc08e83930a7609644bc825f263e2a7a12fc9790d6e431442488070d5e4cc45d98baf25922eaa12ccbdb17a62f6455d93930c462064964418980220624038827f0aaa096412f81ab8726031c86081ab1121097e13f825f09660a2c38f8a9c85170a2c1ea8a4e85174a9c98b425f85162a9c54d93170f06097a145c65105760a2c35b90c5117e212452a8781100e1f4c0a2428b8576195435f828a85772e8452b86b5117d0a2e2ee883b1066392c80b94811499097e35a90c71d8109662ed86af0726047435b897904b24314422931f0e1245a498b8ba884b3176c1c9811d12f21abc8628849108a1e0440387d30e1245a45dd8aa3028a2ee208ec5db0726162408e4189802209fc2aa807103120e4c06390c11122176c0d5d015048a51a46a4418980e206240c681ab27c6096455c8a6917ae18cc241945d0ef9096632686470c4a11c437b86cb107620fc3bb8781100e1f4c3d593e70cca0e741d0840b02b609040e98e7f08761e642138a650d7a05120d5c18d0aaa176c1c586af0e960d04621817702f206c40da8e2f1a3a1934a6a81ab0c8e2f342389317107620cc41f87d322121eac17889c70bc20e741d084ad0816056c12081d31df639fc38380290b3210cc1d384d504bd06ae5e28bbf22d2433446c4189842e01c408e94d527c6195423881ab04b2) (ReplayFast.packedGroup 6 0x6ac020803b1c0d08467b48f0d1ba21ce46b5420f9e8a1eec20181871cd506ae38a8e7f0f96090ca11847b1c0d0666122844d0c3e0b2c85590591d46009c7b183cc800b18ec13c843b25de11a464a81dd000a36320a5c2d3031610147fb409b87fe10147f4400598ea342c204873702aa1f8c3ee87e10ed61c743d887bd029645fc0cc82d30076001404d8d351a7a1efc69c41999a36066423d81ab1b9a09046e941ab847208ec6f5419986da08e41208f6a8297342c028814b284611ec6cf8de90f7e373a0a5cda506da1efc1df8f6681fb030c146843b0aee15cc0158c5b071a05e41bd8379072218ec02581af002204f49f6817717ba085436083410a4a13ac15680fd0a32015c16f819902963a0a0ccc44d0c3e196c1868f63212e33020a5cc7501fa342c13c843b25de352c64a81f900e60fe428f87dd0e3a018c169803f0076001404d8d3a80c70fe428f87e10f7a32bc71e84151b1e1d6ca118b371bc1015e36d81e3217d012e9f680110722085436083410a4a1d840e3836f17d2012c14a83a903d5012e13c801109d6063c1568d1125ee1b6c0fe9037212e0aec6a58d8f1d060a8c39b804b0fba00fc01e80050e3a026c6a7404b8546102439b82d30fb61cf402580571c8608cc71f4057905e35440c38e88809708f464f8231105e3902015c011051a1b041a085730a4a15dc061843b09d6063c0158471242e0e1477d805700fe117c5f784250b1a09d418b86ef26b64bb40d881b50ec214441f1868500c6028c70b814b00950626202840d1fed055620484b9225e1cda0a5c2971c3e07aa025c1550e6607e436d85ed0095018e03f801109d64d7c19f8ce700d20aec0aa822907be0fac25c87cb0fbe1cdc7484057802200ac90b818d0ae60a3477d83850d820d042928577018613ac02b81b1036a1d84288844f1a161a1434c861325de425c1ca817917de0624180815507ca03346b8842717ca168c9a481ea80af3bec00886c100ae05e49ad8bee80af00443608341064d00ae008828d0d820d042b985250aee030c21d84eb031e0d6437781790056117c228846300c6028c135811d23a206c41be87610a220dbc02483e721321a545f381eb05220a5c0fc85b900e6052c025cce700963e3c7eb8fc51f9a08fc018842080970bec6738d1d0332015c02583628333147c3ed87e10e7a1ef40cc8e57105e3aba0ccc75b097a37743308df4823b09ac051817902ee1b049f6935b23a62ffc108802917d232547a3937907da0f8416283a680c7118c22f817902ee004437786c10682149419f82bb00c604740d8837f0a220dbc10792ec823b14940aa833f00d201ac854817926be339c21d84eb26b606ac0cc818d044e17b421982471ac610841b18fcc8057030c1ac817902ee004414686c1068215cc2928577087613ac015863b04d64d5c157824b05d20e4c0d881b50db63c74182836f1a3a0a8c7b193fd1a96342c62483e5023a0d8c02b82331bae3dd478987391add0ba666593ed26b6474c64a80291e8e0eac977402b8022149436084eb02aa00ac1f282e9072606c40da83010ec20dbc0668d0b1ae203f4024842717ca1b7c19042e982f205dc21d84eb27da4d6c5f48be7005204f40d7850d07da0eac1f092ef09820e0420d82e9217d106e685802b02aa08ac180824701fa01cc116836388420b4c2028fc286b3004429280c30d820a341ac807f0306006c212435981864b842b980110a4a15dc360828d19960d6431d8363072a06c491681810ec21444161804907650d8e31d92e10ffa1b049f6842501160234a479357254211a409e85190d564d0a1acc5770022149414686c106820f9401585731892055406192e1087613ac193841b19d6195c2d4935d084a02140458d0b06b206c43b09097019a115480a90a3234604741778d6906c6108222acd7105c646445f28427847e062a1f2c3e51e5910969708be9027e060a20dc011051a030c292836f03620d621b7c6c122ea537c13f43598aee004414686c10682297a193c39514bd0c860ba830c85f73cc46238fd51fa238d483742c5872604f40d782fb0865084636086e1084e04f45f4420f8a1e16e421741ab82ee4fb49ad8e9917ce2fe419340cd807a00ec6d540c3851a033421880110d8215dc2928573242e0e1477d820f08be030c10a838d07220a4c0d582a117de163418b90c903d60c9431f8213269210bc37285110a1a1a7409a83d304220b1487f8849108a201c38492130dea2ba2108c63f04220d74185832a842302c41ae82108187083c00883411df60e1421d832125d62fbc06180a1084a0c0422a4321872a3bc2107c01106823bec90b843119522f8c1c68391219218ec0d5826b25de2fbc7568317041e07f484b87f503765282107c2ad20b607aa066c011051a083c10a838d072215dc292863b04d6033422f845101460a84050829b0642241c1c993c9244e070c34383091e8e18fc32b81350b5a0f4c1ac82c505de35dc19543598726070c09a835d069f4f24184832b298a02c48fa8b9317362e5c41d85cf0d7651e2195c6b7227e43fa190c4510a4a15dc360909503820714022813f027a0dd45ee92ed0cb60bf4186842f0a1a42640f58bf8861b17946ec42fd8dbe1b54a6f8ba726ce3302066c011051a1b041a085771abe0334177c2c518a60bba0dfc1871b4103360088577051a))) (q (q (ReplayFast.packedGroup 6 0x640158005002213ac2be857f1f9e396c7e981590096047e3ed87368097063c39e882f1d66067477a40479cf2166c807401980560e3400c80110aa61b042be80470a221a649e486850a1e07640eb812307de047c02593490dc9047e01583910afa00442a980470a1e012409183e3180a080c11683ef031a00140eb81d903d64c74238838d04d6006436085110d320e240d493c90afe347410786df2346047c0fc81351dd1047e0bb819f023a3e9c0738661023e12ea107c047000a00640fec0e91ddd07e65498a97153230a4548413585e22e645978b9b15a622ba091c02b071a0e4413580190022154c360857d008e144434c838903524f240eb81d9000a143c0f580490afe0dbc2d7830d07ce10bc60291a3174e14641168d1d251a048c7748211150e0bc45aa412382ee067c08e8fa701ce19842ef880900b2047e600811f1ced011e01581d703b2001400883910aa615f41c6826b0032069c1c48f4703d60c243438ead034a04fc09a80450d8215fc023812307c60fbc5f78be11e1e08ac8b884a703ea18fc77788030dbe07e41958a9883f3067c08e8fa70cc22adc55c8aa70bee29da091c1eb1dde537c8d18ba70246200c16f8a9715322a3c7618a8683d7425c1018ce082473ef40cf86df23461464666811d10060b7c0ee81fd024639e471d8e6d1c92368c2c9866108f62dba0eec46f17be369a023c3d306b61b942e68415008e0c345c0942b04a6200c16f81dd06ba29c20eec35b01624a0c6328a74833f401c73984df1fe5047673d901109be3ffa074ce8501770d3476e403384ce056c15640198056075c2be857f0022154c0d0819f033a143c024803301761da41f183e907de30143608511071a0e4434c84d906f605e4787802903f2006205dc02b0afa00442a9819d0a1e01243608511071a0e4434c837b02f20dbc5f383e7180a07e410e81ea800700f40014033805615f40088553033a143c0ec81d70afe00141e0807f257200cc05d83e307d2338410183cc80670a4c83692b300fe143c02486c106de14445f4830d03d6012c217402b8056001477a80110aa600cc039c6c1068100ce0028011005636a41c8829b05420a9c1c6826b042a154c78281dd0af231b4039804300fa50bc743851d08964b2c39191d10c7e195c20e81c31d5a14a4019813517ea0f4c460835b069e0bba039c57918da36a41c8829b1dd2004436082a1054e0e34135821501ea154c0e281c106ea0e4c022813d00e603a49b384c311963144053932b075a08b400f865504564a3400884eb1cfa047436f8f070802083c0e881d305a63c0a107cf4f1c663d2478a8c3b1e850476777839b1b923c54248831f056e29c2074c0450d8203d42e180e90dca537c17e885901420c92074c0f5083e0c3442c865b259501ce36080f50af21a0c34286d10daa1434208909d00e612fc22592cb04ae426432d402ba75a03a40ee8579000a00443f3811d207e006c015411d8022154c0ee857901d200143f38f53097e170c225940f219204740d883930a1e0e9c1078fda842308441788a970c9a3b0c547421197322e6c7618b8a841f07742bc8011000a13ac0c78fd31cb63acc2068101001904760ee80e9000a1f9ca078f53097e116c2bc80110aa60472074d3ad18b603a41c6402b8ffa154c7a9903f005612fc263820e81d300148b980110aa64fb45ff817906f20dec10a81dd0af200147a9940f08b603d4a27844b08ae12fc15086c101d20dbc6a98be881d300442a9813d035e03a402588c0841f1b0c09f8a0a83fb29b45398a7914f643b453741f585361fdc75d944a83bb001400885530a4a16020dfc47f08ee11ec704418999be3b7c0a98e1082ef05dc0c4900b080e3fc2074c1c5027e4fb40f58e9917ce0ed428580e8833300ec16940e9a7da0b7c0f58e9917de2fe41d78caa80670a4c019807d1e8e03a40f5833c81d350bc03e80e905b64b9c70186930a1905de204822882b748ac0f182de81fb0bfc63a80fc81871ccc6d9405182ba3a2a002c0050a6d00ae03f8424800b0a34008843b0d82030c2bb85250ae60d040158215071a0e4462d817702f20dec1bc93ed17ba001422f944f01460a84976828102b6485c1c28bef064a07ac9a4842f0a2206bc028415b8542513c9f6817902ee0de41bd86c102b607ac5f48be7035e143416f8dae82b70a840ad82db2129056e769813d009601460288e8281fb056c790405198ea363c67386c109d6102439b81550fc21ef425e80510a0a234c23584091a660b4c01d80fd03320e6c6ef41999b7a19846e540fd9bb619846f5405199ce014407e8e3d05ea11ec23b8de081fb1cdc3f0840905a60b340208df68097537c5d340058aee0a34061802b18b64fb41c8863b071a0de41bd817902ee00442b985250332001490b8385151a00640fe90970ec206bca50401980320ab2002c011051a14942b9802b071a030c0bb8179072218ec2bb8c5b27da06645ee837906f608543608341087613ac02580fd027a06bc14a91a3000a07aa0ccc6c117be2f9c23482630a190016140863b04f210ec0cc92ef08d2001464a836903ba056c0df8d951ce2061c7a5415b82ae056c71841bf837e00ec685820f22fe08a4108823903e906fe6a181bf1b8d08a6201840b1ff507d610887111cfe1d940fa87bf1eb611ec6d0420f9a16083c10882390357) (ReplayFast.packedGroup 6 0x41db8617157a01c40a28389012e33fc10080fc828b1a5c70e838b0abe085c01a860d0b0e16241cc92930a6e4ab48c983d302a24a0c62b89a9207626aa003c03500020edc34585890b1a1b7c9e280071a26089c652814502aa0e3c0c881ab99fe309c4478d048323183430a86170d220e548bd9293285e06ec0da8e0482ab063c1c58907128642a40a14145800200c41db860d0c2e051417093d519ce302467f8c27040244aa0a2c60d0c2e0e5c1cc838b19c5001e00083b70dbe4f142c6828d006a185c34b858907220e34003818f120e4d9411289430286010c78d811980860ddc29b80a1037604620a1c0010062339c0f58c0927b21ac2003c38d00020edc36f93c50b1a157c34a868b0c1a185c34b86910b121a0c0038389012e1444026804b29be0aec9b2918b25723294170827508764f5402c4007871a1b7c2af8217006a183430b85890b1a0ddc29b843b26ca0e6465282e3255a050c238919309d60f4c0a88145000e4f6414b41518b12261c9c89282828b00041db82f682871a449a08e0081fb0004202868b0d2a16242c58511009a09d4a2a859501f9018e30b860702d64eec199806280fb01f42868e53291103f600080312492057414a407184ce03f2031c39123460ab201ac063006a50942b78c6c806b00d41318062806b15cc0318071006a16048528c6c806b00041db80350c2a181c02a40fd992632e2031c03500c608cc2be803500c608cc038857f00eb00041db86150c0e11b410b8d2717fa30cc6978d2101c2137c0ac8441165a150429e815480c700d400083b70c2a181c2b9805588d214da01ac5890b160154292946d00e200041db861500ea03f4636809700fe1b742bc8217010611945108d91285e03cc01a93b700c503f62be805480eb15bc02a4063828a27a46468c190322313a01ac035111a306202ac0fd00aa006c9bd405581fa01fc00083b70c2a015403180f10afe3642031c0fd00aa1a540388097009a1a2c28880010062161c2c4804b0b023d4c0a18083098e4e942ca916d1a4e1c641168bf70bda01d40ba40558aee03f422c869500020edc038868b012e14442c4858b0d06012c10b808300c61b949e285370876021c02a905d013a05440a5806588e20fda02ac68b0d061b9407e8097009601c434a85110b12162c02a83f708e2394c09a8c0b00ca052a043c6950d161444000803d010e307462584df13dd04d68aa82750295015600083b7278a1a2c34186e500e201540a8406380e203f436f938b29720cfc03183430542093c9584063812e52e434a868b0a22020c2c4858b28aa116430a8e0d232a2af495c843b0b2a4e94000833f042e012c02686970b0e06ac70c944f1b1e100c02c822d0bda025c02586950d16144409a81ab289e018c66741ab8d2e0d149e58ad9159e174c56d4063812e013434b8e19289e018a07ec8b318da06ac42985cd0ae603f410b80710d16183430a86950b0e16242c593cd0a22515404184a10b2a4ab43928a03140227944fe89ff0c561bdc50c8264858b057467941ab8ae600041db86df278a03f49dd816b0d2a01c434585890b1a162c9e694d7025a14dc28880ff0876020c9b2915503560fdc238827502960744151cc87052b054c61e414b809a00041db93c5006239fc68f9287029509d601f803d187d06ae3068615094209d495694c681fb31b4345868318ba07d400083b700e2161c2c685730a6e10ec07e86e5278a01940a8828d0356323c9d493dd18424e7c5c8428d854224220d5d0dd27b2001c21d868b0d0607d40008071006216242c581ab2152394c60483f709d60a8c38c8d2b1a3e11ec60a41aba7b2001c024843b000200c430686150c2e1a442c6858b0142381401481ab09d604fc1518471255a30241718719073233fa0d5c1650355054600083b70d16183430a869516a2143442784a1000e4f6404192ad00b103f634180710d1614dc21d857318ba07d462c860d0c2a1a442c385890b161b7c9bb938b01fa0a0470282a102a20a34a44945508d611c427582a3190e321407382948547001c14bcc6b052b0004018871902aa00fc658428d8d161a5428681ab8106051a04dc09b07f6345a02cc001006201640d58d1e80b3000401880590fca1c5c26f8c370e7e30aa140c6970b0e1634a488ebe80e301c42b5855f0ac6159c140823304c731b43bd826325790a0600083b708ca1a443458683277a3484693840905024dec21c874b01590a06a178c17007632240ae8007000200c46368c332572137c07994b90e2e334c11f8d3084eb33cc6208c4519dd099e11b8231192101c6038855f18d901c6038817e84c74ddc42940718aa601c212bc6591105006e00d805d0259091e0bf92b72141090e36d8db10445026e204809a847334241548d15217a0832119d389191108be6ff8cdb1e8108ae0cf86610239054611e82371db101460288ea902a23c82114c2770711087620491310e6d08564018f9d1efa3d947f38eb91bf63f8c06c83d68423148c287420f84d647220bbc177034205e49ad83810d1e00620bbc50f009205da019d373006507e658b8541160107ae6038c7882ef4c540bb418981ea114a0bbc51100221a645f64135846e08f41188f548247057c0ab8e58809733740c4402b9e123c441178f0a800b00ac9d780048033143c0248be8802319fc3428510800b)) (q (ReplayFast.packedGroup 6 0x2e2c5e086b310a9035e06b94c481fb01fc6c540d7814614dc30794d50c4a1b0437b80d7006e02c40028833208e442441d87d30f02535407e8487085a000429984cd0dae407458640fd800a485c1c28b970c9a178446c85cd1726480c96d8a4a81af535431286f7107e1eac419910910761f4ca4a8487242e02c40008431172e4cb49108b0d15321bbc47e92f90c6e292c99a8b928147020c2af80a3298a035c5d18bc71412073435a854b28fa4c6c4238a590f1a03f40bf8ed681fb2e3450481cd1746497407e810681af020c06b8bb3143607341ee40d78106035c7998a0281af190c04b8f3317064894822939a8147020c06b80a30e3e2e2c5d08a07245e1e0c41a40a38e3e028a0d5c5452481035e041803729aa18942ff80d70c1d064600086ef0bb64be41cc417b924a15144cc409d813e0274495416b932a3cec4be415599f643420a2c553010504d60988133004a051204bc097026905465e4853f1769052e33a86690cde4c1a0a2c06f0791050e4ba864f21fd027604e89210a7a248a09acbb70a7e2f2a092ca030a7a282208ccb5b0a96279a083c74b15c503f609b83031d29035e37b90b1190502be0849262815b303c58b40a3a48214f42a28a00813f02744cb853f133d02762a2854b131d026e88b800101da383a04bc5452851021e80b90fe80fb2824501852b13bd01d6000831126aa23ca038d3171066405ca3e4065923e24a42e9892a80c73b3c0c98e8080b33504768405584aa2e02027d0cd1d190136058898c806f02c44fc40359df630b200dc65701ad005e32b821e802b365c77a400f83963492003c3ff18d100060268cf50036001c2bf868b0d06000437294d7001d0006003800101ee00d430a86950b0e16242c58253009a1db40378ea3001e4f349fd84370ad6519400a400f80021a0c34581f5009a013a000c00f00020edc003857708ca00d400b400f800e00041db86170c0e0134232803702d221440bd93cd055a00d4003868b0d2a15ac1c794b9001e085c697851103b6334c48382f1015d00de02680370dbe1a5c2c3858d068a095410582a1009f001c2b58074809b15dc00340378dbe001c9d08577275e00041db8465006a33940008587129625241de8946800f001c00dc0350a4a15bc2bc85631442005200bd3b7001f00042c3898913460ef44b54007800e003c00d885311f201b495e801b10a6001c2b98567001e00d447c824f009e185c3038017055a0a0467a401b803605ac95e800e8037001c01a85730dbe349c698888f1865005e04b8f53002e12fc00ac9731a5d003e003857318d9001e007885326ee01f495e807d001e214c003869721264e8400a82b115d64f4a00ac8530d2e424c9d093cb042e52e42e680350c2e161c2c4894b129a25444a7942712921a9432482eb219d003e0038cf500aa003c9dd816b000e005400083b70c2e181c232809b015a027c9f440158dbe185c003800f2776000401886070b1216349b28015055642a46738c0919e233dc65e8c970036198461140158b12163400793650abe03cc00a401b858a31f200ac6df277600041db868b0d2a16242c5801b279a14dc84d81070a2210ec21180650269003e00a800700e200d40008cf319e22fc40078c24802b00041db868b0d2a1a442c386070b12163434186df00fa018c1268d37197644e41b3936500e2025c13a80010062013401b809d0e221cd418d8007006a0edc3068697002a119407e942f010e063c9499332802b01c404b8275000200c4026809d0e221cd418d8695076e00d434585890b16157c2888059010e10ec051814b002a11c420940878c1a50bc914929301fe0e540928c2680b31a543458511009a01c434b85890b16474c29b843b029611c48e883f700b1018e03e86df006e001c34b906900fe085c00083b70c2a046412880f30e7642d495c8d910876157c043903f01fe018a043c0970d2a1a2c288804d00e21a5c34885890b1a1a0c8e9890710560264a6f8087013a462c02c41198d2e41a430b82bb284d01f60038c5c80c700d40008cf322923092003c00700c6214c9bb92bd00fa31b402ac60700020edc30a805480c701f40318006820f231415140fd806a000401886b1191101f600380350d161a54a6b885326ee52e49c5937b0136157c07e810700fa4d8a07ec6950c2a1a2c30685890b161444a2a84a112e631c204dc001076e18547cb8d9080e3000420184051a3d00de9ec93c6800f00041db868b0c2a181c341800703ea11a401b88530eda0fe429b8070806f00041db868b0d06001c0fa86df278a00dc038c0350002349c6908c33001e2ff201bc00700020edc30a86070d161a0c0fa8054800f185c3038007013631b4038885305020ab49d0838b006e3a5c680407180020edc0038c6d013634442c080350062183430b85890b1a162c36f93c526ca329403881b3031e154c2aa81b7009609d40a186b107ee0b8c440893c813700041db800708ca026c42994b9257231b204dc001076e001c232942f006a183430b85890b1a1b7c9e29365194a0b8c04d818f02864edc49f409b806a01c41cc8c60800f00041db86150c0e001c02a4071a3aa06aa003c55f00020edc01a86170d2e001c42982811c3a4e2c15080fd031e241c5ff8abd12860e2403881191ca6050ca44809a81fb001c42982810542173434b8e1d0abe) (ReplayFast.packedGroup 6 0x57c63b43699e0a159c780436398aa0ddc3bc4309861214fc4f0436193e20c9c56843598a4a51aa1aac90526ca1b921a8c6590cae41da1a7c3fd088247041e742fd8ac20bf21a1c04522ed0846a1f82110a2d0d06176860323b90cf6360822486731a7ca0c43378c461acc2e78e372606165a195cb3b06132cf41848b38864f1a8c37a86b7107220cc41f8793202e1eac1aa881303264102184d291108a1c2418492cf157d0c2619389d92522211438486b718362bcc4b3931b22d20c2451c43278106259a192c0710b010c860d0874a86131abc59a42ff83f60b7a141c83f0f5620ec3bb8283087e0e72177c4752205054617781511439002e06d847900150bf62ad807085d314f44e4415185d20542177c2e905de280217dc08305ef26c44c98989238e266a177c54b0a7a281a174c5450a962e82170c56f00e10a8e92582a2823316ec08c85bb111a14f42a289e4806b1364110803485bf1b045f3822485b7190c58f424b80d2092c9224119911a0462168c0cf05ba09d20c4c0ef232901c62b98070800300040c442cd80023d5a165c0011e550b160008e748587000476242b980024d52158c00105850a8e0008e46852f00041d642958002125a148c00105210a3e000828e851b00044bb428980023252140c0010f6d09d60008a6084cf0004445410d80020432132c0010f71098e00088fc84a30004144424d8002242a0b6c00102d908ce000944c845b000438d422980024be2113c0010671089600086d681030004040421f80021222029c00100a508660008336842f000416842018002427a0fcc00126cd07d600092fa8337000498041918002423a0c6c001244d05ae00092ca82c30004857410b8002042a095c0010255050e0008500820f000430f40fd80021a6a06bc393112243042ed94b481471894a1640718a6e01c4051899d1306267c9178833202e035c491910112860e140a140d7a3c243e441a89751332485c4c740a380e214dc06b89b3131603f44b180a312fa15048b290450e01028e4d984d1247a24a41c289410ca2028c4d782f1020e14f44ca921513561acc0b590f8820f1944839904e81fb262c4d9855f09a203f4771897c81fb26bc32180fd0a8a14f44948995070a48540fc89431356212417886b702c103f64d784d1020e48544d586b3237e205407e818d128503f600084310dde03f20c6d11d10921acc321819a820f26bc321931f132903f697c88fd126a18dc99a89a481af14dc03880d701fa157c35081070df2150481d897a820f471c3508107242a1be42a28065070a25e4765406580ca249a083d03b132503f607e89590cf648f4761891f12e20e1449d848b131103f62af80fd13022624312864321d625c490a89870d66041c2a2891f070a250c86382f102d705844244107a0a6447207ec6b509a614f496891bf0d461a7c4198949130a209c357892c81af01c402640ad86b60e8a051c5550aa605aa038c07101ae02b405185b31631028e0388537015a028c36080d7020e2dac32780fd1412001435681f514b22f1c87f90cb040103f629b80ad00e2028c06b810716d61b040e6854d23c2211c3c6855f1e7e2f1c000818f0dde2e341cc86b724ba4c6c5718a590d5a1b5c1c5874b0c761364986936b02fa2f7c16780fc820f1b0490b8bc3178e041c50481f9000a0e1442486ad03ea288c10c410780021acc377931b21f2296442692f90f56488455440ad80e2035c0518537031a02b4083884521ce1e5c80e8b0b23e22c0a083c70125222dd2056c0ad242e15440838849108a439c3cb8191070a25e435b91eb163a2c8c53f819b85e205820c8d01d13a9041e90b8107070a25e487f4107a1f2285a056c545020e02b4385884b24664784581418d8002028c360807101ae14dc0cd821f1092211c422884d0fa61e3487387ab031a064400286ad0dae13340fa8ee316ea080452141f580021b5c18886ef071607d20c8c9f723e227aa0c6d217031a1f4c3608191000a0e143568217231a086690b89790aa21f4c35b822502c22f541008a6282c3201c3c082190b6e058415c4225956e0804512421780020c44377838b0e963cac0bc8bee840318f410b875e832311c421d89f710f6286c50b864324ba273c0c889c105e618f4314875f0742199c1b0835f0baa080210fc19b01461b0403880d70a6e07e4000821f000a1b5c26692911dc62dd210fd291143507e690b90f925222f520cdc07101ae028c29b8545020e514c05641078a8a1b0490b8551020e211442590e70eae235c2668511039a066a083c545223a51cc5ea40ada92a48945ab407181ae028c29b810700e2087c0fc871f015907e6083821f090a1c7c0fc89d31612485c1c28b1d12f23b9a10fc21f0e3e281c5c5922f10661adc80b8c1321f2193c1138b68843f150438f821f044a089c5aa922f0d6e20cc60991090bf24fba113d217070a2e541a88ab0844b00143598649044a0e146098b54844b19243598c1318522a545c888bf0d5e292210fcebd13d220cc90b901721f2285210bc5cd06b651aa100c0e51cfd01c606b820100e22e2c105d26d245d080692080d683eb1d2c795817917cd07ae3568311045106ce36786a10bea17ec33a4107836615142a6810716d2174c5a94107a42e1c7c08341b38366485c920807116d22e2c0dbc64f1d9506ce9208071020f)))) (q (q (q (ReplayFast.packedGroup 6 0xb1e2e085cd2616253413dc6ad0ee20d62060c393083a09c436191b90b8e0fb4110802902f203040f593c905ca1a1c80a91a306b107c60f8899683e707c43578991132a1a7c81d41f1932a303c4ad41ef858e3baa0f0c57500e1061e986820c82072e740818b0d15aa18ac43092088207061c56a8103173a292c315920903e220cc2e69109190652545c28b5924724e32081cb9d0c561bbc56a81030c7609ac4c68005241227e441d8833100e4424a4a8b590452421c54c8b9b25922e5a0c3c3a713f1040e13d82a503e607841858b9d0c5a10ac46e86a706ba3a948e6883b107220cc41f87c10f1a44243d5832326fe040c0f784470886102c0708b9b0cc20e940c3882484f70fe41de81e108021fac38587b5107a09ec8e689b28803207c1fcc1f30b9a07844b7800513c210042a48c8316562cf491c83f888031fc43a8925887f32d242e78b4c84f7134464c4103820614ca0f9c1f312de00144f08b3304f6188c0f08b4f241220f43a7925883e707cc1fc43d58aa20f521fcc27b03c2263400289f9173a46644c643d58a4a4cf213dcb9b169a447c40087d5246e224a0f0cac115aa07840f9d11f251e1fe20f0cac115aa07843f6881e83c3163c56a8ae70c5a0ef421588b1116a1ffc3e092230886493c11d80e1081607cc0f087650e2209ec94787d083e707cc56a427b89a20ef4449815909c507ce32e8aee83c3078413d81f2867b1afc112424b899a0cf48f6412184d60484986824b04190efe1678398874f00144c642638862098a174c2e9074e272a174c54505d10a4e53f8a810e3e29f20b5c29302d50d862a8850c833f04740cf86611f4d0a961528b3085db149419242a5965e1c7c599426187a650fc152882c840f17ac10292be84072e3c1418b0709ce2e345c5862505062c1c1308a8f0c86506496791690cd219bc5688b870dfa291c92d9203040620544c182070b9a17a40418145285a0f8429284ad06490a0e4c183bf06220d8419c8a8f171a0f5452382ed04b618cc5c788bf0506490a1eacb8f077e1abc5c38b8d22d220cc80b833907f10efe5c786b706722a3c568800513e207341ae8e2886c3260c5c783bf000a0d821dfcb8f06722a3c1c58b8d07aa291a19ccb8f13060ce44f88005206a2e2c002838b148e1ab4041863d0b820d4e1ad83be8673260c5c586b726364a445238845109a1c243d583530d5e2e1c19c8b8c86c30d845c6435395a200141ae900313e10c3e15a8398840f0d8435b8353160e10341878a47040e50745c4435386c21ab435b89f10d5e291c20090ff1e6a211c336866f0f261f5c1a98b8908262dec4f78137223213dc2d885c11715104e209835b0d8214945c586e50b9a1702209c63d17150d4e32b916724221afc109822506a644641ad8b7b09f23d8a206cb8d0dfa10063218b8a87f3440454741618c26182c077816085c315c417043e58abe15cc2bb856f06490ede022818c8087010c1db4269808609a2192c04306490bf602182fc85bf010c16f42ff80860bfa038c04300e10b8602182e083d7010c0f5430d80860c320eec04303b90f860218c0487bf010c76343dd808636d21ebc0431a190a260218288878b010c62843c38086155a1d9c04307890cbe021832e8687010c5fb431580860c52182c043280d09de021872083cf010c886406180862fca02fc04317cd0176021827680b7010c1d9404980862f82022c04317bd00a601480438086012418281e7094601141e183e100ba016c02f80610686020c437887d10fe52a443a434387c20f0c43b80450105079e1e1805d00b6017c03081e710fe05141f041e787c205141e18871078601144398875238e21f2022c3c3009201141eb887703ce0d0c28741e787ae45b41e1805d00be016c03083d710fe0f742b1856f03ce3c121eec30507c90f5e2a983de86870f0c43e862500ba016c02f80610aa221fc43a90eb10dd0c161eb83c310fa0c1402e805f00b6018443f864310ea52a443784bf10da14ac1a18872860b0f0c1f08877028a0f0c43b83050afe4fb2182c30522da0f5e1f0834301050c162bf83050786017402d805f00c20f5c435887d10ea121443f43d787c2010c022814503810c161828043008a07041e183d710d20f0c43b805d00b6017c030887d0d4640ec43f43d7808601140e083c310ee016c02f874b10ce0c1c17985731dd10c161f0805b00be0f5c002839301560c141fc855d1dd10f5e1e1805d00b6017c030887f078621dc3218539095a51f442488450fa61c2486188670e9621a4967887c87870f0c1ee8043008a0f5c20044079b521f9c1bb8d6487bb0f741e1c05d00b60f0a1eec18f008601141ee440382da424a0c9c1931b8510062af8c5487f7190c71243438af2159c1a143f9910a2254176889c87ef439c9a743eb8dc2360a1f2c5511df50f8642f885d10ca4a4442287090b3e215a1efc049008a1d821eed16d0e490f5e0c7916c879f1aec3b943cd8d82234a0dfc1bf29450efe2e68358876f1ab418a80fc84db0fbc90842698c76041c1368268832318ec0c843b5a5860b32189c4410625023e79c8d671d6d0206040808e875f1fb4424884285870b0c3048296875b313448e899f0a8625fa1d4c00512850106020803107f61ac21d3cad70a962b920cec10f033a477a1b7c053207d0b560e181c1212a0b5416e816a86db) (ReplayFast.packedGroup 6 0x4fd2065c5410cbd03260098e5c81774dd47b6406f81da0a5202fc6850519010e94991c905c5004e0098ef8805f0c5402182cb00bd00766df8f2e8027004c63781f503523b540dd8e85029e00f40de90a9000a1d2c0c7942f072a230c81e82d71c720b5477480e31dba38bc77e81dd1e0208c407f831d01061d0c094401380260074002802f1daa3bd41998eef1df23324742839b1dd203b41a68e1f1db900be017801d8026336403780131dea00741998eef1daa0e6c77480ed0592032400f8cac80df004c77a801d06663bbc90280e8803b004c9028e8500de00748cf8eef0176004c037801d233e3bbc00f8ed5195a0e6c774406f802604c40b68efd03be0ee4009802518de032c24f8133026a01bc97188d48197032c009416d83be0ee47808ed502da3c0c0098d5d01ba481474281fd0197032c033813283fb11c424d8eff09e20d3a0efc01301fe48140ef816d802631bc0b641df9c423c147428f0309de09cc3a385810fca1fbc4738efe835b124c13a8161043d05b6363816c82831a243498510826f3df475c834d1f7103563468218805f06a477c40139c4e357408d8091002600bc77c407781d60694a04402f9b5206a413d4013826e046c0488da91b6e3be400981411d0a00bca1b80771e0615ec72e85651e0901de08d80911b52004c77c81411d0a01dc08d80911b52004c77c81411d0a05bc77a87fb1db636dc06a8137105e1d0c92a86df1e0d05060d3821a80ef046c0488da909de519a017c14d1df2046c0488da9002605bc77a87fb1db636dc01d81370e5644ec3a0882f005e3c0c27781df1e0a3c040d6840927f64b9411b8ee8805f046c048857d1b51004e08d80911b523be46db8eef005e4ed474280130e5605042be8f028027046c0488ef91b5207f40d68f05000a3bbc01793b51d0a0d3476e8db700ee035409b80b5286e0ad472e82430026091477441fd8122046c7778da91df200bc9da8e851b6e04dc0ed81711e06050439582f882830d3476e80d5007604dc01687410eb220bc44d827c805f024408d8eef02ae36a477a8ef91b6e01dc06a803b026e00b407b80f91dd23c040ec802f050e3b740fe82b724d623d4275872b02821c5478183fd09fe3bfa143c11b01223bd477c802f1e02055c6db80d5007604dc01682f90e5644ec38a87c9050e3d641fe8f071d0a3c0c77f84ff0a0d0be66db807701aa0c3c05a428782ae035401d8137005a1d0438a87c9105e0ff413ec27d1e0d04de1438db701aa04da143c18f0236024413dcda901d605cc0ed907f02c63bbc742834d1dba30bc77c4137831e046c0488da91b6e04dc78185651e0a065c742852524d504de08d80911b6e01dc01d8da9026e063c77c814105f23a120a0c11b012236a40b9941302b200b40b1821b02821b649fd8eef004a3c04774823d031609ec1a38f070e3a137c77e83c9258e10ec1438eda826f13ac0c7813724d63a1217cc09102360cd46db427d9dfe13ac283402f9b5208f411b8eef25b23b6a009c11b012236a42bd8f030026065c017401380263b7403b80d5029a077c3a1873d0e5a02d4a1b82b508e21b6c76d823724aa226478383ff18063bfa0efc11b012236a441784ef005f15a4782401380ee035408d80911dea36a4080814d005a00f411882b7069a3bbc0b7834111ea1cac39787290ece1c543c3871d0ff63b6c143827d03be2814017918f05f2004c1dd86a7096a10a43e143418122046c19acda9032e519a140c2bb03b5002e1fe800a847714940b3421b850201a483f402f83be00bc118803f01b208ec3b187850f421d9c3b78a050ba2086a11dc23b01b20adc3b182f886470cd48d8427b82b200b42048ce884a74aec47b41e784a6079a130ccfb060d0526321864516f1040e0818b92809f013c948814904f621148738709237647c44ce414984f6262c8768982809f098413d86450c4e26cc4c686a121a646ec02786cd134e20ec2e689370f82052466642e5844a0e5a027c627009e46ea163c98d016624b20f0c56d03c10af649880b3133d09ee4be897f2522211438491bb12e10986257897f1bf2189ca2f40b38166211494840b38dc602cc4ca8643263e2672060c63704c502ce17985c10b9a02cc06085cf21f221343d5864310921f4c86184ad04c225f44d286ab06b20d6c1d181cb0aa20bb2130c0c121f221343d585c10b9a18a417990fb073a1a741ad8358818302cc2e085cd05e6190c060827b0aa209841d0839d03960d6c1768359095a1a7436642618c861e943d18709202e52648cb40c1816617042e680c10d6e25c41d68975236a09ea060c0b30b82173431482f304f2190c0c79291109221143bb87810f2e0984163923922b6255c060894304b60af44ba834104f50b1e16382618aa64a4442487d3108a1e5c403915b0b82173c32190c3095a1c248738781016646cc4a1826112ea25c460f897c84c3031c51e84a30ed20f4c9098213112209844af427b92fa48e44d540b384f6250c059806504f20c0432186e90aa60b94424929085cb096c31482f30f021f4c15e90c308ea11ec66a91028167478485680b284f709ec03286290a9a17042e686430d6e4c2c3b883590d3a1ab48e1895084f709ec36085c10b9a190c87f88450f2e456c0ff85250ee21b9213dc39304f217042e6827b072246743b8852526f109ee2e085cd04f5)) (q (ReplayFast.packedGroup 6 0x21e12d87810c5e11d4a3d401585e6005432183a1010e1e8a00ac14b01660f94179827903963bd47c8801502124054096414b829609e41c8414b8d5a1c7c17986290c7a1adc1ad8e370166173498d83591422020c059404f809e0a9209bc54107f504ce059892e82630bcc3218849109a1f4c3d590c30ebe0e841ce840b01ca09043e3409d831e152c2a2809c8257150c2a28486824f1bd437b866d0cde17d42f98372824714942a98c30820748140879265012503e60098dc881c71ab419680fc8193119ca1f40c38d8e1b8420140a792d2013c4cd40818cb20202050c55107de149478c84a30a1e4bcc19240978f6602143f7850e80c344141d240578d5a1b9435f81e8808336dc0cb8e84806704cc2be800503b603e4075941302e60c1402093fb006615dc0028fc107320ad42b58faf1fb23e44091823d1fa637c46c38fcf081211ec6914033806615dc2b58f0518b63f92019c5770afa00140ed80f901d6034ca098173060a01049fd839100ae316c0ce80330046088c09b40579dde015c030815080af3bbc29c86c1225a015c84b932b075618dc7b18e2307e5018608c847102623c047748f0300c2102411e82f11a463572030c15f02ae39da02bcd4b02623c0477480c91dfa3c0c01d823d080a057c189871709be3532021c6051e6d0106002828080733f940cb8dfa801f15f41358041001e069c0bb81a9072600e43a58005070e001c18c92eb01e2015c31d828912860aac0f180431be625cca5081d728564de202bc26b0082003c0d38177035200e43a58005070e0c64347868725d6001c07886ef00ae15fc4b980a701861da43ec802100860184a2a86e480af0f947ec40478c1e02c4081404382de1462020c57704d600e41c386990d1e0c648ef800701e2076c0b88511282605cc37781f50d0e1d2c09592eb0082083499290630c7600841e8857f01860fc4021404184d600e41c38687000e1bbc3a5868f025603c40ed81710d320c648ef85112826003c9758639055615fc31c81f50082029c14b802103c60f24093839907ae010e0df8119008e006a020c0a1076500e6007800701e24ed40d081db02e20e6498886ef04ca09aca138f6f18fe23cc2bb80390afe18441a8850f0c76098c08c8fd8807303c40ed8171008600e47b1905c801f001c93886ef04ca03c4135942702b6176c03f91d3063205f4002894300ae15dc4014007800e09ac67e8d151a12003c0208525010614dc2be85790dc225cc25388c11e5e06d44784041800e1b84020400f800e15f400383eb04d6454c67e80070a4a025c0a58151083215f417086e10dba15e45af8d2d1156198400740418afa360a003c04104d6454c15481e50702038c1c381a1000e33f468a8d090dde202c653941301d6129c15c83e5099a438c1e58399025e061c7228e79201e3ff426f82a4830f061c93e83390a8a278a0c3c54d0a82281c50485d3050504bea6d860f01622e7424a869f1159038e00383248083001c07180410649038e154935b0bb6038c8e94041825e0684020412f855209ac975874b070e038e11c824f26f10106020874b214a23ca020c2a922a600e60b9818680372b0c5aa8b5703aa2d62003c57f003609ac67e8d0922a60aa401c842f0082001c360850d044a14441ed904b252601c43f3812e800f006c1549153007210bc0208d0900363bac071826b00724de41c384c310b601c4154838103120abc66b8399252601e4871817d086a04243f38006831306d41c986db00e2020c097d4831285038e135801b00724de41c083871a12454c15480e3010625cc6c140e3885e06241cc929300830d2419e905c80730aa48a98d0904d633f400d807103ca0e1c1c0879d00721bbc15c826712020c8c3f3804b01c60d9c1e2816112e6127492584db05ee06d41d8804105ea3ea2071c0710552454c1358cfd03ca342400d8387070200e436a86ef05721b2468a83490576537c77584cb231612ac0da924a80731bbc0f282b9099a09ac1c383810f3a1d841e983db203e04bc3f3804d0f1601940bc839305fe1b6c4a186b7220205b47758849108e201c01c83cf1341006e154826b22a6093c20f85ed0d7e15fc68486ef0da207f434c8381070e014c00d8179036a0e4c36d920d076200a40fd8005128601c4a41401b8dde454c154824f083e09ac2f686bf1a2a33f436881fd0d320e1c02983810dbe006c479924b01c65114096401ba2a60aa4127841f04d617b435f8cfd03fa1a641c08d09069208e472f83db00360e620fec24f0dde08941da414b82960c245a141259f623a9c0cb8de6812f025c0928a1e83ef23cc0bf414b8656152c29e89da800f396c7e98eb31f9649f400340dd807a3462020cf511ffa366c3c5900501ba010204ecba3174a1adc5d28151013a451c5d2864313f618940a58b0f0d461a7c1748b9f0d5e4c6c0efc1df03ee15142a58a4c83ef296c29f8a5283bf270c4dd853d137107762e78e36837b02cc49841bb87de14943fa416d92a205b4350894882db253c81d895282c325b402789ae81bf037c06c81f681bf377406f8d3e829f03d416141358d82084203ac6ef00e9024e04987e680df127c0374131802636da06ac68501a90206116808082531a4c13440ed8bfa08d202fc69300bd03a630d816081c748e487b824907de149432a84ab05ae088c361912d00ce) (ReplayFast.packedGroup 6 0xfc0c081b118dd00fe00280b1009248bc41f87ab01ae0024419901721f20f9441c87b50d5a1494360855309d61a84048811b044e4f341ac876102460144266832909ca13a4202851f0fc202d41af86b7007e17c4853834b03a63a4a01fc03f007a23fc2df8e9a816b3ebc7558f23073a0cec01e81d3196e429a048c553000a02c4024922f107e1eac06b800905da12b41f2883b0f82149427580bd06b61b7c1b28367073e0e741a183c503a6074405a86310892036c3ce8f071b523c0c0488427088a239206dc2ed0a4a13ac3b0813508220f6c08e885901ba08fc0c58258817b00143568359017a04f429340bd8aa60bb42928277017a06c46d48eef1dd2094c06d40bd8aa60bb413b80050a4a1d84091928109ae09541a2848d0686053c96380bd1af2036e1cd849081af0014024922f107e1eac1f286ad0a4a1b042758fc11a063f8c06b81cb0afe066c1d0839f1fc2399411e815f01ce1024016821d05a64e6447240d79a061ab429286c10aa60bb406b83591182148413b8027027a04ec6dc40d786ca0d9ca6b80e30686105c06d40b580922cfc7618b2880932f6c5e3804914362e6435b86fe8093035c59180b503ba0f94024855307263f9206bc0b517b601245e380d7143609bc9198b75057e0e145a540d797b60dc45e340b580922f6c55b9231108a439c0248bc7244a2e62024cbc700922dd42a08bda80932f1c5ed8545143607a45ed81dd0a4a1b041f28bc70a8a286c29c86ad01ae2c8c0f282ed119602d426184c516962f541ef863506b2299c2e68c81250620dc55b83d304261d841b094471c5e044c02441e583ba15fc01a91eb17aa210442690f881af2f6c35b81dd178e151450d802714ce07940e581d904be035c55b41e5978e2f6c2a28a1b03ba009c53389af0a4a0f9429c82ed119602d42628b4b17aa035c7bf8ab683bb07740f28a1a83d300144d741e5810626ba0eec1dd17b5078e05f84c50ed107765e38bb30a9626bc0e684b709321d542fc83f681371494038406f80de026a0edc1a7138106de4f689e90e3e27aa051c0a3036e076c76189e283b7028c0db86a11d8640ec4f441b7840606dc4f340a38146076c87c88450e123af2051d239242e00d42e684ad1d7a20ec3ff87d304da028c4fa8a0f223e27720edc9f30d6e1a848a38a14807300e475c41bf83d60e0a0d5c2510522001a0d3c1a7299206ac10185d314ad06a61c782250721069e4e189bb096626e476189b50d6e069c4de8649182626da0d3c6b704da26fc52e869f228d04a600281528143030c1924027804e1b04050404589b20114094404180823c120c9ced51d3a3c120c3c6250c4626920b2c69f0d4226120a9c153136626bc60d80b882a702e460780b9103626c205cc963017225844ae89572952259205cc15303e2259405c896282a725940a98035163a1acc4b189610aa2149419281ff03aa05b44ae816500ca3b944ac41658aa21b0429281d902b60f7c37285cd02c9054e4b281ff12c612b426284c312c2054c0f885250d820754948816d10920f7c3e986e50b9a028a0a9c96512c2190c25f89550a5625720a6c72506ee1e22050c6ef0716007a01ac035014104e657c8af70e3e2bd207cca3321d628c206cc0d901f1047e2928082820b0c842ed4101832e064a068c27101a1018e0318ef681ff02cc49a40e59ada16c46ba40db9fc63f7c26f8e6481970c6401440b785320ac2006c00d1d62053472c400d82a60a2a004c1a9034e06840c7856b0aee15f42bf8e851b6e3c0c7808f0501b611ec204815309de003439b80090e4e1f6a05ac1bb0a4a43dc91c813d064a09241e2400b87ca3c12001c553036a000c0058539006e082c065400b93f2080c76189f68007154c001817f036a15444f3818713d5000e001856b05fa3b52001c55305fa004c0da85670ac6154429c836900061424902800b1dfe3c0c6db8e2708f2138426e89e713d627b4468902c800713ac29c855305fa158c0da83691d0a3c0c6a280e5002636dc00180b1023e44ec39e81390012041435b80b7016a14d4a4f8a08800703947818ef51d0a10248a5800301fe0404713941506be3bba005c01309d6142477f8f0107fa3c0c6db815d0a36002c3f041b5836a15ac17e9440836b154c0bf856b05fa040c2a9817f0ad6154417e81ad02fe4ab49318109012506b61b18d64834b11740094189802631520c3c5510aa614e40c390d90de21c2c41e91f5104e45a40d28189139906962a98a0e83131abc4df418793da10b4298870b107a47d4413916913a2270c3578a128197154c5048a1f0aa2032c4f5403587aa43dc1f78551006905be26b86850a1e1694a35416582ca1f641e983ef25062c720b2c1cb034a031c0dd8293163a0bc42c8415b8a460f8ca2d81a50a1d055e03583f4829705941194133835a0b42087c26702f902261cb8ef88033008c0be810f0031009e3a5817905bd007e013801f005d021e099899680034a94000407b8d66077200ac2b507ca0054043827906020b0417986290c864a4435b88491c6e1f4c05990c32636176412d86430dd21e04900947b01b601ec05b872b0e621eb43e78753087610a421e83d91f4602247d0408784b6160c31486430dd2021c4e38817102a203c80b915728fa11f4a3d408784b6160c31486430dd2021c424947d08e611ec407877d0f29))) (q (q (ReplayFast.packedGroup 6 0xc9201bc0a500f607d40f0807921e236a40b68043014e04cc30280a9070e01449a08391051e0a7401b831f015b0e6c777405183c20142054c07b00f2010c053801502220dd403140a7a4ae0162052c1f5002a0f946d481530e9600fc043804d058e1ad407f8ee5037901467108014809f245c1c480438c261874068827101d21282014c1011b5a0654747401d816e0ddc01f826b000e0abc67e915305520074052804307321afc1a482e5099a00a42b3853908d6129402880a702c204bc16d804e814b4174021c043073100761bb808507ca1bbc087801c81431514193899c8137443c2ac400f802a15640078788812b0e2c2b58105001e41449fd816911e5023e03f8015014a04548ea82cd011e3a84330822e80b301640e1801480fb3f4c6c38fcb1cb637c42798eb280f704a40bf838d1de204a41cb406582c600ca028c0030ab100de7308e48804b154c1764017802a005c1ca809106020bc401b4017802a0e4c012801700a2020c05c405187260194028807b070a0f0c26184c502722c7432086250d5a0f7c1ac85cd0cc6205c40a8709202e46ec87c8b0c80f701941c9862500fa189403d82f30cd21a845868203026e2bea03ec0f9146d01ee36686430b09019625680518aa600241764025802e1ab400a94c50c8600941c98a350c520bcc35b92911c6e212442685cd0fa61eac86184ad00a2154c1768359039602b2028c015298a020c07f402587ca46341808025006f0f947c883771dd100961c78f90802f005c179801704ba18a440d836b004a0e548ad879b0eee0a1401b8b4f012a054a01bc015070a183c0a48b79085a03b44704025802e190c7c440179036306c53540019dea36a40b582a70001005600a803f0e3e00da00ac03f13ee287c35b90c7002a273c1ae830b108e1e3491a8064802b287c35b90c710921f4c3ff80251422188c05089f7002e01ec50b80150b9a1d7c028407b8c464cd42e7805183b6165c88f81ed20c2277a00ac017002a028418886ad143e009437786bf0cae00a4775874b138241ac31e835b068a1b9408593f8802b00940508a1f073227142ed8015138100a637786bf0d5a014c18880fd0cae194c77583b1044200a402d8c73249647540a188e3035622da00bc0a106221ab450f86b7004a284431182eb00f638dc50b85cd0d7e01442ed89c1060240541388017233a0e24a34944b01664af4151809b22e501461cc82cf03dd009601f80b51382287c32186b7218e21243e990c3095a0bcc3148e370b9a201c3c080bd142e120c4e28025042641742db92bf25820f4c302860913be11840db84a50942521c16b82fd1f39009650f86b7007e431c42290e7004a06dc4fb91f1141100960128a1f0d6e00fc86388490f0202d44e080bd142e120c4e286430fa6430c25682f30c5238dc050805104ae03044e082f3143e21ec43c89df24c2039404a813080a302d401f89c1143e4c2c4e786b70c86431c42487d3218612b43c080bd142e120c4e280a1004a01442518a0900fa1d744ef407d943e00fc32185510a56280a028d015062220c495e8154804b287c35b803f218e212405a89c1017a0bcc3148e370c861f4c2e6930b139e1ab40658051004200941f4832f00f9014650f86b7007e431c4248781016a270405e8a17090627143e9930b139e1ab417986291c6e173406586590c86430c25680a106221bbc02882250d8243bc1e385a7017e277c021926107ca2d7a028ca1f0d6e00fc86388490f0202d44e080bd142e120c4e287d32616273c35682f30c5238dc2e680cb0cb202841388643218612b418886ef0d1a014405480bf081e235205fc6ad0b4e16ac304940b040a129c183814302ad02a632c83e505c6085c062849b017e18dc05489df16be04d493c40cb836e41dc230874d13bd02f601f80b51382287c32186b7218e21243e990c305e618a471b85cd0f021ba405e8c671cce0e644e28301036e1e5466182ee817b16bc50f86b7007e431c42687ab108e1e4c05a89c105e6163c10983571382287c32186b7218e21243e990c3109a1eac17986291c6e21ec43c80b30c7a0e841af81d3056502d605086af139e019405a878d24ba27da05aca1f108e4a4401f40a1807e275460d8a1e8123193405a83a9014202444a140a18c9a00fc948889f11420ea405e83110dde28948c688490fa6190c86184ad109a1eac0c78131074205140e580a0817b19344a1838b0d5a00fc05a8a25231a1adc314863d1c6e0d4c04140b58e3e00fa058c317019501ee311807a8147130c0ad405f8d260352028c69900bd00c6018871880931b0413f403fa9aa00fc35b80510a8a47e40244091804e020a01fc0490146535405a8083000a024401f8b550d6e02c402880270496292445f8827152a20cc1c291090b322cba05ac03f131102c6058803f161102c6028804910c2049a051c03f13e9024602880491d865352028c203007f012404886b700a200fc0c786a102a248742f78c128123014401f8049176a2f240d18aef05ee49643a48c8280a302c4024803f1e2e063c35086f51066405c8f090f913362da45e081b5039a06cc292803507de2c5c0f0857f0a1e040c76a403f809200fc02880a3016101465008049143a12cc503403f80920bec02486a1007e26c437a899b10663b0c80b897b21f244044d483c3128500fe2a983e501ae) (ReplayFast.packedGroup 6 0x99c72a401f804a0004001830316fa00541f2801f04ce05fc0be926300fe101a00fc0250002000c18185630ace2df401983e502ea007c011802b067e4ae4107944f053e026c08681e7077e4de48e9402b80460094000800306062df400a803307ca1f9c2038c7b00de0a744544023804a00041f283970045007e012800100060c0c2b1817507ca00ac00f8023809e45ca00fc0250002000c181856716fa00541f2803506f6007c203924b011d007e00080250056158c5be803307ca46ac042801f28061b44362830d00460d5201ac0250002000c181856716fa00541f287e703ea0142015c56723aa010a012c001002a0f940c483e50002002c2b38f0100663bd46d48003004a00ac107803506ea013477486610dde140c1668f06806b011400a402b80020f94044402587ca36a400081f5255a1bbc94b8ef880030f9400080130002020c0a28005006606bc012811f00750006024804b010600cc0028145004a047c01d813f207e0f9477a91211dd240c401a82a1038a094c2758c6f00020b6402a802b015a0f9404184eb004a0124129804b006600140a2811f007604fc81f8ef5224200d415081c5206231bc00082d91dd201540158f0302ba4a3436f83df1e0e104473e8426805739a47198f43198a00ac0ac803080ab379406c404b810605140028025004e503c01a404987ca36a40418145000a00cc012811f007606c48b9403b8d5a143c940841107be0d640ba8054806700cc07a83e50afe159c07780490af2020c03584c91b5201643fe83c91a964b842758d89007603ec6bc82590fce1314069838f00b606c41ca804b0a1e45d4213907b2322367202dc03301ea0f942bf917280b30f94019857f01ea024a024c093004100ce03383e500b201942be856b03b203dc0758033007a00540058b7d2266008c0348fd911e601d413386df00b605f41238399009204643b0812b0192067c1014069801600541f291d500710196031805907ca36a43f391d522e5016603383e501e2016403180150016000c0a3818880b303c402c8063828a0bb4041405980d601a40338d0701e603c400a8b7d226605fc02883770052023c001924a80a31e240218dec809f01fc03d8185062a38741ee404d81e60a6c13083908093078c04040019b5200041624035831e005c61a402f829a00a200fc01d03ea0ee46aa401d807e013c024801d005e007c00a804d28e2211438481530166506401a86af02c900be4cb81f3010d007e02686b707ca190c024815306221bbc0278625005e40d40618943218a21243e9801f012a02ac2c084ad138d007e00e801f009d00be00e8153009e01241c5801f810e0b1c8e382bc803b054c026801d0092013c3128027058e1a840e7401d82a6013402486c10dde089426b80b3006a1d2c04a85db0716007c017805b119e0e6403f801c809f054c4d980ff00921abc0c383110dde0e2c06185db04d60254027894313664a4442487d3138e12b49a58324809f26cc024827101fe4a441c586af109226943ff804f02c218ec02889ab066e262a028c74b0dde1ab499b86570d7e014c1db404f93664a4442290e700b203fa024c07b009e26cc028894300924a444ce884521ce01644be91f1131501664ce86ef045225b440f898a80a3191c0b68f5f0099012602780ff136501161c481111945010e01f800303720bf4925804316fa00541cb837d059a0ae47ed80451b76386a022c1b905fa040c1cb404385fa06e45be81f5015e1f9a00dc01b008315dc7e0401b81ee329c0d082e703ee15ac0d0817328d2068403d837f06fa4fec0b880f705ce504c9da8099007e1c3470f801b059e010200dc1a1004603dc6538099276a005409293fb02e20b9c175870d1c3e0b3c00d81191ef60d3475a401b809230c4737801106b2319c1f29097008e01142e68b450a2a49f43e98203075e006a020c02300f62df400a82292572010c08381210082016c1e640438ed207846f88eb3032e3f62020cb7d045201ec083812118ce351c83e81e100fa3f6201ec17f001500860bf8020805300a46fe4037806e15dc02c40379fca00dc00a81c900b2072c01e808302a625cc0638091007e2c843d190172522013201ec059006e00540eb81c909d614940c086c1040200f403d831b1d72004c2768e64807b0044940805d071100de0c7800a806b069c49a400b801600dc010857d07ca15fc02081f500ee336445380430a1e0f4c27583e50026389c7778f011d0a3c0c6ae83ad009a00b401e80e1006a05ec1b6928280870054009809e8083005402183e50081010e010803702c6010c356823280870054032816d01420132010c021006f1bbc1cb8c62804300dc010801500e2064a01bc015004208ec3924021802a0084902803700a2018c021824d0d8e0892031c74b24e5014600a8021240a01c4710404f82da07540264037804248141cb8058804307d4010803700e236a40a940378a4a00da010c05103c2005471080370a4a00dc02881f503c236a425680630042013c099803f0c421b04026850d0c861a140a583590b9a33b2010c50b03f21fbc24781bf0042033c16b82dd0b7a1b448fe4063a1e20054343868f0d320c641888917234e05b402687ef091e028401080cf0b7a195c1ed818d0a4206a46c1405185da00da021c39100c500de01b801507ca388201bc03702ce)) (q (ReplayFast.packedGroup 5 0x159c00593cd0381001e0018007000a018a003c005000248141f281890029001600180010ad605a4005808300be4f34091400380024294002800301060004084801506060f940be808503590016001808302fd000e00093cd0006000408480730d8214943b081810d5a4ba40968227064a01b41ac8007031e0014a2283db026a06ec0e380bb2106005a003c0150042025c01740058002000c0c086c1044e1494618810925d20c9425f816f09ae1d8403986ad06b2123409683e5031e00146dc92e1072a0edc00b4005831e009c80a80170f5e5292000c033000215f42b58007001a001404186ad0d82003c004819d02820dba004c001001a002400883e50002003404184eb000e15ac2be857f00320a6c150803700ee39947f18fe11eca3e746fd802d02b2102411b80e7033100661f28fc0802300cc0008007001a001400783e5031e0e3c00b8fc0801f063c082820f06220f0400b8388801b0004003856b0afa15fc019800b007a504c87187cd16fa0f04988807f04ca083c0be811718620644251800d23aa006c007400d8002001c2b5800b0f9a2df413283e500720052003c01f000215ac003800d010601a40068083000215ac0058b7d000e00f41bc924b059a0dec8ea83e521c600cc83f941302e600542be88e908ba196446a801107223334023809d1fc9004604a80572802500a006c007003e000400680090002007c003800d000a15ac2be80110066075c28786c12502008c5c0835906620f941f080a3034a0f9c61884d90392006413c802725c2060c1aa8025053a085200cc0330002007c003800d03ae15ac2be850f0d824a04002802317020f942bf8019026a30c4266946900524c5c4199109033e080c2cc82a4805300042be86c10ad6007c9408007001a0014011946907c2028c01981d70a1e2e041f2857f003204d461884cd298a00a411582031dc62d5a014cfa51f4e5082012c001003e001c006856b07ca00cc2bf857d0a1e00140eb80190d824a0401183e1014606940e4801117020d64198835b026a05e4045838f055a0bac012802918365312014c1cb00c24c5a012c57f0bc604e2011c2551a2500662378467212e33843048206801b1b042b5857d07ca0054005801923aa021401c4007803e00042b5857d0afe00cc1f28fd900461bbc0068ef50036001c7c8802509d60044360850f25020174029817702fa41fc986808d010a0d648498faf0192033406f8fc71fa6082465a8030804b020c17981de804700042b5803d0012010200fc001033a00cc9da83e51df100061f28001003e00840498001003e008401290e316fa005403f81f50f9a05f405887890052) (ReplayFast.packedGroup 0 0x3a00fc1f28003002600140018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30029 : (runProg 6 (evenMask 217) (s30029,get4 s30029 0) p30029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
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
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h27 h30 h31 h32 h46 h64 h78 h91 h96 h106 h109 h112 h124 h128
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s30029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R Z7819 u46 46),(R u1 Z4 1)⟩,⟨Z901,(R Z5025 u120 120),Z901,Z901⟩,⟨(R u4 Z1828 4),Z6022,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7009,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4119 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1097 u30 30),(R Z5234 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1998,Z6318,Z1998,Z1998⟩,⟨(R u121 Z2931 121),(R (R Z7178 u13 13) u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4701 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5538 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2226,(R (R Z6586 u31 31) u46 46),Z2226,Z2226⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7384 u13 13) u46 46),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4859 u78 78) u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1495,(R (R Z5757 u106 106) u120 120),Z1495,Z1495⟩,⟨(R u112 Z2502 112),Z6836,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3540,(R Z7634 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z5064,Z956,Z956⟩,⟨(R u68 Z1864 68),Z6110,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R (R Z7058 u13 13) u30 30),Z2753,Z2753⟩⟩,⟨⟨Z264,(R Z4247 u126 126),Z264,Z264⟩,⟨Z1119,(R Z5284 u127 127),Z1119,Z1119⟩,⟨Z2024,(R Z6388 u46 46),Z2024,Z2024⟩,⟨(R u57 Z2952 57),(R Z7229 u31 31),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z456,(R Z4742 u78 78),Z456,Z456⟩,⟨(R Z1309 u30 30),(R Z5580 u127 127),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z6658 u46 46),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3376,Z7439,Z3376,Z3376⟩⟩,⟨⟨Z734,(R Z4889 u78 78),Z734,Z734⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5792 u109 109) u120 120),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2601,Z6896,Z2601,Z2601⟩,⟨Z3613,(R Z7663 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z5140 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R Z6194 u30 30),Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z7096,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z321,(R Z4499 u120 120),Z321,Z321⟩,⟨(R Z1155 u31 31),(R Z5362 u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2060,(R Z6456 u30 30),Z2060,Z2060⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7275,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4782 u78 78) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1336,(R (R Z5685 u109 109) u126 126),Z1336,Z1336⟩,⟨Z2415,Z6725,Z2415,Z2415⟩,⟨Z3425,(R Z7459 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z753,(R Z4919 u126 126),Z753,Z753⟩,⟨Z1736,(R (R Z5828 u109 109) u120 120),Z1736,Z1736⟩,⟨Z2658,(R Z6936 u30 30),Z2658,Z2658⟩,⟨Z3675,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4045 u78 78) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z5182 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R (R Z6258 u13 13) u31 31),Z1969,Z1969⟩,⟨Z2878,(R Z7139 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),(R Z4613 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,(R (R Z5393 u109 109) u120 120),Z1177,Z1177⟩,⟨Z2152,Z6510,Z2152,Z2152⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7334 u13 13) u31 31),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4822 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5721 u120 120),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u112 Z2484 112),(R Z6777 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3472,Z7520,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R Z5001 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5962,Z1793,Z1793⟩,⟨(R Z2692 u60 60),Z6975,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3729,(R (R Z7783 u31 31) u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7834,(R u1 Z12 1)⟩,⟨Z911,(R (R Z5034 u109 109) u126 126),Z911,Z911⟩,⟨(R u4 Z1836 4),Z6050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R Z7018 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4143,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1103,Z5259,Z1103,Z1103⟩,⟨Z2007,(R Z6334 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2935 121),Z7190,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4713 u120 120) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5547 u106 106) u120 120),Z1235,Z1235⟩,⟨Z2233,Z6606,Z2233,Z2233⟩,⟨Z3331,Z7398,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z4864 u78 78) u106 106) u120 120),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1499,(R (R Z5763 u106 106) u109 109),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6845 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z7644 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u91 91),Z5077,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),Z6138,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2757 53),(R Z7065 u13 13),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,Z4290,Z277,Z277⟩,⟨Z1123,(R (R Z5290 u109 109) u126 126),Z1123,Z1123⟩,⟨Z2028,(R Z6410 u30 30),Z2028,Z2028⟩,⟨(R u57 Z2956 57),Z7243,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,(R (R Z4749 u78 78) u126 126),Z464,Z464⟩,⟨(R Z1313 u30 30),(R Z5659 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2278 124),(R Z6676 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3384,(R Z7445 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z739,(R (R Z4894 u78 78) u120 120),Z739,Z739⟩,⟨(R u1 Z1663 1),(R Z5803 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6904,Z2608,Z2608⟩,⟨Z3617,(R Z7682 u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5153 u106 106) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1950 u46 46),Z6210,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7114 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z328,(R Z4545 u126 126),Z328,Z328⟩,⟨Z1161,(R Z5369 u120 120),Z1161,Z1161⟩,⟨(R u112 Z2071 112),Z6462,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7290,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4789 u78 78) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1340,(R Z5701 u127 127),Z1340,Z1340⟩,⟨Z2419,(R Z6738 u30 30),Z2419,Z2419⟩,⟨Z3451,(R Z7470 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z757,Z4943,Z757,Z757⟩,⟨(R Z1760 u106 106),(R (R (R Z5834 u109 109) u120 120) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,(R Z6942 u46 46),Z2663,Z2663⟩,⟨Z3690,(R Z7745 u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4060,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R (R Z5189 u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z6270 u13 13),Z1973,Z1973⟩,⟨(R u57 Z2914 57),(R Z7143 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4642 u109 109) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1181,(R Z5410 u126 126),Z1181,Z1181⟩,⟨(R Z2161 u46 46),Z6526,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7339 u13 13) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4841 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5728 u109 109) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2489 112),(R Z6789 u46 46),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3493,Z7558,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z851 65),(R Z5008 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5978,Z1802,Z1802⟩,⟨(R u124 Z2706 124),Z6985,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3735,Z7797,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R Z7844 u46 46),(R u1 Z17 1)⟩,⟨Z916,(R Z5045 u126 126),Z916,Z916⟩,⟨(R u68 Z1851 68),Z6070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z7038,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z4174 u120 120),Z228,Z228⟩,⟨Z1108,(R Z5271 u106 106),Z1108,Z1108⟩,⟨Z2012,Z6350,Z2012,Z2012⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4719 u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5555 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z6618,Z2238,Z2238⟩,⟨Z3351,Z7411,Z3351,Z3351⟩⟩,⟨⟨Z710,(R Z4870 u78 78),Z710,Z710⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z5775 u106 106) u120 120),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2575,Z6863,Z2575,Z2575⟩,⟨Z3572,(R (R Z7648 u30 30) u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z5104,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z6153 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z7077,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,(R Z4309 u127 127),Z290,Z290⟩,⟨Z1127,(R Z5303 u120 120),Z1127,Z1127⟩,⟨Z2036,Z6426,Z2036,Z2036⟩,⟨Z2999,(R Z7252 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4760 u78 78) u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,(R (R Z5670 u106 106) u126 126),Z1325,Z1325⟩,⟨(R (R Z2319 u13 13) u46 46),(R Z6694 u46 46),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3390,(R Z7450 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z743,(R (R (R Z4900 u78 78) u120 120) u127 127),Z743,Z743⟩,⟨(R u65 Z1700 65),(R Z5810 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6914,Z2623,Z2623⟩,⟨Z3633,(R Z7694 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3987 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z5163 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,Z6224,Z1959,Z1959⟩,⟨(R u53 Z2821 53),(R Z7124 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z333,(R Z4569 u106 106),Z333,Z333⟩,⟨Z1165,(R (R Z5374 u106 106) u109 109),Z1165,Z1165⟩,⟨(R u57 Z2089 57),(R Z6477 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7298 u13 13) u31 31),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4797 u78 78) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1355 27),(R Z5708 u106 106),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u112 Z2432 112),Z6752,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,(R Z7483 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u32 Z770 32),(R Z4951 u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1764 u106 106),(R (R Z5859 u120 120) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2669,Z6954,Z2669,Z2669⟩,⟨Z3707,(R Z7756 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4084 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z5198 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6282 u13 13),Z1977,Z1977⟩,⟨(R u57 Z2920 57),Z7158,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4648 u109 109) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1191 32),(R (R Z5417 u126 126) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,(R Z6546 u30 30),Z2198,Z2198⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7353 u13 13) u30 30) u31 31),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4849 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R Z5742 u127 127),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨(R u112 Z2493 112),(R Z6819 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3505,Z7576,Z3505,Z3505⟩⟩,⟨⟨Z882,(R (R Z5013 u106 106) u109 109),Z882,Z882⟩,⟨Z1813,(R Z5990 u30 30),Z1813,Z1813⟩,⟨(R u53 Z2722 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3741,Z7803,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z935 27),(R Z5050 u127 127),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1859 68),Z6090,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z7049 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z250,(R Z4182 u126 126),Z250,Z250⟩,⟨Z1115,(R (R Z5276 u106 106) u127 127),Z1115,Z1115⟩,⟨Z2020,(R Z6366 u31 31),Z2020,Z2020⟩,⟨(R u121 Z2944 121),Z7216,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R (R Z4731 u126 126) u127 127),Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5564 u109 109) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z6638 u46 46),Z2242,Z2242⟩,⟨Z3357,(R Z7425 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R (R Z726 u13 13) u31 31),(R (R Z4878 u78 78) u109 109),(R (R Z726 u13 13) u31 31),(R (R Z726 u13 13) u31 31)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z5784 u106 106) u120 120) u126 126),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2585,(R Z6874 u46 46),Z2585,Z2585⟩,⟨Z3593,(R Z7654 u31 31),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),Z5129,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z7087,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z304,(R Z4414 u126 126),Z304,Z304⟩,⟨(R Z1150 u31 31),(R (R Z5309 u120 120) u127 127),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2052 u48 48),Z6450,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3013 57),(R (R Z7261 u31 31) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z515,(R Z4773 u78 78),Z515,Z515⟩,⟨Z1330,(R Z5676 u120 120),Z1330,Z1330⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3418,(R Z7455 u31 31),Z3418,Z3418⟩⟩,⟨⟨Z747,Z4912,Z747,Z747⟩,⟨Z1723,(R Z5823 u109 109),Z1723,Z1723⟩,⟨Z2645,(R Z6929 u13 13),Z2645,Z2645⟩,⟨Z3644,(R (R Z7701 u31 31) u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4017 u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R (R Z5170 u109 109) u126 126),Z1023,Z1023⟩,⟨Z1965,(R Z6246 u13 13),Z1965,Z1965⟩,⟨(R u117 Z2848 117),(R Z7132 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4582 u106 106) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1173,(R Z5386 u120 120),Z1173,Z1173⟩,⟨(R u121 Z2125 121),(R Z6494 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3093 124),(R Z7309 u13 13),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4816 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u27 Z1367 27) u31 31),(R (R Z5716 u106 106) u127 127),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z6769 u13 13) u30 30),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3467,(R Z7502 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u112 Z793 112),Z4993,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1788,(R (R Z5868 u126 126) u127 127),Z1788,Z1788⟩,⟨Z2678,Z6964,Z2678,Z2678⟩,⟨Z3722,(R (R Z7763 u30 30) u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4113 u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1076,(R Z5206 u126 126),Z1076,Z1076⟩,⟨Z1984,Z6302,Z1984,Z1984⟩,⟨(R u57 Z2927 57),(R Z7167 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4686 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1205,(R Z5531 u127 127),Z1205,Z1205⟩,⟨Z2217,(R Z6570 u31 31),Z2217,Z2217⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7366 u13 13) u31 31) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z639,(R Z4854 u78 78),Z639,Z639⟩,⟨Z1479,(R (R Z5752 u126 126) u127 127),Z1479,Z1479⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z6825 u46 46),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3534,(R (R Z7593 u30 30) u46 46),Z3534,Z3534⟩⟩,⟨⟨Z891,(R (R Z5020 u106 106) u127 127),Z891,Z891⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z7003 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,Z7809,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,Z7824,(R u1 Z5 1)⟩,⟨Z903,(R Z5027 u126 126),Z903,Z903⟩,⟨(R u4 Z1831 4),Z6030,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7010,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4120 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1098 u30 30),(R Z5256 u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2002,Z6322,Z2002,Z2002⟩,⟨(R u121 Z2932 121),(R (R Z7179 u13 13) u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4705 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5540 u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2228,(R (R Z6588 u31 31) u46 46),Z2228,Z2228⟩,⟨(R Z3237 u31 31),(R (R Z7388 u13 13) u46 46),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1496,(R (R Z5759 u106 106) u126 126),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6839 u30 30) u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3543,(R Z7639 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),(R Z5065 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z6122,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R (R Z7059 u13 13) u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,(R Z4249 u127 127),Z270,Z270⟩,⟨Z1120,(R Z5286 u109 109),Z1120,Z1120⟩,⟨Z2025,Z6394,Z2025,Z2025⟩,⟨(R u57 Z2953 57),(R Z7234 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z459,(R (R Z4743 u78 78) u109 109),Z459,Z459⟩,⟨(R Z1310 u30 30),(R (R Z5582 u120 120) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 Z2273 112),Z6662,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3378,(R Z7440 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z735,(R (R Z4890 u78 78) u120 120),Z735,Z735⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5794 u109 109) u126 126),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z6897 u46 46),Z2602,Z2602⟩,⟨Z3614,(R Z7669 u46 46),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z5146 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),(R Z6198 u31 31),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),Z7107,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z322,(R Z4505 u126 126),Z322,Z322⟩,⟨Z1157,(R Z5363 u106 106),Z1157,Z1157⟩,⟨(R u112 Z2061 112),(R Z6457 u31 31),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3039 121),Z7280,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z541,(R (R Z4783 u78 78) u127 127),Z541,Z541⟩,⟨Z1337,(R (R Z5686 u109 109) u127 127),Z1337,Z1337⟩,⟨Z2416,Z6726,Z2416,Z2416⟩,⟨Z3427,(R Z7464 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z754,(R Z4920 u127 127),Z754,Z754⟩,⟨Z1738,(R (R Z5830 u109 109) u126 126),Z1738,Z1738⟩,⟨Z2659,(R Z6937 u31 31),Z2659,Z2659⟩,⟨Z3677,(R Z7742 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4047 u78 78) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1039 53),(R Z5185 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1970,(R (R Z6260 u13 13) u31 31),Z1970,Z1970⟩,⟨(R Z2880 u64 64),(R Z7140 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4634 u109 109) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1178,(R (R Z5395 u109 109) u126 126),Z1178,Z1178⟩,⟨(R Z2157 u46 46),Z6514,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3098 124),(R Z7335 u13 13),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4824 u78 78) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1405 32),(R Z5723 u126 126),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6781,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3488,(R Z7525 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R Z5002 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,(R Z5966 u13 13),Z1796,Z1796⟩,⟨(R u124 Z2694 124),Z6976,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3730,(R (R Z7787 u31 31) u46 46),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7835,(R u1 Z14 1)⟩,⟨Z913,(R (R Z5035 u109 109) u127 127),Z913,Z913⟩,⟨(R u4 Z1837 4),Z6054,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z7023 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4150 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1104,(R Z5260 u109 109),Z1104,Z1104⟩,⟨Z2008,(R Z6336 u46 46),Z2008,Z2008⟩,⟨(R u121 Z2936 121),Z7191,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4714 u120 120) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5549 u106 106) u126 126),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z4866 u78 78) u106 106) u126 126),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1531,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6846 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7645 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R Z5080 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z6142,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z7071,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4298 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1124,(R (R Z5291 u109 109) u127 127),Z1124,Z1124⟩,⟨Z2029,(R Z6414 u31 31),Z2029,Z2029⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7244 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4750 u78 78) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1314 u30 30),(R Z5662 u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6678,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3385,(R Z7447 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z740,(R (R Z4896 u78 78) u126 126),Z740,Z740⟩,⟨(R u65 Z1689 65),(R Z5805 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6907 u30 30),Z2610,Z2610⟩,⟨Z3619,(R Z7691 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3885,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1008 68),(R (R Z5156 u106 106) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z7118 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z329,(R Z4551 u127 127),Z329,Z329⟩,⟨Z1162,(R Z5371 u126 126),Z1162,Z1162⟩,⟨(R Z2079 u120 120),Z6466,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 Z3086 124),(R Z7295 u13 13),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z546,(R Z4793 u78 78),Z546,Z546⟩,⟨(R u27 Z1344 27),(R (R Z5703 u120 120) u126 126),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2420,Z6740,Z2420,Z2420⟩,⟨Z3452,Z7474,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4944 u109 109),Z758,Z758⟩,⟨Z1761,(R (R (R Z5837 u109 109) u126 126) u127 127),Z1761,Z1761⟩,⟨Z2665,Z6944,Z2665,Z2665⟩,⟨Z3691,(R (R Z7750 u30 30) u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4068,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R (R Z5192 u126 126) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,(R Z6274 u13 13),Z1974,Z1974⟩,⟨(R u57 Z2916 57),Z7147,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4644 u109 109) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,(R Z5411 u127 127),Z1182,Z1182⟩,⟨Z2189,(R (R Z6534 u30 30) u31 31),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7340 u13 13),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4845 u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5730 u109 109) u126 126),Z1447,Z1447⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6801,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3495,Z7564,Z3495,Z3495⟩⟩,⟨⟨Z859,(R Z5010 u126 126),Z859,Z859⟩,⟨Z1803,Z5981,Z1803,Z1803⟩,⟨(R u124 Z2707 124),Z6990,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3737,(R Z7799 u46 46),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7846,(R u1 Z18 1)⟩,⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z7042,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z242,(R Z4175 u120 120),Z242,Z242⟩,⟨Z1110,(R Z5272 u106 106),Z1110,Z1110⟩,⟨Z2013,Z6354,Z2013,Z2013⟩,⟨(R u121 Z2940 121),(R Z7198 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4720 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5557 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z6622,Z2239,Z2239⟩,⟨Z3352,(R Z7413 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z712,(R (R Z4872 u78 78) u120 120),Z712,Z712⟩,⟨Z1593,(R (R Z5778 u106 106) u127 127),Z1593,Z1593⟩,⟨Z2576,Z6864,Z2576,Z2576⟩,⟨Z3575,(R Z7649 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z5107 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z6154 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z7078 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,(R Z4310 u127 127),Z301,Z301⟩,⟨Z1128,(R Z5305 u126 126),Z1128,Z1128⟩,⟨Z2040,(R Z6436 u46 46),Z2040,Z2040⟩,⟨(R u57 Z3010 57),(R (R Z7253 u30 30) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4764 u78 78) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,(R (R Z5671 u106 106) u127 127),Z1326,Z1326⟩,⟨(R (R Z2320 u13 13) u46 46),Z6702,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3412,(R Z7451 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z744,(R (R (R Z4903 u78 78) u126 126) u127 127),Z744,Z744⟩,⟨(R u65 Z1703 65),(R (R Z5812 u120 120) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z6917 u13 13),Z2634,Z2634⟩,⟨Z3637,(R Z7695 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4008 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z5164 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,(R Z6234 u13 13),Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z7126,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R (R Z4573 u106 106) u120 120),Z334,Z334⟩,⟨Z1166,(R Z5376 u106 106),Z1166,Z1166⟩,⟨(R u57 Z2095 57),(R Z6478 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7301 u13 13),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4798 u78 78) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u27 Z1363 27) u31 31),(R (R Z5709 u106 106) u109 109),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 Z2434 112),Z6761,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R Z7484 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R u32 Z772 32),(R Z4975 u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1765,(R (R Z5862 u126 126) u127 127),Z1765,Z1765⟩,⟨Z2670,Z6957,Z2670,Z2670⟩,⟨Z3710,(R (R Z7759 u30 30) u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4088,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z5200 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1979,(R Z6286 u13 13),Z1979,Z1979⟩,⟨(R u57 Z2921 57),(R Z7159 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4678 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1197 32),Z5523,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,(R Z6550 u30 30),Z2207,Z2207⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7356 u13 13) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4850 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5746 u127 127),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6820 u31 31),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3527,Z7586,Z3527,Z3527⟩⟩,⟨⟨Z885,(R Z5016 u106 106),Z885,Z885⟩,⟨Z1814,(R Z5994 u31 31),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z6998 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3754,(R Z7804 u46 46),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R Z5052 u120 120) u126 126),Z940,Z940⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z7053 u13 13),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,(R Z4239 u120 120),Z251,Z251⟩,⟨Z1116,(R Z5277 u109 109),Z1116,Z1116⟩,⟨Z2021,(R Z6368 u31 31),Z2021,Z2021⟩,⟨(R u121 Z2945 121),(R Z7223 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,(R (R Z4732 u126 126) u127 127),Z440,Z440⟩,⟨Z1288,(R (R Z5565 u109 109) u127 127),Z1288,Z1288⟩,⟨(R Z2264 u48 48),Z6642,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R (R (R Z4879 u78 78) u109 109) u120 120),(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,⟨(R u32 Z1623 32),(R (R (R Z5785 u106 106) u120 120) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2598,(R Z6878 u46 46),Z2598,Z2598⟩,⟨Z3594,(R Z7655 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z5136 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z6170 u13 13),Z1924,Z1924⟩,⟨(R u117 Z2789 117),(R Z7091 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z306,(R Z4417 u127 127),Z306,Z306⟩,⟨(R Z1151 u31 31),(R (R Z5312 u126 126) u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2055 u48 48),(R Z6453 u30 30),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7262 u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z523,(R (R Z4774 u78 78) u106 106),Z523,Z523⟩,⟨Z1331,(R Z5678 u126 126),Z1331,Z1331⟩,⟨Z2412,Z6718,Z2412,Z2412⟩,⟨Z3420,(R Z7456 u31 31),Z3420,Z3420⟩⟩,⟨⟨Z748,(R Z4913 u109 109),Z748,Z748⟩,⟨Z1724,(R (R Z5824 u109 109) u120 120),Z1724,Z1724⟩,⟨Z2647,Z6933,Z2647,Z2647⟩,⟨Z3645,(R Z7702 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4035 u78 78) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R (R Z5171 u109 109) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,(R Z6250 u13 13),Z1966,Z1966⟩,⟨(R (R Z2857 u120 120) u127 127),(R (R Z7133 u30 30) u46 46),(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4586 u106 106) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1174,(R Z5388 u126 126),Z1174,Z1174⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6498 u31 31),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u124 Z3094 124),(R (R Z7316 u13 13) u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4817 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R Z5717 u109 109),Z1394,Z1394⟩,⟨(R u112 Z2481 112),(R Z6773 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3469,(R Z7508 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4994 u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1789,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1789,Z1789⟩,⟨Z2679,Z6971,Z2679,Z2679⟩,⟨Z3725,(R (R Z7764 u30 30) u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),(R Z4115 u126 126),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1082,(R Z5207 u127 127),Z1082,Z1082⟩,⟨Z1986,Z6306,Z1986,Z1986⟩,⟨(R u57 Z2928 57),(R Z7168 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4693 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1209,(R Z5532 u106 106),Z1209,Z1209⟩,⟨Z2220,(R Z6574 u31 31),Z2220,Z2220⟩,⟨(R Z3232 u64 64),(R (R Z7367 u13 13) u31 31),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4855 u78 78) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1481,(R (R Z5753 u106 106) u109 109),Z1481,Z1481⟩,⟨(R u112 Z2498 112),(R Z6829 u30 30),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3536,(R Z7594 u30 30),Z3536,Z3536⟩⟩,⟨⟨Z895,(R Z5021 u109 109),Z895,Z895⟩,⟨(R u4 Z1822 4),Z6010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R (R Z7005 u31 31) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,Z7810,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R Z7827 u46 46),(R u1 Z8 1)⟩,⟨Z905,(R Z5028 u127 127),Z905,Z905⟩,⟨(R u4 Z1833 4),(R Z6038 u13 13),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z7013,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4124,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1100 u30 30),(R Z5257 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2003,Z6326,Z2003,Z2003⟩,⟨(R u121 Z2933 121),(R (R Z7184 u13 13) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4706 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5541 u127 127),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2230,(R Z6594 u31 31),Z2230,Z2230⟩,⟨Z3317,(R (R Z7392 u13 13) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4862 u78 78) u106 106),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1497,(R (R Z5760 u106 106) u127 127),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5071 u126 126),Z966,Z966⟩,⟨Z1871,(R Z6130 u30 30),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z7062 u13 13),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4251 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1121,(R Z5287 u109 109),Z1121,Z1121⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨(R u57 Z2954 57),Z7235,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z461,(R Z4746 u78 78),Z461,Z461⟩,⟨(R Z1311 u30 30),(R (R Z5583 u120 120) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6666,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3380,Z7441,Z3380,Z3380⟩⟩,⟨⟨Z736,(R (R Z4892 u78 78) u126 126),Z736,Z736⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5795 u109 109) u127 127),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2605,Z6898,Z2605,Z2605⟩,⟨Z3615,(R Z7674 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5147 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1948 u46 46),Z6202,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7108 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z323,Z4517,Z323,Z323⟩,⟨Z1158,Z5364,Z1158,Z1158⟩,⟨(R u112 Z2065 112),(R Z6458 u31 31),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7283 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4785 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R Z5696 u126 126),Z1338,Z1338⟩,⟨Z2417,(R Z6727 u46 46),Z2417,Z2417⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩,⟨⟨Z755,(R Z4935 u126 126),Z755,Z755⟩,⟨Z1744,(R (R Z5831 u109 109) u127 127),Z1744,Z1744⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,⟨Z3684,(R Z7743 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4048 u78 78) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R Z5186 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1971,(R Z6262 u13 13),Z1971,Z1971⟩,⟨(R Z2881 u64 64),(R (R Z7141 u31 31) u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4635 u109 109) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1179,(R (R Z5396 u109 109) u127 127),Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R Z6518 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3102 124),(R Z7337 u13 13),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4825 u78 78) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1435 124),(R Z5724 u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u112 Z2487 112),(R Z6784 u31 31),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,(R (R Z7535 u31 31) u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),Z5003,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5970,Z1797,Z1797⟩,⟨(R u124 Z2700 124),(R Z6978 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3732,(R (R Z7791 u31 31) u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7837 u46 46),(R u1 Z15 1)⟩,⟨Z914,Z5042,Z914,Z914⟩,⟨(R u4 Z1838 4),(R Z6062 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z7028,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4167,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,(R Z5267 u127 127),Z1105,Z1105⟩,⟨Z2009,Z6338,Z2009,Z2009⟩,⟨(R u121 Z2937 121),(R Z7192 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4717 u120 120) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5550 u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z6614 u46 46),Z2236,Z2236⟩,⟨Z3339,Z7406,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z4867 u78 78) u106 106) u127 127),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z5766 u106 106) u109 109) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6850 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7646 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z5086 u126 126),Z970,Z970⟩,⟨(R u53 Z1885 53),Z6146,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z7072 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4305 u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1125,(R Z5301 u126 126),Z1125,Z1125⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7248 u30 30) u31 31),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4758 u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1315,(R (R Z5664 u106 106) u109 109),Z1315,Z1315⟩,⟨(R Z2316 u46 46),Z6682,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R Z7448 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z741,(R (R Z4897 u78 78) u127 127),Z741,Z741⟩,⟨(R u65 Z1694 65),(R Z5807 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6908 u31 31),Z2611,Z2611⟩,⟨Z3620,(R Z7692 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z5157 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1955,(R Z6218 u46 46),Z1955,Z1955⟩,⟨(R u53 Z2819 53),(R Z7119 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R (R Z4557 u106 106) u109 109),Z330,Z330⟩,⟨Z1163,(R Z5372 u127 127),Z1163,Z1163⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R u124 Z3087 124),(R Z7296 u13 13),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4794 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1349 27),(R (R Z5704 u120 120) u127 127),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2421,(R Z6744 u46 46),Z2421,Z2421⟩,⟨Z3454,(R Z7475 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z761 32),(R Z4948 u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1762 u106 106),(R Z5856 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,Z6948,Z2666,Z2666⟩,⟨Z3692,(R Z7754 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4076,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z5196,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,(R (R Z6278 u13 13) u46 46),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z7148 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4646 u109 109) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1184 32),(R (R Z5413 u120 120) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2194,(R Z6538 u30 30),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7343 u13 13) u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4847 u78 78) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5731 u109 109) u127 127),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 Z2491 112),Z6806,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5011 u127 127),Z864,Z864⟩,⟨Z1805,Z5982,Z1805,Z1805⟩,⟨(R Z2715 u120 120),(R (R Z6992 u30 30) u31 31),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3738,Z7800,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z922 27),(R Z5047 u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z7043 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z248,(R Z4176 u120 120),Z248,Z248⟩,⟨Z1113,(R (R Z5273 u106 106) u120 120),Z1113,Z1113⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u121 Z2942 121),Z7199,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4729 u126 126) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5558 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,Z6630,Z2240,Z2240⟩,⟨Z3353,(R Z7419 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z714,(R (R Z4874 u78 78) u126 126),Z714,Z714⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5779 u106 106) u120 120),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2581,Z6869,Z2581,Z2581⟩,⟨Z3589,(R Z7650 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z5113 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z6155 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z7084,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,(R Z4311 u127 127),Z302,Z302⟩,⟨Z1129,(R Z5306 u127 127),Z1129,Z1129⟩,⟨Z2042,Z6438,Z2042,Z2042⟩,⟨(R u57 Z3011 57),(R Z7254 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R (R Z4766 u78 78) u126 126),Z493,Z493⟩,⟨Z1328,Z5674,Z1328,Z1328⟩,⟨(R Z2321 u13 13),Z6713,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3413,(R Z7453 u31 31),Z3413,Z3413⟩⟩,⟨⟨Z745,Z4910,Z745,Z745⟩,⟨Z1706,(R (R Z5813 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2635,(R (R Z6923 u13 13) u31 31),Z2635,Z2635⟩,⟨Z3641,(R Z7699 u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4009 u78 78) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z5167 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,(R Z6238 u13 13),Z1962,Z1962⟩,⟨(R u117 Z2844 117),(R (R Z7128 u30 30) u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4574 u106 106) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R Z5381 u106 106) u127 127),Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6481,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7303 u13 13) u46 46),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4814 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u27 Z1364 27) u31 31),(R (R Z5713 u106 106) u120 120),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 Z2436 112),(R Z6767 u13 13),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩,⟨⟨(R Z780 u48 48),(R Z4977 u126 126),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1782,(R (R Z5864 u120 120) u126 126),Z1782,Z1782⟩,⟨Z2672,Z6960,Z2672,Z2672⟩,⟨Z3713,(R Z7760 u30 30),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z175,(R Z4092 u109 109),Z175,Z175⟩,⟨(R u117 Z1067 117),Z5203,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,Z6294,Z1981,Z1981⟩,⟨(R u57 Z2922 57),Z7160,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4679 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1200 32),(R Z5528 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2210,(R (R Z6554 u30 30) u46 46),Z2210,Z2210⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7358 u13 13) u30 30) u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4851 u78 78) u109 109),Z595,Z595⟩,⟨Z1474,(R (R Z5748 u120 120) u126 126),Z1474,Z1474⟩,⟨(R u112 Z2495 112),Z6822,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3528,(R Z7591 u30 30),Z3528,Z3528⟩⟩,⟨⟨Z887,(R (R Z5017 u106 106) u120 120),Z887,Z887⟩,⟨Z1815,Z5998,Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z6999 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,Z7805,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z947,(R (R Z5053 u120 120) u127 127),Z947,Z947⟩,⟨(R u68 Z1862 68),Z6102,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R Z7056 u13 13),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z254,(R Z4240 u120 120),Z254,Z254⟩,⟨Z1117,(R Z5281 u120 120),Z1117,Z1117⟩,⟨Z2022,Z6370,Z2022,Z2022⟩,⟨Z2946,Z7224,Z2946,Z2946⟩⟩,⟨⟨Z452,(R Z4740 u78 78),Z452,Z452⟩,⟨Z1296,(R Z5577 u120 120),Z1296,Z1296⟩,⟨(R Z2266 u60 60),Z6646,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,(R Z7430 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z732,(R (R (R Z4881 u78 78) u109 109) u126 126),Z732,Z732⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R (R Z5788 u106 106) u126 126) u127 127),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2599,(R Z6879 u46 46),Z2599,Z2599⟩,⟨Z3595,(R (R Z7656 u31 31) u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z5137 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1925,Z6174,Z1925,Z1925⟩,⟨(R (R Z2805 u120 120) u126 126),Z7093,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z316,(R Z4419 u127 127),Z316,Z316⟩,⟨(R Z1153 u31 31),(R Z5339 u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2056 u48 48),(R Z6454 u30 30),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7263 u31 31),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z526,(R Z4775 u78 78),Z526,Z526⟩,⟨Z1334,(R Z5679 u127 127),Z1334,Z1334⟩,⟨Z2413,Z6720,Z2413,Z2413⟩,⟨Z3422,(R (R Z7457 u31 31) u46 46),Z3422,Z3422⟩⟩,⟨⟨Z751,Z4916,Z751,Z751⟩,⟨Z1729,(R (R Z5826 u109 109) u126 126),Z1729,Z1729⟩,⟨Z2648,Z6934,Z2648,Z2648⟩,⟨Z3647,(R Z7708 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4036 u78 78) u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z5179 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1967,(R (R Z6254 u13 13) u30 30),Z1967,Z1967⟩,⟨Z2865,(R Z7134 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4587 u106 106) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1175,(R Z5389 u127 127),Z1175,Z1175⟩,⟨Z2140,Z6502,Z2140,Z2140⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7328 u13 13) u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4818 u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5719,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2482 112),(R (R Z6775 u13 13) u46 46),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3470,Z7510,Z3470,Z3470⟩⟩,⟨⟨Z811,(R Z4998 u120 120),Z811,Z811⟩,⟨Z1790,Z5954,Z1790,Z1790⟩,⟨(R Z2690 u60 60),(R Z6972 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3726,(R Z7766 u30 30),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4116 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,(R Z5231 u120 120),Z1088,Z1088⟩,⟨Z1992,(R Z6310 u30 30),Z1992,Z1992⟩,⟨(R u57 Z2929 57),(R Z7173 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z384,(R Z4694 u120 120),Z384,Z384⟩,⟨Z1211,Z5533,Z1211,Z1211⟩,⟨Z2223,(R Z6578 u31 31),Z2223,Z2223⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7373 u13 13) u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4857 u78 78) u126 126),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1485,(R Z5755 u106 106),Z1485,Z1485⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6834,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3538,(R (R Z7601 u31 31) u46 46),Z3538,Z3538⟩⟩,⟨⟨Z897,Z5023,Z897,Z897⟩,⟨(R u4 Z1825 4),(R Z6014 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z7006 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,(R Z7812 u46 46),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R Z7833 u46 46),(R u1 Z9 1)⟩,⟨Z908,(R (R Z5032 u109 109) u120 120),Z908,Z908⟩,⟨(R u4 Z1834 4),Z6042,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z7017,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4126,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1102 u30 30),(R Z5258 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2004,Z6330,Z2004,Z2004⟩,⟨(R u121 Z2934 121),(R Z7185 u13 13),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4708 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5543 u106 106) u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2232,Z6602,Z2232,Z2232⟩,⟨Z3319,(R (R Z7393 u13 13) u46 46),Z3319,Z3319⟩⟩,⟨⟨Z663,(R (R Z4863 u78 78) u106 106),Z663,Z663⟩,⟨Z1498,(R (R Z5762 u106 106) u109 109),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,(R (R Z7643 u30 30) u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),(R Z5072 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R Z6134 u31 31),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R (R Z7064 u13 13) u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4252 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1122,(R (R Z5288 u109 109) u120 120),Z1122,Z1122⟩,⟨Z2027,Z6406,Z2027,Z2027⟩,⟨(R u57 Z2955 57),(R Z7238 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z462,(R (R Z4747 u78 78) u120 120),Z462,Z462⟩,⟨Z1312,(R (R Z5586 u126 126) u127 127),Z1312,Z1312⟩,⟨(R u112 Z2275 112),(R Z6674 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,(R (R Z7444 u30 30) u31 31),Z3382,Z3382⟩⟩,⟨⟨Z737,(R (R Z4893 u78 78) u127 127),Z737,Z737⟩,⟨Z1659,Z5802,Z1659,Z1659⟩,⟨Z2607,(R Z6901 u13 13),Z2607,Z2607⟩,⟨Z3616,(R Z7678 u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5149 u106 106) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1949 u46 46),Z6206,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2810 53),(R Z7109 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z327,(R Z4524 u109 109),Z327,Z327⟩,⟨Z1160,(R Z5365 u109 109),Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R Z6459 u31 31),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7287 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4787 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1339,(R Z5700 u126 126),Z1339,Z1339⟩,⟨Z2418,Z6734,Z2418,Z2418⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩,⟨⟨Z756,(R Z4936 u127 127),Z756,Z756⟩,⟨Z1750,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1750,Z1750⟩,⟨Z2661,Z6941,Z2661,Z2661⟩,⟨Z3689,(R (R Z7744 u30 30) u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4052,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R (R Z5188 u120 120) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,(R Z6266 u13 13),Z1972,Z1972⟩,⟨(R Z2883 u64 64),(R Z7142 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4641 u109 109) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1180,(R Z5407 u127 127),Z1180,Z1180⟩,⟨Z2160,Z6522,Z2160,Z2160⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7338 u13 13),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4840 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1436 124),(R Z5726 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6787,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3491,Z7549,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z849 65),(R Z5004 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z5974,Z1799,Z1799⟩,⟨(R u124 Z2701 124),(R Z6982 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3733,(R (R Z7792 u31 31) u46 46),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R Z7843 u46 46),(R u1 Z16 1)⟩,⟨Z915,(R Z5043 u120 120),Z915,Z915⟩,⟨(R u68 Z1848 68),(R Z6066 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z7031 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,Z4170,Z225,Z225⟩,⟨Z1107,(R (R Z5269 u106 106) u109 109),Z1107,Z1107⟩,⟨Z2010,Z6342,Z2010,Z2010⟩,⟨(R u121 Z2938 121),(R Z7193 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4718 u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5551 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2237,(R Z6616 u46 46),Z2237,Z2237⟩,⟨Z3341,(R Z7407 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4868 u78 78) u109 109),Z705,Z705⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z5767 u106 106) u109 109) u127 127),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2560,(R (R Z6852 u31 31) u46 46),Z2560,Z2560⟩,⟨Z3569,(R Z7647 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z5087 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z6150,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2760 53),(R Z7073 u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R Z4306 u126 126),Z281,Z281⟩,⟨Z1126,(R Z5302 u127 127),Z1126,Z1126⟩,⟨Z2033,Z6422,Z2033,Z2033⟩,⟨(R u121 Z2981 121),(R Z7251 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4759 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,(R (R Z5668 u106 106) u120 120),Z1316,Z1316⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z6690 u46 46),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3388,(R (R Z7449 u30 30) u46 46),Z3388,Z3388⟩⟩,⟨⟨Z742,(R (R (R Z4899 u78 78) u120 120) u126 126),Z742,Z742⟩,⟨(R u65 Z1698 65),(R Z5809 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6913 u46 46),Z2613,Z2613⟩,⟨Z3632,(R (R Z7693 u30 30) u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3971 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z5161 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,Z6222,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7123,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z332,(R Z4566 u106 106),Z332,Z332⟩,⟨Z1164,(R Z5373 u106 106),Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z6474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3088 124),(R (R Z7297 u13 13) u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4795 u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1351 27),(R (R Z5707 u126 126) u127 127),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨(R Z2426 u48 48),Z6751,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3456,(R Z7479 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z766 32),(R Z4950 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1763 u106 106),(R (R Z5858 u120 120) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2667,Z6952,Z2667,Z2667⟩,⟨Z3696,(R (R Z7755 u30 30) u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4080,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z5197,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1976,(R (R Z6280 u13 13) u46 46),Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z7155,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4647 u109 109) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,(R (R Z5414 u120 120) u127 127),Z1186,Z1186⟩,⟨Z2196,(R Z6542 u30 30),Z2196,Z2196⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7349 u13 13) u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4848 u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R Z5739 u120 120),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6808 u30 30),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3501,(R Z7568 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z879,(R Z5012 u106 106),Z879,Z879⟩,⟨Z1808,Z5986,Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z6996 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3739,Z7801,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z926 27),(R Z5049 u126 126),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1857 68),(R Z6086 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z7048,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z249,(R Z4181 u126 126),Z249,Z249⟩,⟨Z1114,(R (R Z5275 u106 106) u126 126),Z1114,Z1114⟩,⟨Z2018,(R Z6362 u30 30),Z2018,Z2018⟩,⟨(R u121 Z2943 121),Z7212,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4730 u126 126) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5562 u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6634,Z2241,Z2241⟩,⟨Z3355,(R Z7424 u30 30),Z3355,Z3355⟩⟩,⟨⟨Z723,(R (R Z4875 u78 78) u127 127),Z723,Z723⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5782 u106 106) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2582,(R Z6870 u46 46),Z2582,Z2582⟩,⟨Z3591,(R Z7652 u31 31),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z5114 u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6158,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R Z7086 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z303,(R Z4406 u120 120),Z303,Z303⟩,⟨Z1135,(R (R Z5308 u120 120) u126 126),Z1135,Z1135⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7259 u31 31),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4767 u78 78) u127 127),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1329,Z5675,Z1329,Z1329⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),Z6716,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,⟨Z3417,(R Z7454 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z746,(R Z4911 u106 106),Z746,Z746⟩,⟨Z1712,(R (R Z5816 u126 126) u127 127),Z1712,Z1712⟩,⟨Z2639,(R (R Z6928 u13 13) u46 46),Z2639,Z2639⟩,⟨Z3642,(R Z7700 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4012 u78 78) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1018,(R (R Z5168 u109 109) u120 120),Z1018,Z1018⟩,⟨Z1963,(R Z6242 u13 13),Z1963,Z1963⟩,⟨(R u117 Z2845 117),(R Z7131 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4581 u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R Z5382 u109 109),Z1172,Z1172⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3092 124),(R Z7304 u13 13),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4815 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u27 Z1366 27) u31 31),(R (R Z5715 u106 106) u126 126),(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨Z2445,(R Z6768 u13 13),Z2445,Z2445⟩,⟨Z3465,Z7501,Z3465,Z3465⟩⟩,⟨⟨(R u112 Z791 112),(R Z4978 u127 127),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1787,(R (R Z5865 u120 120) u127 127),Z1787,Z1787⟩,⟨Z2673,(R Z6961 u30 30),Z2673,Z2673⟩,⟨Z3719,(R Z7761 u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4108 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z5204 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨(R u57 Z2926 57),(R Z7163 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4685 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1202 32),(R Z5530 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2215,(R Z6562 u30 30),Z2215,Z2215⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7359 u13 13) u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z637,(R Z4853 u78 78),Z637,Z637⟩,⟨Z1476,(R (R Z5749 u120 120) u127 127),Z1476,Z1476⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6823,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3531,(R Z7592 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z888,(R (R Z5019 u106 106) u126 126),Z888,Z888⟩,⟨Z1817,Z6002,Z1817,Z1817⟩,⟨(R u53 Z2726 53),(R Z7002 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,Z7806,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z5056 u126 126) u127 127),Z950,Z950⟩,⟨(R u68 Z1863 68),(R Z6106 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R Z7057 u13 13),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z257,(R Z4245 u126 126),Z257,Z257⟩,⟨Z1118,(R Z5283 u126 126),Z1118,Z1118⟩,⟨Z2023,(R Z6386 u46 46),Z2023,Z2023⟩,⟨(R u57 Z2951 57),(R Z7228 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z453,(R (R Z4741 u78 78) u106 106),Z453,Z453⟩,⟨Z1302,(R Z5579 u126 126),Z1302,Z1302⟩,⟨(R (R Z2267 u48 48) u60 60),Z6654,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3375,(R Z7434 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z733,(R (R (R Z4882 u78 78) u109 109) u127 127),Z733,Z733⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z5790 u109 109),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2600,Z6894,Z2600,Z2600⟩,⟨Z3596,(R Z7657 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z5139,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,Z6182,Z1928,Z1928⟩,⟨Z2806,Z7095,Z2806,Z2806⟩⟩,⟨⟨Z317,(R Z4498 u120 120),Z317,Z317⟩,⟨(R Z1154 u31 31),Z5354,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u112 Z2058 112),(R Z6455 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7269,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z532,(R (R Z4780 u78 78) u120 120),Z532,Z532⟩,⟨Z1335,(R (R Z5683 u109 109) u120 120),Z1335,Z1335⟩,⟨Z2414,(R Z6721 u30 30),Z2414,Z2414⟩,⟨Z3424,(R Z7458 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z752,(R Z4917 u120 120),Z752,Z752⟩,⟨Z1734,(R (R Z5827 u109 109) u127 127),Z1734,Z1734⟩,⟨Z2649,Z6935,Z2649,Z2649⟩,⟨Z3651,(R Z7723 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4044 u78 78) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),(R Z5181 u126 126),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1968,(R (R Z6256 u13 13) u30 30),Z1968,Z1968⟩,⟨Z2871,(R Z7135 u30 30),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z346 4),(R Z4607 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R Z5392 u109 109),Z1176,Z1176⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7333 u13 13) u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4820 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5720,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z6776 u13 13),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3471,(R Z7518 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z5000 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,Z5958,Z1792,Z1792⟩,⟨(R Z2691 u60 60),(R Z6973 u31 31),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3727,(R (R Z7772 u31 31) u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4118 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1095,(R Z5233 u126 126),Z1095,Z1095⟩,⟨Z1995,(R Z6314 u31 31),Z1995,Z1995⟩,⟨(R u121 Z2930 121),(R Z7176 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4695 u120 120),Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5534 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2224,(R Z6582 u31 31),Z2224,Z2224⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7379 u13 13) u46 46),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4858 u78 78) u127 127),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1487,(R Z5756 u106 106),Z1487,Z1487⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6835 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3539,(R Z7633 u30 30),Z3539,Z3539⟩⟩,⟨⟨Z899,Z5024,Z899,Z899⟩,⟨(R u4 Z1827 4),Z6018,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z7007 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7813 u46 46),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30029 ok30029)
