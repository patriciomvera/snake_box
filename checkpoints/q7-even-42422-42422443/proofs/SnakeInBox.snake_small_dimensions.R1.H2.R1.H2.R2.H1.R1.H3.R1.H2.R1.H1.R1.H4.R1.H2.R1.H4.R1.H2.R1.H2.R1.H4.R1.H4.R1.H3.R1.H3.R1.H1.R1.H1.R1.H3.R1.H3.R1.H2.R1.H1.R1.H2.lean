import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35263 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522871) (lf 122058408312846) (lf 90119)) (node (lf 2617548835) (lf 1035945570965700694) (lf 2617548835) (lf 2617548835)) (node (lf 175926021652528) (lf 810743596881182766) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859779) (lf 1022418279878557708) (lf 1859779) (lf 1859779))) (node (node (lf 2885787659) (lf 3506535) (lf 122056529362970) (lf 2885787659)) (node (lf 15637881001) (lf 918833285130780700) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 927840487741177908) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1022413882771505178) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 86870479028254) (lf 990900780679086116) (lf 11879456909)) (node (lf 105015105872015) (lf 125352782102556) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 8456732726) (lf 122609439662223) (lf 122609439662223)) (node (lf 1859763) (lf 1022425978875985968) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 102263507337270) (lf 14563942553) (lf 14563942553)) (node (lf 3825655849) (lf 963857189998084126) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 963883575995449422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 6493893502061884063756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3195205) (lf 990882087907393556) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 8926511200) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 837765194242801710) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1022408384407977998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 792723705108496420) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 8321941532) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 98964503232564) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 137999850668070) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 954857687928700972) (lf 990896382766727206) (lf 12013723795)) (node (lf 11879702673) (lf 810734797969588254) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 8486457139288823463994) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 124807321976894) (lf 2023543) (lf 2023543))) (node (node (lf 102265185853586) (lf 918836587491065914) (lf 102265185853586) (lf 102265185853586)) (node (lf 105016045559979) (lf 783720899605282860) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 963886874530332756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 7231862344203410636812) (lf 3293455) (lf 3293455)))) (node (node (node (lf 122887) (lf 3260753) (lf 828750302433181718) (lf 122887)) (node (lf 56628540203047) (lf 774706000279355420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 963865984212058158) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1022413882368851988) (lf 15638257833) (lf 15638257833))) (node (node (lf 43433863553039) (lf 3506559) (lf 972878685319921720) (lf 43433863553039)) (node (lf 103915460059301) (lf 112158508154908) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 954876376337989686) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941713) (lf 15235530912) (lf 1941713) (lf 1941713))) (node (node (lf 117110136316053) (lf 94566456066055) (lf 990899682509619256) (lf 117110136316053)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 102263037886522) (lf 14430134419) (lf 14430134419)) (node (lf 2007257) (lf 138003474792510) (lf 2007257) (lf 2007257))) (node (node (lf 88521357615247) (lf 102263642095674) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685099188) (lf 94566321930284) (lf 12685099188) (lf 12685099188)) (node (lf 14564384969) (lf 117656200626262) (lf 14564384969) (lf 14564384969)) (node (lf 3522845) (lf 6124985643284297842702) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384583) (lf 3490139) (lf 990893083158052886) (lf 1384583)) (node (lf 7046766631) (lf 94564040146972) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 98962489393204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 1022408384944848918) (lf 1958125) (lf 1958125))) (node (node (lf 7600770206283894702214) (lf 117656804573212) (lf 120960239009872) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 117654187327516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 117656066375734) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 1022413883576811558) (lf 811059) (lf 811059))) (node (node (lf 963857191810515078) (lf 95665967710213) (lf 990910678028714046) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 7822347315643144585246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007239381) (lf 954875279644983372) (lf 134705007239381) (lf 134705007239381)) (node (lf 208915598884972) (lf 1022435876628267088) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 122606218043535) (lf 113258624155726) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576148511) (lf 963864884700430380) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976598687) (lf 1035953265466703968) (lf 122609976598687) (lf 122609976598687)) (node (lf 3457325) (lf 891800696679612430) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 122060555796494) (lf 548875)) (node (lf 11476967587) (lf 117656670683222) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 927837185984872494) (lf 4765294659) (lf 4765294659)) (node (lf 64328477483045) (lf 1022425976460066828) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 10403029131) (lf 3228009) (lf 7010555466210603302938) (lf 10403029131)) (node (lf 3020251171) (lf 1026919677798285340) (lf 3020251171) (lf 3020251171)) (node (lf 15638077641) (lf 963869282344288308) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 1022424877887946778) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 86870345089054) (lf 6789194543922755797030) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 7600833264370896437278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191291231262545068174) (lf 8486421110491804434490) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566565) (lf 138003474677808) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 116557158711350) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511025036863824265240) (lf 1035914782559649822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110882003) (lf 963883578277150798) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3211591) (lf 990888684977258516) (lf 1597587)) (node (lf 125905692565667) (lf 125353252061284) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 837765196658720814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 1130507969604599822) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 103365234393126) (lf 81000834017453136398098436)) (node (lf 1417261) (lf 954865381221548060) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 102260621656118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 16845865120) (lf 1958095) (lf 1958095))) (node (node (lf 7748434236364146507923) (lf 94564040146949) (lf 8560118009296671146032) (lf 7748434236364146507923)) (node (lf 1466419) (lf 810734802667208734) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 963872581281824826) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 124808529936464) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 927843786880041018) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 810742497369554988) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 1035944469373599828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227925) (lf 7010555458514021908492) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3473749) (lf 936836693490270230) (lf 1171591)) (node (lf 96218610196643) (lf 954849988058529820) (lf 96218610196643) (lf 96218610196643)) (node (lf 98530627489893313900199942) (lf 1035923578652672046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908905) (lf 1022424877485293588) (lf 1908905) (lf 1908905))) (node (node (lf 81605370723237347941498886) (lf 8926511111) (lf 104466222415934) (lf 81605370723237347941498886)) (node (lf 97318390243469) (lf 113255738097692) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1026933971449659446) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908913) (lf 1022408385884373028) (lf 1908913) (lf 1908913))) (node (node (lf 954862087250813060) (lf 837765197128482862) (lf 120959031279678) (lf 954862087250813060)) (node (lf 11363716796102272647188) (lf 837756398149779486) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 1035930177333149754) (lf 48933972254741) (lf 48933972254741)) (node (lf 1908921) (lf 1022425980218163268) (lf 1908921) (lf 1908921))) (node (node (lf 105014166282391) (lf 1026932874152804428) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 837764095133827116) (lf 1564735) (lf 1564735)) (node (lf 977398781112287384) (lf 1026938371106963542) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178789) (lf 7305586271203111387150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384581) (lf 3408225) (lf 990896381692985366) (lf 1384581)) (node (lf 3825606697) (lf 810743593928343580) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 7896044232040197341236) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 1022421579084578838) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 125353386082332) (lf 14899970208) (lf 1187857)) (node (lf 34637904994319) (lf 117656200593436) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 126450683035702) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056437) (lf 1130507971215212582) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 98964972421172) (lf 8560226106682844512324) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 8412643126002923978782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 1026932871938129996) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902529086) (lf 1044959922079203408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191075032088930599054) (lf 113258758389838) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638307647519) (lf 94564443177004) (lf 34638307647519) (lf 34638307647519)) (node (lf 14966964382) (lf 126452293746784) (lf 14966964382) (lf 14966964382)) (node (lf 3211569) (lf 1044923084010487822) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 103364831641620) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 126452897726554) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 95663954509870) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 124809469067276) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3457387) (lf 120958896783386) (lf 11476787339)) (node (lf 3959775267) (lf 112155286749212) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 1026919677798596660) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 124809334964250) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 783720902088310828) (lf 8560081975002093977638) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 774706003769131038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 7896134307331279798330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564533) (lf 124807187726392) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738724379) (lf 9060433974) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1035914782559698974) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 1035941170838716494) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178765) (lf 999881590043754508) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3375437) (lf 122058408362004) (lf 172037)) (node (lf 125906229469349) (lf 126452763689062) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 8486430111093989425198) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 124809334865934) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3473789) (lf 828759099197292592) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 1026922976333217820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124496039062568972) (lf 102263037575222) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040714415) (lf 138001863934020) (lf 16040714415) (lf 16040714415))) (node (node (lf 46732801187861) (lf 1026915281966759980) (lf 990896383437815856) (lf 46732801187861)) (node (lf 3691405347) (lf 927828389891850270) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 102261024571450) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 16846127292) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 102263507599418) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 918828887084285996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 1035944469373648980) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 855787292689154060) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139271) (lf 3227993) (lf 1044923084547358742) (lf 139271)) (node (lf 8486285992611741450374) (lf 86869740339228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 1035923578652721198) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 120956211978260) (lf 892971) (lf 892971))) (node (node (lf 96217938927759) (lf 98964972404764) (lf 936853186835775550) (lf 96217938927759)) (node (lf 130304812884133) (lf 113258019799068) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 116554273030198) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 1022421580024102948) (lf 974965) (lf 974965))) (node (node (lf 84023517438318590189256710) (lf 963865986695086126) (lf 122060287737944) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 837756400431480862) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308434414017740820) (lf 927853679867445324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 124809469526084) (lf 1024123) (lf 1024123))) (node (node (lf 122608365609119) (lf 112159112544332) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 918828888426643500) (lf 8523341883) (lf 8523341883)) (node (lf 12765696388194831515674) (lf 126450683084890) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326245) (lf 6125012664882062114830) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646737) (lf 3514795) (lf 999913476552523798) (lf 1646737)) (node (lf 11879653543) (lf 963865983540641820) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 837768495059386420) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1022431474689376278) (lf 1958059) (lf 1958059))) (node (node (lf 3288473613) (lf 8455946245) (lf 7010510435711887654948) (lf 3288473613)) (node (lf 105015240155307) (lf 8322236444) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 126450683084854) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 124809335062566) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 98964972716084) (lf 7969930297422576746566) (lf 10268893333)) (node (lf 30239992635415) (lf 954849988461625374) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 1035940071327137868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 1044959922616074328) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1026937272199315540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911243935) (lf 94566322274348) (lf 105015911243935) (lf 105015911243935)) (node (lf 23623114840) (lf 126452293927014) (lf 23623114840) (lf 23623114840)) (node (lf 3391797) (lf 999890386271125518) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 122056529313812) (lf 1597573)) (node (lf 55528894308389) (lf 8926511194) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 95665967775790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1022399588314824718) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 990899680496353306) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 6040240156) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 98964368785460) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 1044959918455324698) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 918828890909671468) (lf 8560118003799113007142) (lf 10403094675)) (node (lf 3288702993) (lf 7895990176750040891422) (lf 3288702993) (lf 3288702993)) (node (lf 12396644407632502259728) (lf 927843786141843514) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007221) (lf 1022431476971077688) (lf 2007221) (lf 2007221))) (node (node (lf 102815008776339) (lf 8926494774) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751532957843482) (lf 1026907584915603486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135804250415255) (lf 1035941170838765646) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162383) (lf 936836692819181580) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3457359) (lf 990910675210141716) (lf 1220741)) (node (lf 8412526037914533249156) (lf 8456732677) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 954858784957300782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621353596925313064) (lf 1022401787740766228) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 918828891447050372) (lf 3383707) (lf 122057603153968) (lf 918828891447050372)) (node (lf 11068532859376786243596) (lf 954875276826345500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849541) (lf 112156226453558) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 124809066578008) (lf 16040730801) (lf 16040730801))) (node (node (lf 83418980840616371454885892) (lf 94566926483500) (lf 120958897029176) (lf 83418980840616371454885892)) (node (lf 12148170899) (lf 1026907583170396190) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 102263037837370) (lf 14430150867) (lf 14430150867)) (node (lf 2023609) (lf 1022424880303865918) (lf 2023609) (lf 2023609))) (node (node (lf 34636696838159) (lf 1026922978682372154) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224218816401005428890) (lf 94564040228908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287332425) (lf 1035944470984310868) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 999903580276637708) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 990883187553255446) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 837764092583575580) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 95665968349230) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 1044959918052671508) (lf 811083) (lf 811083))) (node (node (lf 113810124955787) (lf 102263641554972) (lf 120959433703492) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 116554675683356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 117653784674358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 1022435873675477028) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 1035923580733145134) (lf 990900782423916606) (lf 711652314142883974)) (node (lf 101716973625493) (lf 918821191845249054) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 954875277631717452) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056379) (lf 124809335324742) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031887) (lf 963883579015348302) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 954857685043019820) (lf 4228243487) (lf 4228243487)) (node (lf 1810644) (lf 125352782102618) (lf 1810644) (lf 1810644)) (node (lf 3260711) (lf 792721504877281294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7379454317793767374980) (lf 3539301) (lf 103364831690778) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 1035923578652311580) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 918833286473154612) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 1044959918186889238) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 774706006386376734) (lf 7231952429390097743908) (lf 10805715087)) (node (lf 105015240155279) (lf 8322285596) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 125352647884854) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 1022418282294476848) (lf 2056419) (lf 2056419))) (node (node (lf 10805780629) (lf 98964972994612) (lf 8560262142076933308496) (lf 10805780629)) (node (lf 93696104703966975552176150) (lf 954849990743326750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 954876376740692046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 138004280344680) (lf 3326211) (lf 3326211))) (node (node (lf 10805821584) (lf 116556688949255) (lf 10805821584) (lf 10805821584)) (node (lf 105015844126878) (lf 1035922480751755308) (lf 105015844126878) (lf 105015844126878)) (node (lf 843875) (lf 1022401787203895308) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 999895883829346318) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 990896381156114446) (lf 548871)) (node (lf 2885984291) (lf 1035945571099918422) (lf 2885984291) (lf 2885984291)) (node (lf 21475344440) (lf 810743598894448686) (lf 21475344440) (lf 21475344440)) (node (lf 1859747) (lf 124807187365900) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3539303) (lf 1044923084815794202) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 954862082686615580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 954862083089530932) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1022418280818081818) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 86870479077406) (lf 990910676283883556) (lf 14026940557)) (node (lf 131403384938639) (lf 126452159528988) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 7822338323837052616762) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 1022431476434206768) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 3825655833) (lf 963857190132301854) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 963883576398102606) (lf 65426915254295) (lf 65426915254295)) (node (lf 3383707) (lf 7010402336126691033100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3227973) (lf 6494001592850987663380) (lf 1335435)) (node (lf 95119098552483) (lf 8456503303) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 837765194645454894) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 1022413881966198798) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 103365100175396) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 8456159260) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 918836583665713206) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 124806382223408) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 954857688062918700) (lf 999903582021468198) (lf 14161207443)) (node (lf 11879686313) (lf 7600869293167915466782) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 954865383906115642) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 138001461510206) (lf 8523800679) (lf 8523800679))) (node (node (lf 102265185853578) (lf 918836587625283642) (lf 102265185853578) (lf 102265185853578)) (node (lf 105016045559963) (lf 783720901484331052) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653068439) (lf 963886874932985940) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 6494001588452941152268) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3342675) (lf 103364831658006) (lf 188423)) (node (lf 88858040197222780681601030) (lf 810734797835190300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 963865986091106350) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 124807187431444) (lf 1908965) (lf 1908965))) (node (node (lf 43433863667727) (lf 3539327) (lf 120958628397112) (lf 43433863667727)) (node (lf 95119232770189) (lf 112158642372636) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 963883575726948406) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941681) (lf 16846143648) (lf 1941681) (lf 1941681))) (node (node (lf 810731505810817156) (lf 94567060717612) (lf 990910677626060856) (lf 810731505810817156)) (node (lf 31339638464533) (lf 7600896314765679738910) (lf 31339638464533) (lf 31339638464533)) (node (lf 963886882651390098) (lf 8486529196882861523002) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007225) (lf 124809469476926) (lf 2007225) (lf 2007225))) (node (node (lf 105014166282395) (lf 102263507894330) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685099180) (lf 94566456148012) (lf 12685099180) (lf 12685099180)) (node (lf 14564384921) (lf 1035945568885276758) (lf 14564384921) (lf 14564384921)) (node (lf 3408159) (lf 6493920524759159963662) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646727) (lf 3539291) (lf 855787293360242710) (lf 1646727)) (node (lf 3288670245) (lf 94564442800156) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 98964368441396) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 1022413882503069718) (lf 1941731) (lf 1941731))) (node (node (lf 7600842263877932630150) (lf 9060433948) (lf 1044949473497514064) (lf 7600842263877932630150)) (node (lf 1433647) (lf 1026938369496236060) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551622) (lf 117656200593462) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 1022418281623388198) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 95666438127662) (lf 999917877283455038) (lf 1253401)) (node (lf 9002857885867424759956) (lf 7896134291938117009438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 963882476886474828) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711436586065756268) (lf 124809335406672) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122608365592727) (lf 113258758373454) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705591) (lf 8412679162496524402732) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967029966) (lf 125352647884896) (lf 14967029966) (lf 14967029966)) (node (lf 3408175) (lf 936836692953399310) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 720658413683654676) (lf 286739)) (node (lf 12013838499) (lf 117656804900950) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 954858784151748654) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 1022431474018287628) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3309929) (lf 990888685379911706) (lf 11476770955)) (node (lf 3959791659) (lf 98964368424988) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 963869284625989684) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 1022425977399590938) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 86870479306782) (lf 846773498109362214) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 7822194193255813709854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 918836586887086138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 124809469362224) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 116557292929078) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 86869740830750) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 963883578411368526) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3227975) (lf 990893083023835156) (lf 1597603)) (node (lf 125906229436579) (lf 125353252077668) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 7822338317239982850094) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1022424877082640398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95117487743115) (lf 3391869) (lf 855775199403425830) (lf 95117487743115)) (node (lf 26941055131685) (lf 963872580610506780) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 102261024309302) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 124807321747518) (lf 1958063) (lf 1958063))) (node (node (lf 1220629) (lf 94566926204972) (lf 855787295105073200) (lf 1220629)) (node (lf 3691421747) (lf 810734802801426462) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8486466146488078221370) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 124809066807384) (lf 7986798647) (lf 7986798647))) (node (node (lf 156132597514260) (lf 954865384510095418) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911276715) (lf 8412526040109193527340) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 116556554780756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277077) (lf 990888684440387596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3490133) (lf 972865490509299734) (lf 1237127)) (node (lf 127005338443943) (lf 86867861291036) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 95665833852974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 1022425976996937748) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 86870478536732) (lf 14765490336) (lf 81605370723245044590043142)) (node (lf 103915728511117) (lf 113256140750876) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 1035941170838618166) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638077617) (lf 1022413883442593828) (lf 15638077617) (lf 15638077617))) (node (node (lf 1237015) (lf 918829990421299246) (lf 120959433932868) (lf 1237015)) (node (lf 103916265447603) (lf 837756398552432670) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327135043605) (lf 102263038115898) (lf 64327135043605) (lf 64327135043605)) (node (lf 1777849) (lf 1022431477776384068) (lf 1777849) (lf 1777849))) (node (node (lf 122606352326807) (lf 1026932871938015239) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341815) (lf 837764097147093036) (lf 4228341815) (lf 4228341815)) (node (lf 1558312547387064394) (lf 1026938371241181270) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195173) (lf 990874390923231246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646725) (lf 3440993) (lf 999903580947726358) (lf 1646725)) (node (lf 7046832169) (lf 95661135872028) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 837768492777685044) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 1130507970141470742) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 126452897726492) (lf 127558114082920) (lf 1140973581)) (node (lf 34637770711055) (lf 6443188252) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 8322236470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007267) (lf 1022424878693253158) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 918833288956182580) (lf 990910678431367236) (lf 3825410069)) (node (lf 34638441930791) (lf 8486430102297896402974) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1035940071327088716) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884832141374) (lf 124809335472216) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 8191210140627843104918) (lf 116557158760532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672815) (lf 1026915279752085548) (lf 69823216672815) (lf 69823216672815)) (node (lf 122609909481630) (lf 8456732768) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244337) (lf 7010501416418004992014) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 855771900063236116) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8926494810) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1026916379263418414) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 138003608600588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3285391) (lf 122058408411162) (lf 13624270987)) (node (lf 3959775243) (lf 113254932594716) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 98964368736308) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 138003474497562) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 846777896155938854) (lf 1812127763)) (node (lf 1450033) (lf 8486276979910565527582) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 927843783860142138) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1022421581366280248) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738740763) (lf 125353251864630) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 86869740879902) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881943) (lf 113258019897422) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 792721504743063564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3440973) (lf 990896381558767636) (lf 303109)) (node (lf 125906229502117) (lf 126452897906790) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 927837189072076846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 138003474399246) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3506557) (lf 103365905481776) (lf 774698310208405636)) (node (lf 11068532859376786292772) (lf 1035930175722176540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082885) (lf 927853678659469366) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958121) (lf 124807858618438) (lf 1958121) (lf 1958121))) (node (node (lf 83417800140907063963435012) (lf 1026915279751708679) (lf 999903582692556848) (lf 83417800140907063963435012)) (node (lf 3691405331) (lf 963857187447685150) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 1026922976333479994) (lf 6107586627) (lf 6107586627)) (node (lf 16577781975) (lf 15235530940) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044242358287) (lf 102263641817146) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029098) (lf 927836086473244716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 116556554829908) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 120958896668684) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139269) (lf 3277145) (lf 990882088041611286) (lf 139269)) (node (lf 1035920284480454790) (lf 86869874556956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 95665833902126) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 124809334915092) (lf 909411) (lf 909411))) (node (node (lf 113810124972175) (lf 98965106622492) (lf 120959031050302) (lf 113810124972175)) (node (lf 130303739076749) (lf 113258154016796) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 116554675683382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 95666437832750) (lf 14899970236) (lf 118207768879251)) (node (lf 99517816152213) (lf 837756400565698590) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237843) (lf 927853681880711244) (lf 121510599237843) (lf 121510599237843)) (node (lf 1040507) (lf 1044959921273897028) (lf 1040507) (lf 1040507))) (node (node (lf 87421577519247) (lf 112159246762060) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309039) (lf 918828890439909420) (lf 4228309039) (lf 4228309039)) (node (lf 12765696388194831515674) (lf 8322285658) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162407) (lf 6493947546356924235790) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384601) (lf 3375461) (lf 122060555862038) (lf 1384601)) (node (lf 12416524455) (lf 95663551791132) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 837768495193604148) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 124809334931478) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 8926511132) (lf 8560036937906308562980) (lf 5435957261)) (node (lf 97318524510351) (lf 8456454172) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945543) (lf 8322285622) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023651) (lf 124809469280294) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 98965106982964) (lf 990906280519008326) (lf 10805780631)) (node (lf 34638307581975) (lf 954849988864278558) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117540287063797563540) (lf 112158508318796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3195139) (lf 15235530972) (lf 3195139) (lf 3195139))) (node (node (lf 88521290481808) (lf 116557159039060) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015844126878) (lf 94566456492076) (lf 105015844126878) (lf 105015844126878)) (node (lf 23623114832) (lf 124809066274904) (lf 23623114832) (lf 23623114832)) (node (lf 3424565) (lf 846773496498749454) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 6789140490831622602772) (lf 1138823)) (node (lf 55528894341157) (lf 8456454151) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7527109347266800336942) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022401787338113038) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3424627) (lf 990910675612794906) (lf 1155085)) (node (lf 11611234443) (lf 6442893340) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 98964503003188) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 124805576917028) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 918828887084204039) (lf 855787294433984550) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 783713202621235230) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448525) (lf 927843786276061242) (lf 14027448525) (lf 14027448525)) (node (lf 16443547861) (lf 124809335210040) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008776331) (lf 9060712502) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104749883086422042) (lf 1035914784036143134) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122609976631495) (lf 113258019946574) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 120957017620492) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3490127) (lf 122060555845652) (lf 1351813)) (node (lf 8412526040113556504708) (lf 8926511228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 954858786836348974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 124805308383252) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828891648401540) (lf 3408255) (lf 1044931881311469616) (lf 918828891648401540)) (node (lf 97318390292645) (lf 112156226453532) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 112156629106742) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941737) (lf 138003206111320) (lf 1941737) (lf 1941737))) (node (node (lf 99516071190675) (lf 94567060701228) (lf 122058408656952) (lf 99516071190675)) (node (lf 12550824099) (lf 1035914782559354910) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 1026922976333529146) (lf 14295916739) (lf 14295916739)) (node (lf 16577798361) (lf 1022425979815510078) (lf 16577798361) (lf 16577798361))) (node (node (lf 1288063580369010710) (lf 102262903357445) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 9224227823600260169882) (lf 94564442882092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332377) (lf 116556689277012) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 990899679556829196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1106053) (lf 3391835) (lf 999890386807996438) (lf 1106053)) (node (lf 2751782949) (lf 918828887084204060) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 954862082686631988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 1022401787874983958) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 112159246352412) (lf 120959567921222) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 116556554731548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 117654187327542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 124809335046180) (lf 974931) (lf 974931))) (node (node (lf 7895918115861830975622) (lf 1035923580867362862) (lf 999907981678657598) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 8486421095098641645598) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330785941) (lf 8412670172889455689804) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711436586065756268) (lf 124809469542470) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122606218076303) (lf 113258623877198) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 954857685445673004) (lf 8523341871) (lf 8523341871)) (node (lf 1810636) (lf 126452159529050) (lf 1810636) (lf 1810636)) (node (lf 3309863) (lf 828750301896310798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3408231) (lf 855771900465889306) (lf 1138699)) (node (lf 15637749925) (lf 95665833492508) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 918833288352202804) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 124805308432410) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 810734803405406238) (lf 990893084097576996) (lf 11879456911)) (node (lf 131403519221903) (lf 8456503324) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 125352782102582) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056403) (lf 1022421580829409328) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 98964368424967) (lf 122060556337232) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 954849990877544478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 954876377143345230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3416479) (lf 138004280361064) (lf 3416479) (lf 3416479))) (node (node (lf 88521290481808) (lf 116557293273172) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819218590) (lf 94566456721452) (lf 12819218590) (lf 12819218590)) (node (lf 811043) (lf 124805308317708) (lf 811043) (lf 811043)) (node (lf 3408183) (lf 7010591488410552565774) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155659) (lf 3309881) (lf 999903580410855438) (lf 155659)) (node (lf 3422871587) (lf 117656670666838) (lf 3422871587) (lf 3422871587)) (node (lf 21475344432) (lf 837765192095285294) (lf 21475344432) (lf 21475344432)) (node (lf 1876069) (lf 1130507969470382092) (lf 1876069) (lf 1876069))) (node (node (lf 2885902347) (lf 3178857) (lf 6494001596149522546714) (lf 2885902347)) (node (lf 1400875) (lf 98962086723612) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 954862083492184116) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 1022421579353014298) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 1026907585519583262) (lf 122060555976740) (lf 11879587985)) (node (lf 131404458745999) (lf 126452293746716) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 918836585008037946) (lf 131406606491791) (lf 131406606491791)) (node (lf 9224480056518695862450) (lf 1022435874480783408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 113258623778870) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 86867861782558) (lf 3825639465) (lf 3825639465)) (node (lf 12618104419557713788998) (lf 8412679181188222074958) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178761) (lf 990869992742436876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7010510426915794632724) (lf 1597579)) (node (lf 99517145063587) (lf 9060728928) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 8486340039101441851438) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1022418280012775438) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 120957286219812) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 918836583665713180) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 954865381221548086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449731119) (lf 124806919094328) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 963864887183458348) (lf 122060555993126) (lf 12013756563)) (node (lf 11879686289) (lf 7822230222052832739358) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 954865384040333370) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 124807724630084) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 927843786745823290) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399648939) (lf 783720901618548780) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571270) (lf 116554675732564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 7010510422517748121612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3375445) (lf 855771900197453846) (lf 319495)) (node (lf 88859811084653856798556166) (lf 86865042718748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 963865986225324078) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241449) (lf 1022421578950361108) (lf 15638241449) (lf 15638241449))) (node (node (lf 81604190059559036492267526) (lf 8925921287) (lf 122058140024888) (lf 81604190059559036492267526)) (node (lf 103915460059277) (lf 954876376337989660) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 113255738097718) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906513073) (lf 127558583844968) (lf 15906513073) (lf 15906513073))) (node (node (lf 954846693886673028) (lf 810743599364210734) (lf 122060556140600) (lf 954846693886673028)) (node (lf 11363716797751741530148) (lf 7822257243650597011486) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1744981) (lf 1026922978078392378) (lf 1744981) (lf 1744981)) (node (lf 16443449529) (lf 138003609010238) (lf 16443449529) (lf 16443449529))) (node (node (lf 122606352326811) (lf 102263642112058) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916332548268) (lf 7527109346167288709164) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564368585) (lf 117656066457686) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 7010429358823966933006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187973) (lf 3318163) (lf 120958896750614) (lf 1187973)) (node (lf 3825541157) (lf 94566321848348) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 98964502659124) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 1022418280549646358) (lf 2056429) (lf 2056429))) (node (node (lf 7600842271574581174406) (lf 9060483100) (lf 120960775880792) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 1035945568885194780) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322785372643846045710) (lf 6443188278) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 111830139851395718072385586) (lf 124807187578918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 95665967710215) (lf 122060556189758) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 927828390697353246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 963882478899740748) (lf 134704738771141) (lf 134704738771141)) (node (lf 208915598835820) (lf 124809469624400) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 122608365592719) (lf 113258624172110) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705583) (lf 963864886579478572) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609909481630) (lf 125352782102624) (lf 122609909481630) (lf 122609909481630)) (node (lf 3457327) (lf 120957017636878) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 720660612706942996) (lf 548883)) (node (lf 11476983971) (lf 9060483162) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 963865983540707374) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1022435872064864268) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624254603) (lf 3359083) (lf 990893083426488346) (lf 13624254603)) (node (lf 3020251147) (lf 98964502642716) (lf 3020251147) (lf 3020251147)) (node (lf 8560262142083443769540) (lf 963869284760207412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941733) (lf 1022431474957811738) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 86870345105438) (lf 990888686185218086) (lf 1204243)) (node (lf 8781505959783715651726) (lf 7895981169550786134046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 918836587021303866) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 138003608895536) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437539397651) (lf 117656670355510) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 86869875048478) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 113256140849230) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 7010438364923710062604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 855787293226024980) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 125352782102535) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 918829989951537198) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1022431474152505358) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112709673787531) (lf 3416479) (lf 120957420437542) (lf 112709673787531)) (node (lf 24741897609229) (lf 102260621656092) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386436) (lf 1035930175722176566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 138001461280830) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 94564040146951) (lf 120958896963632) (lf 29139004465171)) (node (lf 3959857203) (lf 837756396002263070) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 963872583160873018) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 14765490275) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132597514252) (lf 954865384644313146) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015911276699) (lf 810742499248603180) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 116556688998484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326229) (lf 7010591487311040937996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3424599) (lf 120957017702422) (lf 1368199)) (node (lf 127005338427555) (lf 1026907583170199580) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 95665968070702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022431474555158548) (lf 893027) (lf 893027))) (node (node (lf 87420906365067) (lf 95666437472284) (lf 14899708064) (lf 87420906365067)) (node (lf 130304007577741) (lf 1026933971449659420) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 113258019799094) (lf 121509793800333) (lf 121509793800333)) (node (lf 1712305) (lf 1022418281489170468) (lf 1712305) (lf 1712305))) (node (node (lf 47832447049751) (lf 927837189676056622) (lf 122059079778374) (lf 47832447049751)) (node (lf 101716973740181) (lf 8412553054010376405022) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623812) (lf 7822347340931912024140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15638143161) (lf 1022435875822960708) (lf 15638143161) (lf 15638143161))) (node (node (lf 105014166282383) (lf 112159112527948) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 7822338316140471222316) (lf 4228341807) (lf 4228341807)) (node (lf 1558312547387064346) (lf 117656200904790) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3227941) (lf 999881590177972238) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253521) (lf 3473761) (lf 999906879482658838) (lf 1253521)) (node (lf 7046897705) (lf 918829986595848220) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 837768493180338228) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 1022424877619511318) (lf 2056431) (lf 2056431))) (node (node (lf 3288473615) (lf 8926494748) (lf 127558248300648) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 125351037190172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 8456454198) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007251) (lf 1022431475763118118) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 927840488210939956) (lf 8560262135479863541828) (lf 5972893717)) (node (lf 34638441930775) (lf 927828392979054622) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705007206549) (lf 112158508269644) (lf 134705007206549) (lf 134705007206549)) (node (lf 1720444884832075838) (lf 124809469689944) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 8191210140627843104910) (lf 116557292978260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 94566322225196) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556769360) (lf 1035953267077333092) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309873) (lf 846767998940528654) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 972865490375082004) (lf 1204357)) (node (lf 1351717) (lf 9060712538) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1035923578652377134) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1044959917515800588) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3482023) (lf 990896381961420826) (lf 11476885643)) (node (lf 11745468587) (lf 116553870131228) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 98964502954036) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 124809469181978) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422740499) (lf 94566925910060) (lf 7231952430489609371686) (lf 3422740499)) (node (lf 3288719405) (lf 774706005648179230) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412365) (lf 927843784262795322) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 1130507972423172152) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707987) (lf 126452763508790) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 86869875097630) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135804250415303) (lf 113258154115150) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244301) (lf 103364831576076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3457357) (lf 999903580813508628) (lf 565253)) (node (lf 6641602578041397330052) (lf 126452763705446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 927837189206294574) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 124809469083662) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 3539325) (lf 936845490254381104) (lf 918813498284261508)) (node (lf 11068532859376786292748) (lf 102262903357468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301387) (lf 954875276826345526) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958097) (lf 124808529707088) (lf 1958097) (lf 1958097))) (node (node (lf 83418980732527781374738436) (lf 1035922481221517356) (lf 122060556075056) (lf 83418980732527781374738436)) (node (lf 12550840499) (lf 86867458834462) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1035930175722438714) (lf 6107586579) (lf 6107586579)) (node (lf 2023657) (lf 16846143676) (lf 2023657) (lf 2023657))) (node (node (lf 34636696870935) (lf 102263641866298) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224227824150620029082) (lf 954857684640120876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348809) (lf 116556689047636) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 122058408296460) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3293529) (lf 999889287296352278) (lf 204817)) (node (lf 1035923583082487942) (lf 783720896249823260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 95665968119854) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 124809469132820) (lf 909387) (lf 909387))) (node (node (lf 113811198713999) (lf 8925921308) (lf 122058542678078) (lf 113811198713999)) (node (lf 130304812884109) (lf 963886874261880860) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 116556554731574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 1022425978070679588) (lf 958547) (lf 958547))) (node (node (lf 118208171548823) (lf 95666572050478) (lf 990899682912272446) (lf 118208171548823)) (node (lf 103916265447589) (lf 7822338308443889827870) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 7896161338824648720460) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 1022431477910601798) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031895) (lf 954876379626373198) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309023) (lf 927836089560449068) (lf 4228309023) (lf 4228309023)) (node (lf 14832795852) (lf 8456503386) (lf 14832795852) (lf 14832795852)) (node (lf 3211559) (lf 7010456380421731205134) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646745) (lf 3424613) (lf 1044957169407819798) (lf 1646745)) (node (lf 15637749927) (lf 95663954444316) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 7822338320538517733428) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 124809469149206) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 8455946247) (lf 846773497975144484) (lf 5436219409)) (node (lf 105015240155303) (lf 125351037239324) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 8456503350) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 138003608813606) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 1026919680013271092) (lf 990910678565584966) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 8412670147600688250910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 112158642536524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 16846143708) (lf 3227907) (lf 3227907))) (node (node (lf 88521290481808) (lf 116557293256788) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819316910) (lf 1026915281362780204) (lf 12819316910) (lf 12819316910)) (node (lf 193520556769360) (lf 1022395190134030348) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473717) (lf 7674638246268285353998) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 846766899831537684) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 9060728922) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505150531) (lf 7822257252446690033710) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 124805308334094) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42333143965709) (lf 3506547) (lf 122060555894810) (lf 42333143965709)) (node (lf 11745452195) (lf 125351036895260) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 1026919679543509044) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 137999716450340) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 918828891043889196) (lf 120958896881702) (lf 14161191059)) (node (lf 11879702701) (lf 783713204902936606) (lf 11879702701) (lf 11879702701)) (node (lf 114912858316945) (lf 954865381624414266) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547829) (lf 124809469427768) (lf 16443547829) (lf 16443547829))) (node (node (lf 837756402512576650) (lf 8926511158) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124557991190806554) (lf 86869875327006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631447) (lf 113258154164302) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 122056529248268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3178833) (lf 720660612841160726) (lf 1613957)) (node (lf 8412526040113757855876) (lf 8456732679) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 954858786970566702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 1022407285298987028) (lf 15638257893) (lf 15638257893))) (node (node (lf 1171471) (lf 3441023) (lf 103366442352696) (lf 1171471)) (node (lf 103915728511147) (lf 112156629106716) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 112158508154934) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906709713) (lf 15235514528) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 94566456066053) (lf 990896383974686776) (lf 117108257235091)) (node (lf 12550824083) (lf 86869740535838) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 1035930175722487866) (lf 14295916691) (lf 14295916691)) (node (lf 16577667257) (lf 1022431477373730878) (lf 16577667257) (lf 16577667257))) (node (node (lf 1288063580368977934) (lf 102263507877946) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 103916399665325) (lf 1026915279751790636) (lf 103916399665325) (lf 103916399665325)) (node (lf 12691760790363645214744) (lf 117654187360342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391773) (lf 990910674673270796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1187975) (lf 3440987) (lf 999895884366217238) (lf 1187975)) (node (lf 3288670247) (lf 927836086473162780) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 963869282075590708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 124805308399638) (lf 614443) (lf 614443))) (node (node (lf 113811198828687) (lf 113258757996572) (lf 122059079548998) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 116556688949276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 1026938369496236086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 124809469263908) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 95666438111278) (lf 990906279982137406) (lf 963853893275631750)) (node (lf 103915996881045) (lf 918821193724297246) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711436586065756268) (lf 138003609075782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 122608365592731) (lf 1026933973664432206) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 954857687324721196) (lf 8523341855) (lf 8523341855)) (node (lf 14832795852) (lf 126452293746778) (lf 14832795852) (lf 14832795852)) (node (lf 3375405) (lf 103364831592462) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3424615) (lf 891800697484918810) (lf 1006739467)) (node (lf 12416589993) (lf 95665967710236) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 918833288486420532) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 1022407285701640218) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 86865042718725) (lf 122058408493092) (lf 14026940559)) (node (lf 96218744414351) (lf 1035953265466703900) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 126452159529014) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 98964973010996) (lf 122060556402776) (lf 14563877013)) (node (lf 1515577) (lf 963857187716382750) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 954876379022393422) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 720654015100207116) (lf 3449251) (lf 3449251))) (node (node (lf 10805772432) (lf 117656804655190) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 810743594062610478) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 1022408384273760268) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 855787292823371790) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286731) (lf 3359035) (lf 990900779202691086) (lf 286731)) (node (lf 11208532131) (lf 117656804884566) (lf 11208532131) (lf 11208532131)) (node (lf 21475295280) (lf 918829986595913774) (lf 21475295280) (lf 21475295280)) (node (lf 59930430971941) (lf 1022424876948422668) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9597722763) (lf 3211625) (lf 7010510430214329516058) (lf 9597722763)) (node (lf 3154485291) (lf 98962489376796) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 954862085505450036) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 1130507970409906202) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 1035914784774340638) (lf 1044956070835716132) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 8456732700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297862) (lf 8412634134196832010298) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 124809335144496) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 113254932594695) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1026907583170691102) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788950) (lf 8486466157483194499150) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 999877191997177868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7010555462912068419604) (lf 1335443)) (node (lf 99517413499043) (lf 1035953267547095140) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 837765196524503086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 1022421578547707918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 1044925284241702948) (lf 81000834017453136196747268)) (node (lf 6862972516324592599178) (lf 927843783054671900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 963872580610506806) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 15235252384) (lf 1958119) (lf 1958119))) (node (node (lf 14161240211) (lf 963864887317676076) (lf 990893084902883376) (lf 14161240211)) (node (lf 797232803100295312) (lf 810734800385507358) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 941365585509941392) (lf 963872580879171642) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 124807858847814) (lf 8523800631) (lf 8523800631))) (node (node (lf 837756402512576650) (lf 927843783054671879) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 810742496966901804) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191327264458147414166) (lf 1026937269984641108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 990883186882166796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3424597) (lf 891800697216483350) (lf 581639)) (node (lf 88859811120682653817520134) (lf 918821190502694940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 95663954804782) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908937) (lf 1130507970007253012) (lf 1908937) (lf 1908937))) (node (node (lf 81605370651179753903570950) (lf 113258623778823) (lf 1044936279357980728) (lf 81605370651179753903570950)) (node (lf 103915728511141) (lf 963883575726948380) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 113256140750902) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908945) (lf 138004279853160) (lf 1908945) (lf 1908945))) (node (node (lf 954862087049461892) (lf 95666437537838) (lf 1044956072177893432) (lf 954862087049461892)) (node (lf 11363716797751741530132) (lf 7896044219945569435678) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 46734814781461) (lf 1035930177198932026) (lf 46734814781461) (lf 46734814781461)) (node (lf 1908953) (lf 1044959920871243838) (lf 1908953) (lf 1908953))) (node (node (lf 88521357582479) (lf 954875280114745420) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685050028) (lf 7822257251347178405932) (lf 12685050028) (lf 12685050028)) (node (lf 14564368537) (lf 117656200675414) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 720658413281001486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253509) (lf 3375457) (lf 122058408378390) (lf 1253509)) (node (lf 7046766629) (lf 94566456066076) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 7527109350565335220276) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 124807187447830) (lf 1941707) (lf 1941707))) (node (node (lf 7600842271574514024582) (lf 125353251864604) (lf 1044953871544025176) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 117656066375708) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 125351037190198) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 1022421580158320678) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 95666572345390) (lf 7969930296323065118788) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 927828391100006430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 112156629221452) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884832141422) (lf 138003609157712) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7010483411371519295630) (lf 113258154016775) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705567) (lf 963864886713696300) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967029918) (lf 126452159529056) (lf 14967029918) (lf 14967029918)) (node (lf 3178801) (lf 122056529264654) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 738678309751390228) (lf 548899)) (node (lf 12013854883) (lf 126452763508826) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 95663551856686) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 124809334849548) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403045515) (lf 3391851) (lf 855787293628678170) (lf 10403045515)) (node (lf 3959808043) (lf 102258474139676) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 98962489688116) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 1022435873004388378) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 86870479323166) (lf 999895885439959078) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 774706003366477854) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 7822347331036307374138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564565) (lf 1044959919931719728) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029725442067) (lf 8926216246) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716906541208) (lf 1026907583170740254) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881991) (lf 1026933971449757774) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 990874390789013516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3342663) (lf 120958896734228) (lf 106501)) (node (lf 125905692598437) (lf 125353386295396) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182403) (lf 927837187193028654) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1022435872199081998) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835723) (lf 3441021) (lf 1044926383753330726) (lf 112711552835723)) (node (lf 26941055082509) (lf 102261024309276) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 102262903357494) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 124807724400708) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 94567060422700) (lf 122058408591408) (lf 29139004497941)) (node (lf 3959873587) (lf 918821190502891550) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 963872583295090746) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 15235514556) (lf 2023655) (lf 2023655))) (node (node (lf 156132597465100) (lf 963872583899070522) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015911211163) (lf 810742499382820908) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 1026937269984690260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 990893082486964236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3490135) (lf 122056529330198) (lf 1630343)) (node (lf 783718705347707014) (lf 1035914782559158300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 1026916379263762478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 1022435872601735188) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 95666571690012) (lf 891817190561988670) (lf 96216999387275)) (node (lf 103915460010125) (lf 1035941170838618140) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 113258154016822) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469257216176) (lf 124807187562532) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84022336846697872777953286) (lf 954858787440328750) (lf 120960776110168) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 8486340030305348829214) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623764) (lf 927853679464792140) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019664322756792) (lf 124809335308356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 122606352326799) (lf 112159246745676) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 918828888023990316) (lf 4228341791) (lf 4228341791)) (node (lf 1558312547386998810) (lf 125351037239386) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309861) (lf 720660612304289806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3490145) (lf 999907978994302998) (lf 1384593)) (node (lf 11342766245) (lf 927837185984806940) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 8486340042399976734772) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 1022425977131155478) (lf 1958091) (lf 1958091))) (node (node (lf 5435957263) (lf 9060712476) (lf 6789149506826970382372) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 126450683035676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 125351037239350) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007219) (lf 1022435873809694758) (lf 2007219) (lf 2007219))) (node (node (lf 5973155865) (lf 954862085975212084) (lf 122060556238916) (lf 5973155865)) (node (lf 31339772698647) (lf 927828393113272350) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 112158642487372) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529086) (lf 138003609223256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191210140627843072142) (lf 116557293027412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216607263) (lf 94566456442924) (lf 69823216607263) (lf 69823216607263)) (node (lf 193520556769360) (lf 125352782299236) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375413) (lf 990883187016384526) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 120957017686036) (lf 1335429)) (node (lf 55528357437477) (lf 8456454149) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 95665833558062) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 1022398488803180558) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624369291) (lf 3359091) (lf 999903581216161818) (lf 13624369291)) (node (lf 11611234467) (lf 117653515976732) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1035926877187604532) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 138003608715290) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 990893084231794726) (lf 10134659219)) (node (lf 3288703017) (lf 774706005782396958) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 8486430117691059191866) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 1022424879901212728) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 126452897726518) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 1026907584781385758) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311441649815) (lf 1026933971449806926) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260685) (lf 855771899526365196) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3440975) (lf 990899680093700116) (lf 1155205)) (node (lf 8412490009117514285188) (lf 126452897923174) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 954858784554647598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059530792) (lf 138003608616974) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 120958091526192) (lf 7527046280383705464964)) (node (lf 11068532857727317475340) (lf 102263037575196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 963882476215304246) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958065) (lf 138002669240400) (lf 1958065) (lf 1958065))) (node (node (lf 83418980840614172431630340) (lf 1035922481355735084) (lf 855787295641944120) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 86867861487646) (lf 12148170915) (lf 12148170915)) (node (lf 102157552558725185994768402) (lf 102262903619642) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023641) (lf 127558584074344) (lf 2023641) (lf 2023641))) (node (node (lf 34636696870927) (lf 1026922978548154426) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150619963546) (lf 963864884029079596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348761) (lf 1026937271729553492) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 990896381021896716) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3342681) (lf 846767999477399574) (lf 335889)) (node (lf 1035923583015338118) (lf 94561624227868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1026916381008625710) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 138003608666132) (lf 909355) (lf 909355))) (node (node (lf 96217938911371) (lf 9060139036) (lf 1044939577892864062) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 116554273030172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 116556688949302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 1022431475628900388) (lf 958515) (lf 958515))) (node (node (lf 118208171532435) (lf 1026916381478387758) (lf 999906882167013438) (lf 118208171532435)) (node (lf 103916265447573) (lf 918821191442595870) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 954875277229064268) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 1022435875957178438) (lf 1007675) (lf 1007675))) (node (node (lf 122606218076311) (lf 954876379760590926) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341879) (lf 927836089694666796) (lf 8523341879) (lf 8523341879)) (node (lf 14832795852) (lf 1035953265466703962) (lf 14832795852) (lf 14832795852)) (node (lf 3227943) (lf 747685508603494414) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646761) (lf 3457381) (lf 747685509408800794) (lf 1646761)) (node (lf 11879653541) (lf 1026916379263352860) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 918833286070501428) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 138003608682518) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 9060728860) (lf 990888686051000356) (lf 9731956877)) (node (lf 97318524477583) (lf 126450683084828) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 1035953265466703926) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023603) (lf 1044959919260631078) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 98964368424965) (lf 122060556255302) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 8486457123895660675102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 112158642765900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 127558584336488) (lf 3260675) (lf 3260675))) (node (node (lf 10805821592) (lf 116557159055444) (lf 10805821592) (lf 10805821592)) (node (lf 12819316894) (lf 1026915281496997932) (lf 12819316894) (lf 12819316894)) (node (lf 827491) (lf 1130484879725854732) (lf 827491) (lf 827491)) (node (lf 3506485) (lf 990888684574605326) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 7231862348601457147924) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 9060712544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 7896044228741662457902) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 137999447867406) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 3539315) (lf 747687708834709540) (lf 42334217805837)) (node (lf 12550791339) (lf 126450682740764) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 1035926878798266420) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 124805711134758) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 927836090164428844) (lf 122058408509478) (lf 10403111059)) (node (lf 11879702697) (lf 783713205037154334) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 954865382027067450) (lf 14027448521) (lf 14027448521)) (node (lf 16443416757) (lf 138003608961080) (lf 16443416757) (lf 16443416757))) (node (node (lf 86871821664394) (lf 9060728886) (lf 86871821664394) (lf 86871821664394)) (node (lf 105016045559987) (lf 783720899202629676) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804653068487) (lf 113258154393678) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 846766899294666764) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3244369) (lf 747685509140365334) (lf 1105927)) (node (lf 1368103) (lf 9060728956) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167501956) (lf 963865983809404974) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908967) (lf 1022408384810631188) (lf 1908967) (lf 1908967))) (node (node (lf 25840603766799) (lf 3473791) (lf 855785095008075832) (lf 25840603766799)) (node (lf 97318390292621) (lf 1026932871938015260) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 112158642372662) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709681) (lf 16846127264) (lf 15906709681) (lf 15906709681))) (node (node (lf 117110136283283) (lf 94566926499884) (lf 999903583229427768) (lf 117110136283283)) (node (lf 837768498751226002) (lf 86869874753566) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 102262903668794) (lf 14430134467) (lf 14430134467)) (node (lf 2007273) (lf 124809335259198) (lf 2007273) (lf 2007273))) (node (node (lf 88521357615255) (lf 102262903357447) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916332548268) (lf 1035922479140749356) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564384981) (lf 117656066408534) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 122060555780108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253511) (lf 3473755) (lf 846777895082197014) (lf 1253511)) (node (lf 3825541159) (lf 954857684640038940) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 98962086740020) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 137999447932950) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6420178585566483398790) (lf 116557292929052) (lf 972891879459455056) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 117653784674332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1035945568885194806) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1044959919126413348) (lf 811091) (lf 811091))) (node (node (lf 963857191877664902) (lf 95666572329006) (lf 999913479236878398) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 918821193858514974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237829) (lf 954875279510765644) (lf 121510599237829) (lf 121510599237829)) (node (lf 208915598884980) (lf 1044959921408114758) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 105014031999119) (lf 1035941173053407310) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 954857687458938924) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832795852) (lf 8456732762) (lf 14832795852) (lf 14832795852)) (node (lf 3440941) (lf 855771899660582926) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1812045835) (lf 3457383) (lf 120957017735194) (lf 1812045835)) (node (lf 15637815465) (lf 98959670804508) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 927840485325258804) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1022408385213284378) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 918821194462494750) (lf 990899681167441956) (lf 10805715085)) (node (lf 105015105904783) (lf 125352647884828) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 126452293746742) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859795) (lf 1022424879364341808) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 98965107228724) (lf 127558248792168) (lf 12416458905)) (node (lf 3825655861) (lf 963857188119035934) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 954876379156611150) (lf 48934106587159) (lf 48934106587159)) (node (lf 3514795) (lf 6124958620587021942796) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1026938371710943318) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 810743596478529582) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 1022413881831981068) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 120958896685070) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p35263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60496dc10500f14b661f183e5182d4b5e0838078a5ab1f2c3c352d382fe4b4608381fca59f48642ba52c9a5921e22966c105259705fc0fe52c9914220fa963c04906211f3645087cca58b28ac5178078a58703f403c52c1a312100295fc18300f1068e2df85d88343068c01081a0a3871a8c39291c2a57b0b2c1e152bb863a4ae6355830ca3b7464438591da8ba70e6495885d28af7098c10e45738ae61bb42bd52b7882a10342b852b58d121d82959c33d06764952958c811103a218a957c75707c64772956c5f3239b473442c437b8e5a0dea955c10503f52136451884ca55321c441d52a7903a20423ffc7ff10ff225443f522d8eae0f8c91652a58eae0cbc1f08394a547115c31652a1916e201c3b4c7530ed21b741ca529f90d217c294ed1d1115147663ab83cb245946363ab83cf032646341cb865d23b14a6e29785caa5331d5c0c985cea31b0f3c8c65297838a07da94ac8ad10d148c62fc9230a5271c8c34d876686f705341bd5291888e187a925c86f24954a3e28d850aa51b121403c478b8f160162945c8bb0ecd2016432880491231e0c3b3465f9122197a944c6ab061148be3a887250ed51dee3bd88aa8f071d5445b88bb0f061dec454885b245e193c3b0523f8eaa124c343923ea50f0a7c33e528590de22cc430924a8ec71d54437924b10b21d9c3c186d10ec54a0e45c8858a4971d542e785cd0caa492a3b6c7530ed94a06038807503e949fe350876ca4fb1d4434483150ec249ee2029279915622b440b51dd8e4e1daa437c751116e22ec3c1877b1152216c8ee477f8efe21ba93bc11f033d49d608f8160a4cf1a249338766a4e714ec29e802c8b5b1a1c3ad45a78b5a1bd42d352718d461d4c39383eb0ed149be354867ca4db128c250802c8eb71d4c3ad923524d71d4c391869b0ed1188e2fc8622a4d3126c92047658d0e1c2c3b25267a46a1d82932c27504de1852931c5ff0c060942446c783111a197a447c65f05da223c45687e2a4c3197c45488b9111921863bf8860a4bf1a1c92ec75324b21d6c92dc8a90f06216445b91b2a4b3125435087530da21b543b391cb0b95495e456885aa4ab127c24e802ca4a71d9c8e5d1cb10b54946014819ea49f025c20b81270059493691988bca4971b6c3b352498c02180c01652478e4a1d9a922c8b1106b225441a52438332066c01652418d2e481a91fc8bb0ef6216c45b878311521d6c36a85caa47b1d4c3b4523b841e095a91cc0dd053e0fc41865237853e0c3291ad227116d48963a98287244948ce451887ca463111c311522587b60c543b7922505d9470e3aa828f07ca06448e1876ea45f1d542e586d50ebd48b61978394a45714ac2c247678ea61d9a914c859244f22e445447e5912a1f92912c7e5112a22fa911c24f0d5e094a910c04d049e1abc8f3478b91261e2a90fc40d08b50da601d826f040e08e21afc35f0dde0da290ec10503f902ce01b82cb0165486e08e811b0e09439e19a83b2a1c700e438b87190291431e37b87030b4942ee2c485910e0942c686390b104da42ea863c26904d6431a86fd0e321ce11d486f50e388ee11cc8715219807205ec03c52178c4e11fc8fe52158bfe18a433e5213840e08da908c71906c5483e027841309361162906c27104de0b62905d2092416117c22e84f3081a134a905c47908f6134a904c4fb2305481e3ac82990cf9481635690af893619f2853d09f215e096c853509f84c2099c84f51fd809a47f2850c26b04ce4282901c04d04e601e2900c119028547fe08c817b028547f6129802b08b9167e2cf859b0e0947ee3ac83f6a3f30b3c8f551f7871e47d638c8366a3e704641ac8142a3e347ac05a91ef8d2e0b628f6c0ff03e547ae01b80b28f97229c3e551e5809a47928f3c26f23cd47a60bf81faa3cf01341038252a3cb094c00b8078a3c701341388254904f229441351e18f061d8e4548762a3bf1d44403880f0f061dfc454886123bb17342e786d523b7193c3b151d98dc617423bec21b0ef920ce3a9872707da1dba3efc7df0ec622a43c18807112e0e5432d86e48fbf193432886e5072a226c451880a8efb1094387809f0bee184443a877d0fbe20cc8ebd19f0cba12c28eac06d0b91474e3588510a3a322e440351cfa36217b28e6c8b910cd472e3bd88ba895f145424884aea393114c01651c78a2a17ca8e2c3150809467e345919ea387468c1cc519b8bee1c44342919aa3830dfc20151bf866a0d9a8dec8590a5a10943c188450a9946ee2fe8612a3731ecc450879ca36f085418982b2a36b0c4c15a51b38ea61a8424a87670db6172a40dc8c3080a1e063c0881aa363461c43341bb829a06ea8d7c7610ca20e52216c42d005946b611991ab8bfa10d430c51a98e1a1a243ae51a78ea6469a8d0c7532341469e3b5876d0da2192c3ae5197872e1b5c8cb51a58ea606248d0d1a10f0622a43af86d10dae1dac1cb91a3917620264568808a3431d4c40388b7072e1b743b5519f813e0ada8cec32d0729466e10d8610a33314542f65197873219443ae51958ea6216442d87830ef622a445d875b0c961d9a8c9c65f117622b444751918eaa14b42e5518f881a11e438a8717087546363aa81930731462e18a86a307b610043b49189902a461e45c88b6a30b1dfc46041f9813e06b20fbc1f700da07e28c1c41308c14606248844709c5) (ReplayFast.packedGroup 6 0x872213c035084d029601780a4814f00bc05340a1805e0282051c02f014502a601780a882a3010c0a8414f8086053a09bc031026d031602080c48193010406440c78082031a065c041019509160228244848f01141234243808a090a214c035085108860198220827300c409c4135806204d2225c04708951136023844c8893011c224444f808e113a3b5c7530ed518862fc86208f7b22b43de478d91721e323bbc8930eed1f6644987d88f2f224c3cb479f91261e7a420c893108120b6449882c8eeb22843ba482b91422222411c8a110451f5e45087d68f6722843d947a991421ea240ec8a11055200640e88008ff320743fc47c7903a1f1a3e0c81d0f81212e438884e908f21c442547c590e21f123dfc8710f7d197e44a865e8fe7228c3f948139146211a29bc8130a6d2096409882490af204c42b482f902620ba421c86511151fb643287ec8fb721943ed47cf90ca1f3a3b9c8a70ee5208645388208ee322943b847d3914a1f4a372c89f0dc91e3e44e86e48f1b225c3724537908614da02cc78f00b11e1e3c680588f0b1e1c02c47798f0a0162008c77900211dde3bb80108eeb1dd400847738ee60042408c811103a230c91e485b87ce064c1cb86e30ea60e6432e86dd0cae48f445d88ad10b6174293fc75324fd0e563ab8394873b1d5c1ce43978eae0e5a1cdc75707351d863a887608b9f1d542e745cb8eaa172a2e6c7550b9917463aa85d08c1f17dc30746118bee18423bec68b0ef94d7e027935ea6c3013c9b0535d80924d7296fc04b25bd4c262ff9308a687146c9a152bb852a4aea91dc04d247548861379220a447013491140b3820202ca932c5fd24c9487e027921ea4731ac491c5275809649d29b7c6a1248d439e3ac90e6a413013c904521384de484a8ffc03923fd485e13a9216a40300e490051f9811247e2127c04d049d0946026825084a701341294257809a095a22ec04f08b91186027846088b7013c22d4459809e116222fc04f08bd460e027918284ab013412a4237807608da1ddc759077502e601b80b8816b00dc05a42138c06084a20cc6010831051e01c8146828b00e40a241438072050a071c04901c5039e02480e68c6317fc318415b8096056a0aec04b02b90586025816082bf012c0af40e58092039206fc04901bd038602480e0816f00dc05b40bb806e02ea0acc04b02b1052601c81488c2b17f430a46178bfa185a317c5ff0c5d18b62ff862c846b00ec11a423d807608f211cc03b047108ee01d823a887300f421c4437807a10da21ec03d087910ee01e843a887f00f421f43b38eb20eca1dac75907690ede3ac83b687731d641dc51a98ea246a230cc5fd0c314d8e0249362a6af1d449ab46138d1a184a988c6912621498e0269262a31f00f48c747718ee2004228cc0f508ce14629b6c0df01224dae049867ca6d3117430084150e094d9e382812910754d9633a82a505461c148c2c53f0a8200b241dc6750ce60264924476f8d361882273c7530d42139c3b7918510754d8e07e84f126b94d86276935f8826116a9aec09301c14d6e024804d06154d66342821b05654d5e3aa87531bbd4a8e39886a90bfe18fc951534fa69e013c2d353558c0619d411c82daa6a7436430590a4a6a316fc2d3534f8e62169c2d4841508b54d3629c8576a69706040fe53498a824d1e2e185aaa68b1c5c2ac8704a6871aa424d850ca68340148af84e122b54cfe83f904d03663f9284cc01b003a067a81bd037213206a47dd48078ea2201a99ec28f26770f9499d52958bea22ae94a88aaa6771a8c950c751254122de45c88b724d54ce638486810ebb1d443ae531d8bfe4c7299bc7510d021c243ae88ab115a205c20147e1912a1f8299ac7fd115d4cce24a9190a66338ec6fd932f835239ea996c3d707b6251a995c6810e121d6a994c37d08054c9e01c803b0e3246fa992c72d0fbd4c8e8c48402a643264c4ca86810eb543be51a83d306560dfc2fb869f0e56090487783750c662004310881d11054c7e14791d88ebf1d443af519d851e467298ec63f0e5e4c2298dc52f0b994a863ae9227a44e4a8241cc895107147861ed83d112913e567ca81a920f1201e8f08806a63322d43c08400a62f162c3824877843621da98ac33f0e0921de34285f70e220cac1bf860f068a21dc44a87f4a6270a2c8ec5311806e00ec18e829505b521f618a887ca61f0cac1bf8374a61b086c767530b84b63bda88ac2f305f20eea80ec039007604c41e3901ca1df00ec01e90ef2232182c88a53098d4e18ba43ec28705d9216642c88b910ce17b2309c5fd0c2520de43e88a3106d184e38a86430c254c1e45b88b910ce17ca982c91f24ba24aa981c5bf0b494c0644a88768f3301044528799018d4bfe3ac82f907f14bf602080c707de032297dc75925f30be41fa478991421e2402c45198a324b269648058a5ab016496a821ca5ef1c2434085f706ca0854307875d10eb21d445188aea5eb0bd412847af914a1eba979c87f10bd4b6e0bf92da913322b444c86e4a5e316044ec47a7914e1e9a977c5e31eb91e863f688650f414bb60268ef4a5d7043c0a852df82ee056296cd2d925be3162974c377117a1ff645187fca5cf1c4444dc8a311361b923f8c8ad0fe121464508850a5cb22943cc52e387a20f5c65752e1851648b296fc3df1a011e4e4538792a5bb)) (q (ReplayFast.packedGroup 6 0xd6411e47cf82f60e3c1a08eb7214e397c7508eb11d3a387c763804302d200d43058201043e03bc3e78786a97f4bfc2f3850ca977126c30d857d2416135ca53827d0c02180c22e94b308c652ec28085e7213f078c0e88eb91d6a3a7c7578ec5213e3a6c72e8e1d008a00d4305816901de52f63c388430c7152ee30d849b0a1a0be41d554b78d1e146c24d861b295215f490584d70d5252eca5b874905e21b3aa5dc101297152de347851b0936186ca54857d2416135c35487490d9e09f4a5b54b98e921b3aa58d1850b5152be094802ca41711e4905445184fa013c24d83af08a6114403c81750b521bb438186ff0a7252bca58843b09ad52de15f8326a96b080410e54b3859208daa58c59f0cfa143415f94aca95f013c2fe86150b3e19f438282090a1a02448c254a98e921d0c39c94a8886746ec219920aa95b0be407d8326a953146c354868f0d9e0c4c30d83c906fa0eac18e8321295210cc22894ad26321d8499c868917c552b61e48dcd258249aaa54c49b07560be428682f104fa013c1d7889500f20e34a5483f70bc2482c22e84d7004a47aaa54c49b0eb219f41e38ea6875f00f401b84d6875709f4027849b07ea0fec3ac94a9295619f492083ab07420ebc193936900ca50eaa55c6010dfe11742f0850d03be16a2a54c27d009e01ac038807508f20c9c1c784d7240e0a641de8335015e0b24924836702320ee2a53c2f528194c1e983876ca7b30ee49ec83b4a94b05f40a454a385320edaa50d2350ec1527e91a875ea93b16cc098852b0a9d526e07f80baa93305cc0af54978f4e1ec2a4ac089033d524e07b80baa9231a8c91e4fdf83663f7aa47c7f3068d5236389948b86fe0caca44c131068d521e93c91c0a90b1c2c9c054838b6617c2a24c6832891520627d85aaa8ff124c258547d82621542a3dc78b10a616f2435c86b0be151e69b283b2a8ef1a1c3b05475823e056aa39c6db0caa172aa38c3d924f951be1bf832b06ed51b646088b3234d51ae368875ca8d31c7c382546780da0512a32c6ad0e66115c316546384361c44307546187da2192a2fc32b1135517632e839ca8b70fbca2cc6a30ed9515e385875ea8ab19443ae5453852a0b72a28c2950619513e14a867ca89b062ca25c52d0b9951262128610a88f08cc1b35445866a4d948735443874e1c1294cc49325315106936867ca70b1c749c2543f8eba48d43b5543d8322477aa1dd365077150e638e91baa86f19642e55435810e00b2a19c70d0eb950c634482b2a85f1c348cad195249550b60b88158a8570cd41dc542984661852176c24105d91ffe3ff8374a84f17e4395889aa84b0cd41da542390de1daa933c6a524cd508615283b6a35b1c6c8d6541f8e1a1d7a952c28b254950763c688a885770aec1af541b8f121e72a0cc1870b9d505e1978396a3bf477c1cb541582ee057aa09c0ff09ad50463fc86e4a81f126c2f2540d84e60952a05c06f00e607d2a04c0710871501e0fb90e8a80b01c40fd54038a7215d2a00d07327ff16048bb53fd885615c29fdc189072d4fe619a8362a7ef0e8c0d042d185a219f29fac17302b14fce3d38784a7e308cc34a8618a7df1c2c9bc922923e14fb6196839aa7d71ac433e53e98e4a16cc9f3c76b27cb46c42f851a587ce46929f1c29907654f8619a8704a7bf1c2c2d993dd8ebe4f6e45585f0a7b30a7c1fd52c9a592145a9ebc86111821daa9eac77b0eb94f4e384875c81cf024407353d18532439a9e7c2a3054a49ca9e6c08b23d54f2e11382d8a76f14b49db53c991661efc0d653c78e161c942d993bb0be14f161ee927ea787104421b53c1830e0eea9dfd1950b96193c32a93bd8eba48d43b353b78e16462c8ca85cb11764eda9ddc86910ce1dec8c3875d0c961d9a9dcd1870b964ede32a8766867f008c19f53b590c217329d8d2652762093a9d9d2350eb94ec61038614a75f103422c53ada6f2145494a53ab8eba4ea694e8396a74f1534256883510914e9629c8570819f0a84067830ca74709d412753a191661d729cfd2570b954e76213882500b110ce349843323754e6e14f8310a73321843c75397811e037a9cac17502b14a7e8c5929ea72709f41c75391861a0c3c14e8252a71f00a49c6c17b02854e2e14f83b2a713023c0735387a436050a94dc68325354e161198360a70722ec92b91f0a7031a243ae518ba4ae1dec8c5537f8f5e1de29bec08f01c14dee8e685f0a6f31a1c3ae53778d261c6c21a91baa6eb48a43af48a58a2a22929b9c68726364dc6914875ca6db4a741cc535581fa03929a4c83910bd4d1e08381f4a63714bc97bc4930b954bd624a85caa5d71534409885ca5b7062c95ac4930b9d4a6e212860ca52303ec0725267850e197a284c66f0a11482e206845ca3e71dc43bc51f18926464228cc0470a3147763a892f6a03b0d0480e45d38eae174a8edc75124cd1f7e3a887dea35f1d448d7519d80924db28cbc5fd26a9462e3a891daa30300dc8f851158ea2465a45cc753231522b63949290914f013c90548a58d3a46023b7c5f90edd228e0a9934891431d6488a489f8eae467244ec04325d5225e02692f4912b09f496d48938ea64c6a445c731268d22263aa929a8af700cc2bd48718ea24ad2432c75323b9213e0bd91f287331d5c1cc460d8bee1832099c0310265187e2fc861e843f00cc10f421d8066) (q (ReplayFast.packedGroup 6 0x51aab2d20100be556aaa8c1712aa139f62fe86032ac938e67418e7d068638e2ac0c60b1d5d55fe07183f503cd39be02380431cdd55f637986ff0bfe18042d585a909e6116aabdc0d30a1955e62ff860304a555de2fe860304f608e2abaceaf0a923ae2ab9c1912ae314bc2e6556f8bfa18042af843a9087210c3c348d38bfe18042c7845c91a323444698078919f23344678078aadb12fc2408438aad70dbc72e555b8072556aab4c17b029120961a18eda885301644128428aabb0f44aae55678206149aab2c2790471558e388860b0689558618e83f4aabf3d6c7b685811ce955761eb8caa8a33138428c555b82320224924555980de07f2aabc5632949555643192a7072d554e24a85cea8531c74a1454bf82ee52faaa8c1170285553e206843aaa9b09cc129554b822e05c40ae5549840e08d2aa3c10123d5442e175910aaa8b0cec15183b2a74718c49d1862caa87186413d91baaa831a5c16f553f82fa4802a9ec1010212135aa9dc7390e861c12a09c107282554e634795378a4a54d607f84d8aa6703e49cb46b98d8a1ae433e5525809601240f84a5594fa2954a928a70aa5f04149a54a7b8a5e174252aca7d2a5e295453d55318ef64ce252aca550ebd54be4549283230e4a4c53c92a314de46cc539552d877207741fd552b8bfe1ccca3455298aee13342ba54698a7251a2a93c7250a5e4efaa92c72514aa29cc29793bf14f5548e2979520915b17e445655218eba48a497a551f90b24bd2a8ec32b0e5a1e32a8dc14d209d54660ba815eaa2f01b40ac52058bfe4812a8ad187252546ae38d91aaaa270f5c91e5511a47a195c1ca54119d3a0caca08550fa602217aa86c63d0e9d542e223936f117e20e4271437782960dda52aca5514f94ec697a8a7790c222cc3b04a5594aa29ea534c28b0729295638387090e1a29dc53493b111761dec34686430c2a08cc4388a54a7631c2453b8707252629e431e868d27624c72a84c4350c2529ae1eb8a6aa35b1a5c8d6550788561062a82c3ed0375540e37b8360aa030cd48df836102f60512a7fc181268d53f68c3923ca9f71bd43a74c1b98360f8c60354298d2a50a2a22c7592889054e013802102a652c2a74d21b29d1048e0ae81218246048438254f9810e03dc8f580b5214e037c3d1c49b0d62513a006c00d000a13840638449105e1e8aa7bc24d0d5e0c22a7ac0f9038207caa79c56329d1538ea718778a9e31524a77c10f026d1376330866f09ad135626e866709a953b626884bd0cf953ae19d82a3077153a60bc8144a9cf187412254e58d2a1852857c43b086e1a4c85754e38f5e1f4c0a7824303620b8c06f54e1805e03cc3bc54df804e008c0d254dd8e3a1862287c5490812109a284c5090a1d41be023804320dd1fb63c387ed0635536e1ed83cd07a632c2005c14f0016090aa6cc6e70dea15d2a6bc07103f95356330866f09b1513e34b944e8f5b20943d654d380ea07f23ccc0830f31534607f934aa99f52940a28719243553362358788a997199c33d82d8899312dc264867c8acb15542b28704a99313d407154c7824a02241d381a4a98b049438254c3821e04d2105c20b04715306137824ea97f165c0ae54bb8e2a1852a5bc11902894bfe97f8438a95704440d48134a953022405a54a7812a067a97fc63b08b54bee1b78201048d4be603e80c701461e4c3cd528d8266525c0a851c980da149a85ac5630289429e04380f701c11da68c391d10ed11b8636c86e1213f48f4763d1a307293aee045810301693ade8c294b10b4a055c8e44eb184ee08e2750c279046d3a76195837f0689397e08291e89c5f1e743d981509c3f00f4946485587ea03741fb40538a361aa4347805329711f3e438929d262510ce38f92730aed0eae325923c85eb1b741ca42f1865e33ba029c6a90a36126c178850d00a609f4a56924125f10bc6029868f0a361aa43a486cf05e2079472f42f18a361aa434787490d9e014c24d850b0e861ce417a82f10eb20fdca53849b0a16013c2f0920b114e10cc3e784d685e3126c33e82f107550bd613e931d05ea093c1fa820d0eb219f2429c0ed2169114604180c680ab03bc7ec40538e921bcc2ff86eb1c3e146c347849b0d521b3c029805505f207941d58506875f1a8c14792a080ab1aa428d868f1c3e1b3c02985ff294e09f437985fd0c06126c28594ab08f2135ca59851b09361aa428585ff0de652ac23c8463213e1432029c5ff294e17f4300849b075e129c26f8e9d009e11442868e2f00aa135c9058479087615f42d088950a8a3974021816900a611dc415c4731ed1014e2de885510a6210c420805300ae145c77682611ed1014e31b80531ed1015626f85ff294e3a742288e2f04fa17f430184a7020252cc75091e91d8a011423b82610c6e20ac41f8eb500a7145c02a80531d613a867648eed1dee388413384731d413ac696480ef1c3938be2538f611dde3dc413084751c5e3a860778517107e20ac31b44518de61be42ff849b0a0203ec17c845101be482c04384d69d3b126c74e850a9c3f146c347849b0d52387c285850703ca1d243678e9d85f20fea72fc0fb05f24bfc8ce4e1f8c36146c347849b0d52013ca54857d2416134c26b94b70e921d0c39c86130d9e529ca5d867d297e4bec3e7c49b0a1a078c0e88ebb0df6040413e85d90aee486423187cf0592) (ReplayFast.packedGroup 6 0x1a44b53c29905b15a96b4b94eaad470a3c99c929d23b15a863ae88a923a20f4439391d90cae5a52b4fc6ab052a0c74348830906d20b62b48c8a90cae5a42b4ec2950d2219f22e9c1930eda1dac32b86550db6174ab4dc47f08b15a663ae923528c15a5e0118027033d3e7e04f8f9ead2b4ecc91e53fba8664a7444f4a69865a4fea29ac32d14d1045629a81149d6f178475b543b8eb250eaa3cc75928f142be23c90aeabe71194af955b182ce56c29b2c75926c94da6027936890231c9c408567388ee59ca187c1b3061d580e3ac9602abcf020caf3400d81de00320a9c06702a550b608b942caa171a84a8546e18ca61b828cbc663232d4b5e02592d6826705ac09942b981e20ae2af4c0ef2bd1578623895e0ab9f05a4ae755dd81de5772b3ec1c503e94be607592f88a1f11a428754f182d253c2a73c26129cd591e23f967cac17127cb234433827e10caaecc0f72c1552d612d94b4915b1a7445654b384ee52ca429c0ef10a5015607a80548edf1c8c3b748a38e62228a44ec1651139225e1388896909f00e4427558b810e5762aa7c4792a9d55be07b958aa7e3120cab753af8e3a4fc29b0c479275d48b623d9360a443081c910521f88f2487a909c03b242520461f188112459598e19c9662a8a70c74a295693a54e22d43af5691a3a20e52b47c1910b9d5a363219428ad1736d4b478d1f2d160f44b46568fad1e35643438db2ad1f5a3c14c87591b661a046d785fd2cc235ec3219429190a3694a0f878311524a0c8d9568f97b61a246d9568dad0e1c9c669568b865e334ab44d2b107355a1e3258651213d4afe13e92bead0b22643fd837486b705ec0a4835b2bf958ee21b963b08755a0e23980f50ef1185e08180ba8adf1c6c30b455d8aba15bc3825681808605a43c45439846a50e411b55c180ee01c43558326a6d703ec07195c126d559fe150830326d559f6313845aacf703f427b967983b64df2b3bc6a90d9e199c28656758d62142ab39c26d2ce305bc3c448238d221b3a001c03510461e240018426acdf0404b24566d81f64e5ab35c103098e52a2b19c17d2c660512b34c1072695599e07e80e2accb025c04a867ca4cb49941295663866e00b2a60c20729815986354849b2cbf1a3c33e52d782e64b5a9f0c75927c15976347849b26860bccb2dc0fb2339124624884acacb350cc195941cabcb11ec22d51b982f207ca187d5e5022646e2183c30f0ce20c1ab2bc8c30ed920cea8287c7118620cab22d64509a55956924918f081a1c1419d802caca722c49808610aca318042fe843aac9f03e49be564da8c254143e288c0ac9703fcb24c08923d5591e057829b0131591634b91eb09a9590e353862cac831a9c36750f5843643d209ac10f0269530e0b294c2a15f4ebc20690aeac7f1a3430a55b1871256c40a755f188b257c422e54c5824e5312b1ec07d2c7946ae34991aaaab301ccaac563d81d6028ab1dc6930c290b0e161867cac3b1024b0e56398402090ab1bc4c9016958d601a846d0f1558ce00e801502fa121c03c563188fa01e23a2c73d0e8a486ab17c1cb03e958b6397862cab33040cacc48578e821cdc09042e190ae58b216bc2d70cd20b82219c021003a00540138432a37346e40a7562d8b0216f2b0fc1a92c3d58ae242843aac5311fc22e5627899a02d2b12c0ff0169588e2068479086d588624185c8ac3f01fc051561d88ce1122b0dc28100f158660c0961781f207eaad8c8050f6d04d60b281352b6151d60df9474ac2b01f407580c6ac2711c43c2561188fa1162b07c11f02b9583604380f70169582e85383f12b155826487890d00f1581e0449180ac0b046485a54cd808e5332b01c719066a42eab00c015003a01e2affc013003601e2afbd5f7028957f690d8144abb7075caed55fb881e10e2afcc1432bef438c90d55f58e621cbc22e55f3808e10249ce55f18d5a18baaf7c357271957b61ab91feabd7022c046867cabb7164caed554984de5522af4c4e1018d579e0d982e7018957960d98450ab5b00c4ad655e3806205b423995acabc3102430e844aabbf07649cb55dd80fa12ac05255db82ee51d2aecc0f723d5575e01b80ff00f113c627884f90cf9575623284090892109c4108828aba70f3444f52c18e4e0f5c1bf92c12479574627e85030cf90bce17982fb0cf9573e2c08150826704441a1813285730abc05242b18562194415c55cd88fe189c9af55cb89fe4d72ae4c45f08c201c4ae3c02501c542d60be90b4ab8b140422c51d580e2475210fc25b0402087aae1c5390b7e1c5c2bb4135a92e04d208ac113022a4e642e844db8d1e136aae0c09105e6038aadfc083018956f616c82df020202d273cc5811cf156ee1f881a4ab7305f43a755b7811e4922a8fc52d2a3d56d625580f3015156ce0b295b1821e053aad7c60b1d9d565eac98f5308da3da2985d59726163b7aad6c78b0f5604d2ad5c03b006e0b7aad4c07f01413ac62fe86031d61569e03a94d6ab4b03d40768e2cab4707f4752417182e2045c0a255a1820a567e0bc81fcab3b05e4acdc0ff03f9566626380b4ab2f099c1308ec8ab2b00d40198ed2ab2711d42388f4aa5ab080496a4f278c3a3c9aac8c56b099a10f2ac7c01b00ba02d21acc3591cf9563602280411c41562e04380e291a711f4469558982e6561e0e481f2ab0b05e40a455838232)))) (q (q (ReplayFast.packedGroup 6 0x48f2372c6e52fad02dea4980b709461432bf3c14100f15b3e14a96ceafcb106c2bc57db8d625f6a2e9c85b2346174abf1c2950d560c7418457e1a54e230c40788610a5e48f4befc6550ba15f76355830aa7e74fcc09b54178322505abedc0dd06155f660c896e8afaf1a8491e478d8d461e32bc4c32f07c65e22beac29506151e3eb06830a8f1b1a8461945fb8bee10943c743318bf60cc43c657d385320c9a38ec68d086f1c7421b57b5ad0e5a521d5c52d07554a9624d97b49ae337842128d708c5b1a9c399863b0c59194e40392a487570eac32686532d295f46337830aaf9f2f248d48c6caf9b1154318541d8bee507499c445388a61062be5c04b0092079aa47d48f115d5f261458810af8f1ff41ba57c580de03449c85437915e22a444d9283286d5f0e0908160af8348d49b757bfac1a0b6aa2ac8090ef651541ca40a98f2602a2bdec27504a90eae3a88899113622ec45783aa908f211c2a757bb8d465ee644991cb248d5edeb3281a4ad83146cb60562581125892bdac6a90a365d2cbd9d54f09a5427e1f286a3051e427abd8c0bd06215ca624a9728af5f1d7432796d0af5b19c416e57ab8d1a46eabd4c69105b50eae1d5875caf4f461c8e89510af4b1a4416e533b85161a2499d57a387ca5242bd0d37126654db69b6875ea3430f448d056d9884a436221bd6d9086d0d3e1a7870485db0a1c18a82ecaf3f4c8c935579da30e1f72bcdc03b00720d9abccc6892d414e8e22b87330d5a4e8abcbc3db29215e569c1876aad7b4e0cb5e488f8bf21a7c120888ea4a7494c8f857938c765192bc8c86123e15e3e07f92caaf1b0a54348831d2d9d188e1208622af171aa428d86ce8cb71d4c32d5789ad0e5a829ebd3d711255d2e28d974b2ed95e1e076830e985f1a8c617578595f25e0e99c8af48dcb472c97a46e190161b8232dc65b0dca226c95386e1917a544232dc65b0dc15e061ed8c22ad2707bc0f5808f01c530be3508c2e913f5a4c44f577f8d460f6ca4f923caefb1aac943577b8d125a52b4ec6ab2d395de61e68c54aeef09c4193429d8b52169c37d86ff0a8214fc027829caeeb0cb46305741ae820eeabb9c3a90cf95aee28d96baaee30a3cb4991d8aedf18ec36753258a564c9214ec29d0cf95db6347851b2df95dae20a8458aed332ec2128ceeaecf146c24d84d6aecb1b3426b5763884a34eabb0c18920f15d7e9bd9332ae135994b84575d830207eabadc5f1032621a492b944aaeb3120c21f48598a2a21648f856d9807a00ec30c4437adb210dababc3d5080547362f891cd23e15d5607c919cae0f017401651b78d124e0418a82872e0e22c230ac68d0d9e46dc30a57538ebe5d463fc88b4ae9f1aac1fd574d8df61bfcb30574bab16142aba4c2af21495d1e14383152df15d16af580b8ae0722a494196ed0a5a22bc40988b1106a5c0ca3f574386261b3a992c75107960cbc99247df865e1c2c3ef574185320f1ab9fc1910ba11f7e29587deae7b064c0c48af2ae770eec1db8335078d5ce667683d3189953ee37694faae6b5cd4869573783523e6ab9ac3a32195522ea45899cae670a7c1f883b6ae630cd4b5f572f842a3a72b96c6ef0dee1d3ab95d29d27015ca6352865e8fbf1cb43ef572786fe0d1a8c6d1d125064632b92c04d009e18c2b91c67b05b51f6612187d90f69094603b8250ae43062c0d5571f87fa434ab8ec031006a1542b77c1932ddd5c6e90d8146a62b00a40159314853b0a8414e802c87330f341478398ae33152487257178796505a3c7c54d108e1e3ab8ac5d12e2719741cc571181120692b87c43b09a95c360108144ae171f040d55709a98a0692b83c7e105695a26b4496ecae0b06445c6570383521542b56c337052e5ab2b80c6670cf60b7ab7fc03b006e0b5a21bd4dd0c2a121421b56fd89361362a23c71d288d5bee33386cea6131ccc98456f9813e1a2c15a56f780e601b419340b7820202dab7ad027211206a47d4440f881e1292b79c23f261d52de0bd94b6ade30a6419a83bd07714f461de93d0addf14b4845c4950ba140a614f83b6885b1c742164fab97362cf41208b1c899f40a484581a91f5512ee25d84cf0cf95bb629696e8add71cc42d456e989261742b73d5eb01695b9674e8aa2adc74b94b4155bdab7a022416f56e1820202eab6fc6610cde134ab6ec48308755b6e397862eadb308ac0165251804a4942b6bc40f086d42361f896b4a05757acaa34fafa05642340d48faeadab31641e98d0088ab013c22a802cada7040cb245141a28640ac2a49140ada314b42e856cf85ba5834a2856cd809601240f74417882e150a863d0c725be16bab65cb1f07a62cfab64c4d509b200f492a56c78eaa14b444c554380e609cc0a28364885b1a4c8dd94bb045610b211ac6192a8608d2b62c31d24715b0e1ee922ead831a3c354849b2686141cac5954f09ad5afe14f83f107755af61ee876aad77126c34793432b161362b5cc3dd0ed94e7e923852f273e22eab5bc0890171540619a9501023246fc7508362aa030cd4a80823700e609e40a28362aa071b9ca8153cb852e4f2a1f0ccd707c22dea652cca507a20f2c66b4ca59a4a0f5c65256b5853e439ab59c727230e474491e865723b15ac699c88a923a2461c384868127560e6436e96af8cae48f2307c6810e12183ab56c22704255aae0c5924aad53) (ReplayFast.packedGroup 6 0x16fc4d697a1136562de4d6975f136562d624a939eb16743b430e90dcb16318fcb1658afa83e5d441a454bf88fa52fc2cb802908b162b6143868907b61a8c3a9849310e222c4454865f230e1b64a4858ab8e4e0f5c98758a98d120f6ca509490b14f012c02785aeb14b0f5c93550c78dee431aa44c70d2ea65222c51c2f32339628605a80bb0d2257aac4fc5e103d558c60279630b13b126c261840d0a15626e24d842b08a517ee38785faaf6308fcbd852f3892a22249798728a297452c8178549229d62660989720b12f180c12b8ef2ad0b0cac389837f2d09625614597e187ca5abe3518ec6a8bb037c9cb9420873b14bcbf0945d073a22ecb57589391524a0cb74508b8a5e422ac48d26b249a1dbac47c47b08b948c636b875c8e531ca4918465b8a561c9432d588d89460364288588b87a21c9429781910ba25f84b8953ed83224fb2930c5f70d02498499c588991521d82403c80707351d963b2887528915a869809462a5431c24b504ec7a542622436b8ec6b11348f436892a094d30f3c53455119182203c19787272a21621e344828b101e22cc0c8875d0dae0e6a9e9c68327a5621643088c110c64a9cb4dc3d105e918be318862f08265a6ac41c27b046d620619d82a3077561feaf580b2a9fb1a8c8e29279102a1b44a7e53c9a79246a2c3ec49d1a69223e1438315111d61ee2178578afbf461c941852f2fbe491a918c69d246161e639193bcb0ef1c4c0988348b0eb1a1ca1954478fe63a729c2c3bd2de20cd4a239385235a52dac39c6e30db61b54bdac3d12d235a1cbda96910eb961c60f5808f03dd61be38c803b00720d92c36c51d2af50d9e38c836106b60d9aaa1c26f2a85603e24d980ea3df0a641de91eeb0d7011496a5279a70249e48e25869a8264b2ac2ac47f08b5514e2fb985485571a44a29420384c60aac101821cb0cf082415358658d1e5db416292a4b0c71a04bd0586187a64712c2fd85b0be5617607d82f72eed593e0e0964eb0b722ac99c5859813a06b27ddc3d12d2917762ee8fbaaf670f5c1ed8c0aaceb1a3c24d80dd0a365eccb3a5857856e03c415953b98be603d407982b4a3974a0c9dc4c6fa666472c63758558d0a499ac29c3dd07ae2cd2c28c3db0ed9613e1eb8864a8b30f6ca2c584da46a1db2156c65d0559612e21286812e061d72c24d19110c251b27ddc09f1f750bd63b6876b0cae0bd2b77d2b12ddd611e29598468aa314b42128550b08f16cc2a656b187a25ac2c22c725276d5e2639193b6ae871c9cbc453db91561d7a6a4c6a3051e0f9491394569a7b144cba14d358d1e5df2690d23d246a515a656d3db28ad31be3508766984b125469e42ad855a12c25a7c7f30691210e4218636956735246128b4f195a30945a78ab318de348445d92571a694f9e1ee93e6b08747c4a8794489a6b513469a4cada8c232b2c1dc5072c3711f422e4c6f98de34d26a3c7310e9d342634386db0da24dc497b4c6f9a9231bc6848c25169e0f746a3923f28da1dac4308d438db64bda637cc25169e2acc0c581a12c3631bc0fb8d4720f20f0c8d68d43267222a494196ab1a91586e6128b4f1566062c0d0834103ee0f0483c53a190de492ca11876d10c21b4432593a0834f023c0d353c78912586a69ec6a1273d34ae43385f0984b30946958d471a7a3524c1d93c71a4160ee6a3983b1a121a1c6a38761308622a2c1dcd471a9230946958d352a4e1c24c1d58439a92309469587252506461c3b38655111234d2c20c52f276160eea848d42984b352465687271a8e60ec61283d7247a22ec3bd876126721a1c6a195091a1160eec1d8d34b07f0cac3898898b07734846128d49195a0f5cc1d8d46b07b1c9c929583b8eda462c45d55138e4e544ac1cc77b0ec1345e29c85bf0b51309668b8c250d4635228f2c5cf2396219268bcd490d42345c2f080dd195a1c9c1eb8d35268634243b5923f1a8d092612491e4a5ab096c96a400b8f661f5c005583780fa0312c1ac2cb2cdd55261639548b06703ecb2d86a901c960c60af81590e620482c17c483007a012407d92bea7e705e4900484782da04449f947f7908e1fdac16c49b0a36134ac15c3350eb20a7c84683b92cca067a3dcc6b72bd5065e3bb87b9032d60a634796bf0e024accbbe5827853e48129f5c29f27d5609620984a4b04714bc97a58218c66607e3078875267146d604d91b4af7f1aac14a831d2f7d1e3e3558295063a1e3c16e57bfaf7e0c2ac0ec10f2b595caeb959312b037124c32f45d387ce174abbec7592ef9579e07695e6801b119c006415380be054abb7c68d2edd606639297d6a8931c3ca2457678d1e5d9a94dc70f2535518e3429462a9c70114a7156598e1a5962b2ac04f2ca9605eb4980fb03dd60263419808b02b4aa44075813890e149ac08d58b24165d9ac07c51b0a0d194e3448652b01b083412b580b81e64b22c04c425300d474e06e91d2b00f1454248580590d217b2946c10f2519600e1478394a7534ea43af5801863a0c2abffc7fd0dc15ff643a875caff70c7441157f986160fd2bfbc6330a26208abfac297049d5fce2068438a8bb202492b945cafe31ea4a6157ef81a6042abf6c6a90a155fae28986ceaedf1a9cbb757e78d4e18ec8dd84bf0d9d510635494408e3f1c7c2b8857508625f9aa2ed45d0ba15fa63e58886a9270fd40f65383a706)) (q (ReplayFast.packedGroup 6 0xcaca4793389be71d243e5821f007a1bfc2fe86010dd637cc21c8e15097e14949674e158cd6198c36788951d6537ce10f84310bb63d623e5c21f0de61bfc2fe860100c6012c0278a2f08721a04384874b0b564a3c50589e92a4628722a5c2790c0617f411b8e7d06aa085410f841b1e1e1d2433586630bfe0e342a58639147e37c468095ab09021b3c18e8c5904820f4c773952d1de518e634087092ca64ce22a5c6030bfa09e411b8e7d06aa087c78787490bfe28bc6f695ab08f23c9c79b421f9c86087c1aa8e7c843f390c1be85fd1db633ec10f812b06ae32741958def0e1a5d4c1a3421f8e9617f476d8cfb0bfe37b45168f0f0e924c2caca8e150dfe1bac2bb8db71bca38f476f8f291be6393c2a585471bde515c31c88af110e509c3e5832b043d3ca62a485bb297a03a49658e3a9dbf38f47248f4d02da52f407492cb1d5d38f623884771e99087e76f8e3d043e3bbc2a48e3e9dbf3b4c10f8eea9db7390c76f8edb134705ec4d14edf8716385478798c91e523b7c30e85ff25aa36e467f837d193e0cac6f8948916094b562ff8cff06fa1bfc3758df10d021c243a5838b0aee327c09598f09e5319ac331874904fa1b3c03b8e430bfe18043a58edb08ba0d5caa8957c9e1f17fc301954c9db71bfc375874b0aee385476d85df2b0219cc33198689dbf3d243058ed49c87385433a87010bfa198c721817b06b23c3c1c7825904fa09cc8ff82d90772630c7928ecf1dbe1c343058cfb17ee5cac6a24f0f9c860d6470a87490bfe180c1a0838b04a64c2c76fcf251d9e3b94238860b043e3966bf486389c871d2c70a86ff0dd615dc72c8e431dbd38f676c85491c793b7e2fe8db72b5e3c9272cc6ff0e961bac2bb86730bfa198c2ff860323ce09e411b8e590d9a52cc18e84d71c8636e466b8c3d1ac20904c768eec9cb31d2c30185fd04f208dc72c8e7d071a00ec37f86eb0aee1d2433586750cc61b3c16e809b0206390c4fd8db500f2148c6dd89fb1ac21a0499c80791162147c41a8f289cb31bfc37585770bfa390c6db4e158e961d2472c8e1500e23b7a77bcf2b2d7d3b7e9658ec49cb31d2479b874904e63bdc13e8f0f04f23b7c7a98f710cd619d42ff92d52bde55a472c854917be63ac15798c1187957be37f86eb0aee0d5c1e352d58cd6198c3a4827d0d9e09e47b88f530dfe19d437582db25aa15dc2b895ef0042566296ac74925aa55a472c52d58e9209cc77b827d00de19ac33a85ff0a9263ac61e97e3061663a47624e158e923d4c7b8846f006a17fc30182531dee011470a82a931ea6004c6798f7071e268c1a083551cb23b7c0b6854925aa27dc0748078b1ef1d24c7b58cf8bfe180c12987491dee6004c6798f782fe3b12c67d5ab071d600633586750bfe0124c0098f2ab57198c33a95ab0cd601e41928823319e0b62c7ac7490dfe1bacc7a85769c2b1d2470a98f582f6268c79b4e158e92180c2fe82371dbe17fc1298ef71ee23d4c37f86eb1cb215dc2a48db713f627dc5ef98eb043630f4643838d00f20c8470a58f3933e28dc12089669e4f3c9c77258f1865626a2ab4c3572ad163beac08ec49e5706640cd92489c873cac79285491c8562f6c5e8f04b1db3bac2558dfcaa5b19d4380952d07e963ae6dc824119ad63a60e691e8963f30641ea8b1ea48719d438086030c02258c60c8967079630a492183bab1cf0ef45f958e58202638eaff91eab1c317f430197409c2b19ac33186cf1e1e17f4301806f020608dc70a58dfaa5210e2794c4af1afd380e7018f2509563ca2c6ed311127d636e6fd8ea3055e3a6ab83c6030c020194b8358d985ce06f2c6bc8ad1b294cbe9978e3ab18717f465098c31d9d635677c8ecd055e3802765c26504d23b2ac69c41b0aed39167688f1306863912c68c6f30dd61b1c3a758cf807619d433182dd045a040c03c58cd898610e2c65c5ff0c02165c22e58c99d92182c77558c78ace5f32c62c17303e54c6698c9338ab03560474d4e159dbe0abc70a58c39bde086c5fd48259ca6209478d460daffa1832c60ce152b160c2ac5fc32d068962f672085491dfd62ee13a9262b16f07f475158558de61bfc38086f90dd607240e19366b00b17fc3009854af9b120cb28579b8bfa180c163974184ee08da76dcedb0c163d3aadbc6730dfe17f433186010dd6120424184d90aea10f2a8ac4df01c9511608f95b6a6a3328458381311b754b0e38c979b288926e624392c2936b429485b82af1f3526ce9149456935f03fc16d49adae820ed231ec6950c7a52ea4d4d48f0eb9268e1ab838e906f229441b88ac8c5b191c3248078803f007c4da4591a2f640242709176803f27044d985911346007c02780490b6218b44d485090936144c28885ed0d5a219ca8a89c48c5b007c027804b092a2714350939f24ba26bc34089b90c5a2acc39193b726a226b22c8c01f009e01242d897cd0a1226a428a8590af9b16c42898591b172601200fd8b713521aa4c5b89a9138226cc94789a3009a007400d805b003e48fca3b88a925064c6c4d785912f9a27149498ab2b173495c3bd92f70daa4de2a8ad51515654a3e354804f0092126c94758b7b17226d42d889c1316e1c2c4d685bf317626bc2f68867230e4dbc4e258bb8a2a54244d158b7b17226d42d893ad13465424c5b58b9938226e43408709317226bca9189b2b173) (q (ReplayFast.packedGroup 6 0x3b4a0d95be9cb3176475e4e01874607dc75549af8e023bda110c60914fa069c380821f1dbe0f047008ec91cb208840b186750cc60e0c75283c3135e07f272cc633043e1bcc3758a2d2b290886380821f1dbe0f047648e01044128b6c63874e844318cc10f86f30cea198c375874f318e08841e1959d05b5088631985fd214263bc7518e9b1d5e28b42388e5904420c64a5e4edfb0de25f2764c21f0e021bac70083649d0b0d74a168e832b16636c07c91b89d0719ac33a85ff0c060c2c129806f00e607cc73fce7b1c8b39740d98e1c9c0319d4335935b0dfe1c042ff86030c02479c1ae830b06120fdc06b81df03b252ba0d3c3410c1229f40d38e01043e07dc71cc37f1d49069e0d381870682182433a870107760f020d3c3410cea19ac53e935b0c12087c2ff81a71c020c241868e8523ce0f147224e0187e20f020d3c3410cea19ac53e935b043e17fc30181a72aa23804185825300e648041bf8e829c030f1474283011c010f1601c86030c02023c08c802c834f0d0453e86090bfa180c1e281a700e608e476443c58682087c33586750bfe0c3418591e71cfd069e33a866b14fa4d6c304821f034e3b7c1e241a78bfe05640d3803b23ce49240478e00834f391471c83a3034d0f1685383410cd619d42fe85ff0c06005401080e100de094c11c9197061238e41d183c49dbf0d0453e86090cd619d42ff80d51d92479c18483c103e60e8c73d4ec98682182410f8e451cff38e4734c3a30781399eb9e970514a5393e3358675061233fc7a34e3f8326477a53ec7e318b217f462b821f0de619ac33186030dd6393c53e98830d9e144c99c88b30efe1d3c2d885f518a929f63f18e4f1c7e29f45d28c590bfe180c12b821f0e021bac1b2812b1cce39a473f8efb1dc20fec0e4836f1cc539fe5d28a7d025639a40bc85fd18ae19ac331933911661efc0fe81070d9e06bc31982af303d39a62fe8c57267222cc3df8ea31d360abc0d74e67974a087cc6a959d1d4938fe5d285fd18ae087c301823b1c7e300a727ce4f0fc617fc30182570c12087c15483bd18060dfc7898ef91dc60fec1d1825d1d06399c7328ea5039a389407695e70f420c6a733c1c91d49393e3f18c590bfa315c340870918520cbc9d58a7d0322313270ac1cd03f533fe2ff8603146b09d412946098fc63c8410f8f110c120dfc10f8a3518060fc40fb8ea6946b1c0433a83b91e2233fc2ff86eb30de0d841b18f2b23ce28d2304c6091cce0fdc0e48ea68c13385410f8f110cea1c042fe86630bfe180c375836f1dca094c8f38275241a0d847678f37175e32746508c730c125caa70ac21f06fe3c4267fc04b009a33fa700ce7f1cb60dbc7414c9f9d4a2d3eab58e9e946b50b467f47e38bfe180c17182570fc60fd477382411be217fc30182e304ae1f8c1fa8ee70bfa09046f696a3169d1f8e10f86750e0217f42ff8e15146a0ee43f182411bda2c1472782cb2de237c464f87090d020cac1bf8e831c0206a44d44e4f8fc609042ff85fd1bda2fe46f8870924f138fe1bf821b1d991f8e2ff860305c6095c10f8ee306fe1c0433a8a35077217f471f8b0516022a3434f83bd14ce2c1c43e95310fc538fe2ff860305c6095c51a8e7f0e0219d41dc8e151c9e0b2c6fe81a91c7e568474f4e4f9c2a0b8c2ff860304ae3a7c721d6f7243928d62ff860305c6095c51a8ee707f6070c74f4a359c2a0b8c10f85ff31e6090451a8f2b07f63c4c1b78eab1cd205cc9554e1585c617fc70a98f3048228d47218f2b07f63aac77d953305ce389a721c2e3043e19d438083bb07f6390c77c836f1cc607247514e438e0219d41dd85ff0482087c173831517f25bc464f837f1c4a079478e4e158bfe180c17182571dce0fec2ff860305c6095c74f81d11de537ceaad805d2c9133fe733836f1dc92d3e559824118511f2e03a8077071d152e0bf838f00de4b2a10fc21f1e1e1d242ff87cb1be2152c0388479259620aa43bce4f1ea920ae7218eb28a971d2410f87cb147e1d2c2ff8df11e1e152c985803d0cd617f433186012ca210e425388771db615ac266882b0d9e225475c8eb51c8638546f984df243d21de2fe8601043e10e4b2887490f9628fc3a58d010bfe37c46f7854b007a3c3c33586ff0cea198c375857502f62d3c36784c30a36149416d845b00f22fec1c58ca1043621dc764861d1da92d3e3668cfe8f971d2c3e58f0f0e92152c985821f007a19ac2fe86630bfe18045a78479243e553c21c84df094e146c367889510563ae467f856b099a3ad46f9ce9b1d3e00cc0228e3b1bf605b4c054cff84fa19cc37f86630dd613642ba8101243120ae415847708ea3d82415c82b1ee12d3e3e58df3169e0c4c2ff85fd1bda0df499c88b50f02101a5a7c5ff0bfa37b43848cff0a96087c3a4866b0dfe19d433186010dd61b3c2408edb2ca210e42ba84c30a4a04ac16d921917f20e2c9c08c9f115e0cac10d8b4e9be71f2c10f8f0f0e9217f43008df31dbe393c24084390a4a4b2c7214edf9e1e1d2410f866b0cc6144c3678edf00ea48747214edf807a22547214edb8bfa1804ab64e4f9ed218747764e439d3e18747624df3843e37ccb28807125963aca6f9c54b1daa087c3a4837d0cd61bfc33a85fd0cc618043758df300ee09f41c584390d9e3c0425f84c30aea0b6c704812b055e2fdc5d78bc30e12) (ReplayFast.packedGroup 6 0x3d407780f31dfe38ac7038d3d1e4902fe787812b00623bac0228e591cda059474284450f0a02fc7a580f3110e381a05fc4431dd6396473681651d0a00c402284450f0a03a4087818305c603a43d88829090e11ec2448f4d1e923d4cae785810c3a06c405f844f2a2a38aa221ceeb1cb239b40b28e8500620114222878501d204ac2218e07110e11347a548878e0217f430180f501de3bfc7158eaf04fa52cc69e817f23ed113672c84451cda3bac3ea88290306121c23d84891e9a3d247a9858129ce1874007844c8307396473687b1021e1bcc38086f90bfe1bac0c18f4d2afa4da47a48e652b9d060e7758e591cda3a143d88445110e1bcc38086f90bfe1bac3a68f53030615f49b48f490c3a18da0c1c1831d922272222c5ff0c02118c2228c050e9a3d4c2358f4908b613cc7a84c0588c61bcc38086f90bfe1bac6028f4c88873bac72c8e6d02ca3a1402280311c7a110c0bf8eae980b11a4abe8c049c7b03a43c28445020e3aba222ced11e95110e7758e591cda0594742810f008a1ec4018866b0cea38f477f8e5f1c56110c79c830906e656cc0d881b5272e3a22221ce5f1c5603c43c284630f621bcc38086f90bfe1bac73281510afa4da47a88f4903ca119c22284431e9613dc5b54e6583623ac272fc0f10f363b24c1b4e3d8f3638f471580eb1cbe60da71ece3d1e723b9c0f28f509c7b3bac72c8e6d02ca3a1402287d50f6200c41b982432b6608040da8ed31d123d4401d8e3d2cf639943c24ee784fa0be41c794ad07e6577cb784ed188e6565c3a68f4c9cb319ac3318e591da252e2772c1cb03ed3b469698eae9cb305d4775804500621d2472c8f530e9609847a6816d0f0a3b443668f4a9da303cc0778eaf1c0e38ac0e391ec9d0b09847424ec9836207ec7574eb1a3d23aba72fc1b11cbe3aba71ec2791c7a3a163a48f529c7b38f4ac9846b021258c47a44e838d920df437986eb2a5e1d3a737c1810e9d39960798f4a9cb339643648f529cb3118c71e846b31963d221b1c7010dd65e6c1b18eb09c9f0f040f981cd077538e6167958a9a7b021c0594c05a6d23d2253ec25f06de090a486c3110c120c32450c3d7128d1f8e1eb8c04843f17fc30183f104ad069e45087e3034e087c2ff86031a7a2434129806f00e607ec1ea8e39165524360d383c90cd619d453e8d3d163e0c4470088a10fc6087c38083d5108e243459583bb06fe511473283731dc538063358675009201341884d3d834e1f8c69e88a1043e0f2c639837f07823c4269eca7d034e0f2492188a10cea1c041d9822126220f1a53ec7e307a6069a450c7e3034e0f4c45081a70792490c58f48a1834e0f2433586750bfe22848f38309063a6382450c21f0e0261bc3f181a7079219ac33a86630c061804375836511424f441e58847138a0c7418682db01ae00b409f959d1cb1228610f87010dd60d941b081a7079219ac33a88a1009a182418683c5135f0eec1e148a1843e1c04375836506c2069c1e4866b0cea0c2418880491141211e1ea83cb16a51f8e0d383c90cd619d453e8609108e3064188899f043e0c745e198e10fc617f467d821f0e021bac4d747e3b1c21c0437587e30e0222861e288a1078529f633585ff034e180c1e48675108e3064184825300e601bcc5b821f034e17fc33583c90cea211c60c83090c06094c039806f07fa568a423c99d133e069c1e486750e02536c1ec83bb1e562cfa0d3cd3d0d9229f409581a7154619d433185fd19f6340469e8633267222c4980860f042a211c16d809b11661efc0d74a7d834e2a8c33a86630bfa33ec6808d3d0c664ce445893010c1e085442382db013622d43c088b30f7e087c38086eb23ba31942018343035d211e0d3899f0bfa33ec6808d3d0c6629f499c88b12602183c10a821f0e021bac5e1946318ca0d9433a866b0d9233fc423831518320c2c1e283c32d7e3a1459f48478bfa069c67d88471a0129f669e81a714fa34024d7c361135d29f631985fd19f6607c10a86c914f934f60d38cf50bfa069c67d8d010e121a04379821f0dd61d3c2d8875d116622d43bf87810cd6198c2fa8d3d080929f62fe8cfb043e19d438086630dd60b641b08bc3135f4c3463247e386ca0f1a304c5ff0c0609c41294221935e013470041a78c12069c11085fd0fc629f4379821f0dd61b243a785ff0c060c7c1298e4f0626101440b877b1cde0dfc7898ea503020fc49554e6f99424ce464e4e4faf36087c38086eb30de0d94a978e01285a327a700c66b0cea0fc496389ae94fb0c4c62b8c59108f49ec99c42218c12069cbcd87e3043e1bcc38085fd0dd61b243a7822106ca631c4238609034e5e6c3f185fd18ae0fd47a38ed10c163ce2423c31d0785088618983bf063a315c62c8c0306fe4c620d3c66b0cea29f41108e4f034e0fdc423830b039a079476048478bfe180c1298cff00de01cc0fe8ec4834f18240d38a7d0cea19ac9ad8701043e3b7c4d782211c9e0e8c0fb8ec51d4a3a8c73d87470d8e33fc32382691d723ad474f80f508e601141b78e5d285a38ec01888470a8a5944aba42218e02087c0d38edf0cea19ac53e935b0c121f8c11089af1c020eec3798633043e1bac3a7866b0cc61b3c24387010df217fc0fb8ea51d4642c473d83831cb216fc2e3815f26d239747598e6f06de11ac74f91e706023a6c7418e1d0066))))) (q (q (q (ReplayFast.packedGroup 6 0x5a04a168e5c842f110441e80bd0cd619cc289850b042e11042fe8acd1d063a16319860d15a13a0e2ff8acf0cd6198c41586090d9d085e05f82171c1b03fc7758ac78e3e07f2562c4cd14bb569c21c4217817e20f433984410cd602f4289850b042e29749f892970de61bfc2d28ed32abe2b1a52ec5fd0ce6198c30084d90e3e10e4038967d1ee5085e33984410cd602f4289850b017e237401e866310763a1410b84d91bf1085e05f84410ce619ac05e85130a16237401e883b1d0a2b1437986ff0dd61c0437c93671d06297408680ef00824fc410b8e0d1eda05cc2fe8603039658bca058105046e3c141578ed8842f15147728a5d0bfa2b343018e552bc6096410b82371db92b1637980bd0dfe1bac46e8701007a1be49b381732ca25f3456280712c5e16945638f6d0b662b2a742c4410de61bfc2fe8601318e045c2d58ac71d0a15acb28843d158a2b2c94084a70b6606c497c8e0c9d0b3dac2c08e729d0719cc335850b0bfa2b3456886810e123a140bc97fd0bfa2b3456887090d0219d43318e829d0b17f45668ad10e121a0446e80bf007a1bcc37f86750e021be433186eb26ce05cc3ae88b126023a0e3088215243a0b6a6fcc6ff0bfa1804375843d0872120c2ba4d8584ea0c2a4ecc71f03e520f605f89d9107a361475e8e2f0cd617f430093f12b221334757843900e23a9c05d82cb1045361637985fd0c021bac6fd932f318e3af4753856b2ad258ac3a7483d93b202fc41e8e831b0a361e2b5965100e2567a6c2c0bf017a3a0c6c38d850ce619d404c803d0de61bfc38086f90dd637e409493672e0e396e02f81fc9bf302f47418df92932072c70881a91ca937e66c393f10de61bfc2d28ee50b55361e76d803d0cd619cc37f87010bfa17fc027921f2416553c41d850d0ad616840944d859bf203ac01780bf1d063b6c74693f11d1e010405e803d0de619ac33986ff0e021be4375850b1d1613846c28d870b564d9c9788e5a9b0f19cc05f8edb0cd6142c01e804b1076361c0ab81f69b0f3a540e585e49b0b3a2c76d8e8d27e23a3c23986f30dfe17f42ff86010ad610f4b158171094e3a642d58e5b02d216046c28ea11b0d3a0e38f94d70ce617f4331860108721364083934b0dfe594437585750cc619cc2fe86010872221c26c471f807a1bfc2fe860100ea01cc02f806d0302594438f84389b2319d43398099007a1bcc37f87010df217f433185ff0c061804375804f08f2482c41d843909b214742798d9103ea055c75b98c726cd36460c08152907b02f405f866b0ce617f42ff860101fe38bc41e921f08f2482c28684390bc2234c2668e8303e920f605f8d911d911e663cc883c9b23276477980bf01fe17f43008d91099a534c21c4d9181fe4d2c3398e2f0cd602f42858e8501fe36440fe8e83807a1bfc03a807300be594438fc71f0dfe1bac218857502f258040a14d918dfe03fc2fe86010dd610f421c80bb016a15d403a8077090a00840a196f11d22364437986ff1d0606440c585ab03962d0a741cf6b1b2206440c58d11168616040e58e729b233ddc2ff86031d063642779c0bf1ee63bae26685da9d0b17f43008eeb1d0a38bc2668f629dd717fc26f921f09c23b2676484cd1eb13b46965874e9d9317f43008e85887201d4acd4e2f8bfa180424098cc93b33a147178ed113b202fc7648f7293b302fc33986ff0bfa198c30086eb13b256dcb2884390aea59a426c49d9817a02fc33586730bfe3b6c286921f13b23b9e7b284e11eb5276605f93f10bfe487c37f86f30b4a3b4caaf89d9034d1836384860c93b302fc01e89d88c1b1a0430649d98bfe361c34d87230bfa36144ec81f71b123cac34087091f763442769c17328e93b467178ec09d9317f43008089099a5024b134e899db63af2717ce85017e1bfc3758e2f09023b6cb2885751d7a0714a7f4e2fa52e02fc71793f11d7938be75a80ef1d0a38ec05e80bf0cd619cc37f85fd0bfe18043758eb902da3a2426f850b08f2482caa784390afa16842f095291cba069c0d08dfb021e01f475383a31d564bf40dc8e2e9d5f1bfc2fe86010dd61214c6f962a9d1317fc05f921f1d663ae474285fd0c023a9c75e8e890872129c75a84e108e638ec0b680ef0062010475786c925923a8c13487491d493abe75a84e108e603bc0208ec51d6a19ac33186cf25925e6c1338e9a9d4318d49644e898bb610c42ec4e85817e0464742856b1d123a847578ebc9d6357b43a74eaf82323a142b586730bfa198c3008179038a3abc21c91ed09b13abe0bc81c528093a8608c8e850ad63dca744c1191d0a15ac74488871d813a2675e8179038a4d1a742d65100ea0512741c61d04a63bc272fc6f30dfe012c02785aa9c930124a1a4c0585b60f1a05fc0bf1c92301433986631e9e176c26b80bf1cbe3922736c11724913996b8691ea9cbf56747574e598ac6176271ec3412aa138ae26386169c0f131c2ed4c059d5e221e0bc92d0878b01241e244898bfe1804c474445838e585a05fceaf088a3bfc05f8f17091207dc0e88f509053070c0fb448987fa3ce2222c0bf1e2e3a0c757444384e20bdc93140bf9d5e4b4c05f418385f2577a05fceaf2596110c77f80bf03061e4c07f80f91c0e38ac222807d014206a474481f7038a3d42226c0f923d111162fe860305520abc7508ed288874b3475741839e96) (ReplayFast.packedGroup 6 0xdbc7558ea505f209f44d1956f0772215246cce9f008a3b1475a84751d36099c01985fd0c0228b43c387db13b23a9446c809b1d3e3b1413386730bfa198c26c856b2a9e05c441592fb1cb9276676284751d36099c74f8045006628b43c387db0136080433a827d243211e475994e713b20b8c4d19541064d28b6c638eb902de05a47528e5d04fa48644ec843102e127662fe860111b310f43c8c56b1d79060e7628eb508ea38ec3c88dfb01e636140c1816b02da3a94c178eb88307233c74d84431d3e08040228ec504ce00cc01e85fd0c021e143c987a7030639ecb0f88d92955060e2218e9f01f601243018601011e51140168e5d021a538c1b981831d5523662a284a70879235e37f8701025260d475347918f225832467cec5009219cc3318e89119e3a9413688d711b238ec1b18df9006205ac26c80f711c23ae4be684831d6a3a8c07a8ec508ea00f42ff85bf0b8e482c03c8eb304de011c415884291c31bcc37585b10e9d236646786f30dd628b246bc8cf0de61bac9f8874e919f39f41aa8ea690ef0d74abb48518bfa180c154988331b520f621c879b8ce6198ca9b444f8c0618040248087005a1bfc38081c7038204a21efc0f90de61bfc2ff920b0b52071cc62427f80ba07f210bc0bf107a085c13f80bf07be569cb2843df817e19cc2fe86630c02113c1ef81790ad61e6c21c959b09b11e6e1ef98c7090a01c438fc6f30dd63b421efc1f70bfe137c90f8ee7017a00f437986ff0e021be437581cb038a16f438f83df00be4d9a2dec6f30dfe1c0437c86eb00ba03fc9b343df8cea1c042ff84df243e3b9c0e281d1077616f437f86f3039616ac05e803d0df21bac38f936700c6018447588d91c02238446788d7088e0f7c79d471f8dfe1bac2de8eeb0ae916f69f886730cc617f430084830872534426c444f817e221c76d81070dfe1bac9a5857484ff17fc26f921f007a17f43008eb309c23ad476084811db638bcb2884391bf61514253963d0f2a1ea4428827f318e3ae4234844f1cba16040b485bc889f02f402581171076075ca16427f8a8a1bfc3758e3b0aea530c72e85930bc5085e41e80bf042e09fc759844f0bfa180423c84392a9e17fc905921f017a19ac339850d0b42397438f8791899a3af238fc4a70a8a19cc3318dfb09b258f42b587952fe238ea227ceb30bfe487c2798ec084ff02fc2fe860104fe120476d81071c5e10e4253844f1c121e6c97c444f890217fc90f920b2ca238bc0838edb017a27646c881bf0b7e55f213fc0bd017e00f4379866b0ce61bfc38086f90bfe1bac2278791009e487c905827f0a1a234c2d08eaf0e3d1e4605e866b0ce617f42858acd0ce619ac05e850b017e3a14227c66b0cc6113c0bc8635a43a1b3a227ce0d017a1e447258f5f0bfa180452e8e090062113c23a86730cd602f428580ef008217f433185ff094e1364b1e93f1159e2b343ca8f570c6a05b43c44791807a1bcc33586730dfe1c0437c85fd0bfe1804375804f243e11e4905954f0a1a10e446985a12a521c7e94b9366889f02f433586730dfe17f42ff86010dd63d5490f84792416553c28684390a8a234c2d084a71ce209fc72695292986382c3d587972c7909fe33586730bfe487c286920b0bc217f430084790872553c331856b2a6a276210bc83d017a02fc01e86f30cd619cc33186eb0882085c227827f0e3e142c3c898c711ba1d3c36795a711291e4613f871f1ed211ac33984410cd602f428586750bfe1e4479e8d850c1221dc776831105d630c26c2c66b0cc61b3a3c8ce4d0ce619ac05e850b0bfe180c3c8889710ee2b3a3c8c0311ed2010405e8f032b4a09ac6fe8d851ec205b43c487951d061e44ad68e71021a07249ca4e838bfa18042a2843d1ec6129c266963d1c1536160bf86730bfa198c300848327e23614be64dfd9ed209ac33985fd0cc6180440e848327e25f340c08d858872151426c879101fe561c738481d8de61bac3a7471f8dfe17f430086eb09023b6c08396510872129c38f92f903622074bae8574903b05e438f85fd0c02120421c84a725f206c49a3479182ca607238fce2f1db6383a13fc4410e3e03ac076827f1c5e1b2c6ff471f8bfa18042428439094e110438f87950f3a58f413f8edb020e38bc3658dff0f22032c3cdc1b113b11e4617182e7317637f213fc5fd0c02121421c80bd0cd619cc13f471f8bfa18042428439094e110405e866b0ce61e440d892f90d8e09fe2858e0b099a1c7c46e95d704fe09d440e8f0305ce3bb23c8c441017a1e44364879b00fa207476d810713b11e6e05e84410d921e442fe8601090a10e425380c90f361e4c05186c7103b17f43008485087219ac33986750a16382c26688dd0e3e29bc6c295d68f230b8cc5d87911dda0b9c3648f028f230b8cc5d8e2f0d961e440178dfd05ce37fa3c8c81d020e0b8cc5d80411dc23a0c77182690f225d747774e83820e47a240ec10700820b9c365881d23d23be240ec25f0f225d74782479188d259c2227c5fd0c023ad42408edb1c5e594421c8dfb094e00bc03e80eb01464be43ca879103624b9406482e3089e62ec74f82e70d963a8a227c7a9103a15140208ec508d63a0c75c98c71c76530c72e844f1d4a05ac1368788889f3c3c762846b088220ac227857d2a313a0e23580410dfe1bac2d896730aea3a941ac8e9b04ce)) (q (ReplayFast.packedGroup 6 0x1c2cc6e86132e5628ac4e183351dbe07f42ec87490d7b4d4c8754629aece2792313c6810d1224c2272c3bd264d115601e861285fb10948cd4251a31a22a4a2b40e3809a012433d866f062100fe01f868f007e41bc34680e308aa41c4022905b05fa00fc346921320aa09447c884ab1236272c157860b20ba1afc83a4455808a416c17e803f0d1a484c82a82511f2241bc23d86c50d7a5fcc82e907520da0abc305893285fb1a4401f4251807e1a44020958b1f99038e83680d588f25fca01fc0411f9a011482d906f1cee39d401f80fb01fa038c17e830301aa19f4ae686ce81c701047e6803f01fa03ec037804520b641bc12a86290c4e1b3a01fc0411f9a011482d906f1cee39d401f80e32ba20834127906f008a416c12886271cee01047e6803f01c6140c27a82710d9d0946837804520b600fc73b80411f9a038c73a980d2ba1038e071802500460244049921504a2116a01fc0411f9a011482d906f007e011c73b8e7505fa0bdc18083032cfe5744835867d01c2123cae684130d9e144c23d922d08b218ac125824d08aa279c46484e5296220e42d8886d0bda288a22ad06f0f36261c46383e308aa1e444d3479b808200fc02384e50d4220e445f87670e4e231403c85c329611e460cc833d2d7d1c7e27a871f01c618a424f80910cf91c7e07e847b09ea571c22d46cba4465144127444f8eb20f02100c5570ad21c1204ed3b71559015e15f93cc80a31c9c547401180a2004472e809d006e03a496581fd03ee4d2c0bc98d1089e1b2402b405180223974074934b00223974074871e80230044074934b04020144c684201813a080405f841b0ce6198c269960d1ec603bc71842018402004407480bf08361bfc37585d90c134d2c2bb424585960f1a100c79b002103061d981a480af569471180ef1e05014600880e92595004604e8791107a39ec08987d91cf6027401b80e9017e106c2fe86030886387472280ed01063a8ca5986cb1d3663bc3048011009e1224306847b09e61e9c0f492bf193e2ce2008c0bf1d661024762805100ae00d474f882b040200443b9882f0faa57840608244907b0274428883d1d69214604e80ef01ea38747518443078a235a41ed66b1d791f6604e80212b323af23c8ceb501de03d470e8ea31a7a3a9a221c0370c061804724409d8f2203c43ec84430f4e122441e8f011cc603c4782858101d6388c75180e9013a05e40fa81cf1e15027607880eb1c463a8c07480bf08361bfc37585771c8262f456a81a9013a3a04aea81c109be4df241ec6cd08851e9e37986ff0f4e16aa221c7d90f2203c407580f301d202fc20d86ff0e021bac75a8e711c5a3c0c7b084431dda214478c836f107a05e42bb8e4d06c60d942a48ed70686316a428c17f107b07ec0e78f648fb31e443ec80f31d6a03c4a978f028fb303a49a5879101e21b3475147a788f655f23cdc17901d207f23c8ce111bf61e446fa81cf03ed1e466fd80e901de03b47058dff03fa1b2c37986eb02fe39ba31ac727065e0e72306c5ff0c0257922dec7d9029d0f7e07d967882230444ad642b9809639b210bc5e70a0d060e0f28506826b3dc473c8f5e817f02fc0c18135042e03e45634217830604d415c80bf0de64fc437580f91da104d605f821703060ae409a85bd0bfa18040fb8ac5042e02fc0c182b90c1a385c6fa81a91c36071471a41358b7a3b6c9f8860d1c2e00f437f85fd0c021bacad3965108721514a9483df1c4e07dc0d8863502e605fc70c8e2506da04d231ac66b0cc618d22dec60d0b7a07f437f86eb00ea06042ba96508c1b631c6c3871f0b7b17f4300807110790ae60c180bf0bfa1804242962b08720ae42b5879b2b3d0ae605f821703060ae43a386c91c461d2471285fd0c6600f433586751d5e0f7c713830d31763884172836b182e183460943df83ee07240e198550b7a396a15cc0bf090a17f43008439030600f4339866301f21b1c3c882b927e2060426c844f03f50ae605f81830d8e1e4436485fd0c661bcc37f86031d5e1e9cc4183df2816071c15c43df8bfa180c05f81830d8e1e9cc4184850dfe1e4475780f900921b24319803d0de601e40b981f70573073c2d483df2abe384415c8f0b055e3b723d3c4850f223abc07c80490d9200f433a866305b609ecabb81f700f20d040d881c70382073c0b183df2abe384473a8e951caa06a4946479181f2012424286c90bfa180421c962b007a19cc33a87010cc6180c0bc83c50ad6387c26c958b04f6021c16c802d027e393a15ccbe30c1a2f920c1c217017e38740c186c90e923a2405f82171c3a0ae471d8ea502d63ad401885fd0c02060c2428439094e58ac2a286331d4603d413487471d723abc2398dfb10a21e4474d9577068233fc74f80450f0a1e4c3d380a5000a04da3c8c6750e0217f433186eb042a0d0c1b282db175a18345d542b98c0217f40c187912c55060e7448ec5119e3a6c1338033009200f42ff86031d6a11d40c198c71d72236475188e101ea0ae43e696811cba045c924808731b6553474f8e3d29690ae61e28e7b0f2a3af42fe86010ad6564421e8dfb094e01fc15c48d98306180475a88d901e637ec2fe95911d7923664678e9b08863a7c10080fb0306631c75c83c51d8a3ad423a82670066012401e86750e02180c30088d91bf6021c016810d022e39740b494e306e6) (q (ReplayFast.packedGroup 6 0x18643438709002a4cf448b40158e124cec99c88a9230e49c44c0401380b6005400980190d7e1c7230cc33530de0df4156861912ae228499b4619866a61bc1be83290c3224c447388b9013e1b448db461987b61a8c19a986f06fa1d6419486870a8e1c2499593192d2a0c543928921126a54ac492456f807200ec2b787190c320ef48df46198ade00f49d783290d0e0ab430c8949136e1a8c1ed87092d2a1c9c4c04619807a4ebc1948687055a47843b289572542251a2b7c5470c4e1864351856f06521a1cb4a87250e4e263401c803d2b862622313c7090e1a196a30cc56f06521a1c2a382ad128a253c386943f055a00e401e87252b8625422b7c2ad26590ca62a382ad0eb60ca42b78619129625ac48c83db138e1afc4e48681055a252c351803700764fec4d0829905b60c4c96089828c3300dc01e97670c32189c35f89330d020f6c156891e8c4f0ab41ed894e8c33186432586810cb61c34a4f876c8c3300dc01e97670c3225b492e89708c331c3431393b30c31189e01b803d2ece00e439287230c4e570c4ea925d13d5189e00c806b08b228041d7c6a731610ca63ad82ad007600f42b794dd0c4e252c4e4891907b61c243408329077a0ebc4d04627807600f42b794dd006e189c44696ff2e025d92446c3bd111a19443258681136e20444c9488d806e00f4bb382ad111a23b4147891e8c4f00dc01e97670c4e4c123b2c28f2d5d1d6e2a3875b0eca1afc34482ad12260cd4c37837d1236252c4e4831507b64c6248dc2ad006e00f4bb3891b123f253492e8952923700e401e86a32b861d84454918724e2491c4c649138d1200dc01e891313425d9c44649138d120a2c476d7e111d924261f28ec691db0ab401b803d12964784bb38ec70d422532464c9571292251c3849798911b269492e89b08ecb1c644e3845513e21c24156894f062a0f6c99d931913560df419a986e8eb7151c156875b129e25bc3518315258226223adc2ad0d7e1d6c4a289750d460f6cc2693388eb71afc156870d0eb6255c9c0821b115e1fcc74e89468eb71a8c8d488a9230e614232dc96f0d7e25d230cc2ad006e00f4a48923d12961a84bb3894c8a8f151c38582ad128e0f6c0348017049e00f4309931d2641177612098aa8adf1a3c34889188a8f0f5c03482ad002e093c393870b0ebe22a48c3979724d64c744ac4543865623221d5d1d1230e0f9c17a42ada6220ab2194c03900765bfc1af831306fa4c62156c909055a1c3c38589e6855b23b41d583290a8e0cd415689090ade26644de92e32f92196c350869b140a27849518a30875715bc476854730de0df4156899907ae1c9c01b803d07565d9c4f086a1264648f222ac03b007a1a4c30c43ab8bba279a156c2ad0d12151c38c89090a8a15bc00a8019131e1c9c1eb972b2ef61d6c4d886a1141e1d6419a89db0bfe1cbc38292a30a850ab69c0845511524a0c34489090ade611499982ad132627fc4ee83d70eb64a8c51342ada70222a4458883507562424941856f26662614c22898d0bee1a243a98037007a5d9c9518983132a10943b284930d360ab444643ab921215bc9c088b50f02151c39383d707560ca4994986e91db24242b7891507ae24e4385891b26561aac495893530c66114c58891f08ae249246ac6810e161094b814547921215bc3a988ed0bee1c3c2a393111226245439383d7065624ac29696c72d0a22ec11f926b130d151e47689cd1412086c484870f0bee019c034838f0a8e2352504c21b055240744844547921215bc3a98039007600f4393837f2822406c2a390f8939b25e447689090e1e15bc9c088a9230e613c4b448ed807a23b4309897491db246c47689e6934f621497b48ed807a184c509899290eb46a443a919a8bbb24244e684251272151401b803d0bba23b2484c909134e00f43098992934f269c484891b13ce11542b783d7007a00e4ae18a0913fd28864548870942715bc1eb868923521c34457875b0ffa289cc55823f263928262b7887113ef22a48c3922e93e70c4c91c49e7807a184c51449d98ef621c248dc03d0c26246a4d3c909007a184c4f84909934e279c4849339133124260338015007a00e4ae1815d13b222ec99c8a13007a00e4ae18a0524ae019c29798230b9a23b44f081870322062c4de890907e248e406e921d03cd279e4d3933913e5269e2b788a9230e269cc27898893b3613c2b749a793b2269a4f2c77f0be127662b789cb8e4e22a48c383d70ed5269e01e80392b8622a48c392830ade00dc4c6936f130a5d9c4c1931b131d261e98e893492670f5c4c9491ba62224c2470d2c1133123662a4916e91af124c9cf48cf8436607a3a6c6a127791afe01d803d0e361a3430c456f943215bc4e88a3b0d7e00ec8d58a2b007a00e4ae18a090a5e00dc38486812a4218a22b7c6bf143200f401c95c31412288498d87170ade15dc2d8937a8adf1afc50c803d0072570c504931b10c222cc467806500761c0c46385731dbe1d34965856f0d7a28aa467d875147523262fb92e6918f129c2ed41bb87aa06ea462c687307121b6956982290a306cc827483d8e0615da417d07b1fbe4112415c70b26491f66aaa85cc8fab405cb9b907e8f374364b8c90168d7f1afc47946c58d2e0b6a35fc6bf13ee28ec4be9457115e1fcc389948a8d7f26741a089f700ce019401d803d1476) (ReplayFast.packedGroup 6 0x327e1eb9323309d316e1dc94eb0e020cf44e64c318bfa1c543824c13a76a28ea5f1d79114752eb63b0875f0c961b444484bab94761dac3b6886128e516f68c491c480171a54a5d400584ba002c3ce80c5000a001c2de4b3982fa159cb104ad583d621540f44acf84ee0d82563c727147621843a9852d0b96195432c923d307e22ea51dd46d11821db456388c10d421dac432872514752b1e460926b10ca33f2562c6e3072d28ee67092a3199928c60c8936c945b1484abd46258c4a479a515c68b0fc220d404f91d694530f542024a278eaa606a511c0b901760084a334a19805e00cc01a803120423e24266901e94271cdc4ac4a0f8e1a62ba13cc279071d28261e8923d117620243bd875f0dae46ba502c3d70dc92806345947e93ff1d442969399266527c601980350e2218424f5c6e30735279e296971c8f7b1ef40d749e18e1a3a7215cc69505320ef4b788233270a56f2009c013057126e600989b88443004c11049dd80263caa4edc01330a918b6009862c93ab004cb1849d1802660a24e6c01328810a76009829c885b004c21649c980264b5a4e3c0132cc5270e0099654937b004c9e749b7802650ea4d8c013296126ae0099478934b004c8c249a180264d924cec013232d266600993669077004c41d49958026493a4c9c01325b922560098894931f004c959498d802649b24c4c01324a9261e0099272930b004c92449838026480a016c013005901e6009807893031d640d0497da3ce0c2a4bcc6ff2fca02fa4bac0130dfa0cf419d8299288125c6394924d303125be2fb8711065622624b6c6ff0dea1bec37697c292d7194432b984d0eb925a60b3814e92c71c3cc25495d87ae47924acc17d299d255e19a92c2873b1c941ce49538e06431a4a8c03330d5253e3879862929b1c2cbd0494b8d225efa3c7c6910f1d246e384891a922f1aa448b49498e32550a22bc5e108ad1afe37d86be928f1d649f549458d024a82423c3d7108d24fe1f195108c5f19bc31749398bfe625a2a8c49b30d9128e387855080d7128c035425b84b658e249ac60130f9114e29f8452926714fcc4d493181d660da495c71927f1249638c93e086c31c641b0403f808600fa490c7192a01247e3a8965892371d44a0e49198eaa50da48bc49b2e95245634792a492271aa4b2e41158eaa0452488c68f2fcd227e386889e92031d54b9444abae3e42da051c3d72d65005601a95f280130f2ca0b400386ba5522000c4ab00061e5405180010012005247fc77b10120cb4a198651072923ce398946891db1c94bda41fb8e2652720fac049009e07ec28485e711da23cc0fa88ff1202242c684923f25261d9c48386991211243e9499461132d2426399972491e74a3c0fd48d18a72234238ec5390b7e1c72476c90f03eb017c02e8049009607d484c933e91cf06e482448e18dce1bb42d548d1809e012c2df88cd8e6216aa464d1f92c7507ee2f4805f00ba07ec87448a1a3e2543c94d488da6364d244524527863a562a1b2c2f3306505d628284ff0cf9057e0f1815a82b31c641b240e182ea05640af85a3024102469b180e501c2149c04886ab2cbd20b600993c68f3f03ec9cb80e109360bca100c17d0402533a224c79f105a031c00484488d6314e439893028c63037435883f12735115e00986b10e66115c31891d3311a0934936918502ae16ba3b2d159200613848ae475b8e721d0ca62471d8e2e15d235fc17d0aae533a32dc2e905ce4482314cff71fde0b9480146278a7a067a088c28b065a086c3888685116222bc45493010fc21fcc8e8919b0566615c15b98bf06920e6c2388269035205ac088461980261bf495992868953009401481a488ab03f4a6442d781da03c47c242ad82d2059c8a142a18d2e0a6c05782da826705a40a8406b8542036c04c4069901e4a9c43088b50ba2019e327876080cb0b5c16e8209047100f63468643297500ee2099628807303bc27080ca806f06a409940178e164dc4b684015806a12ac236939c8027005c00a8039094e00dc0098a2a8073005400b871900ce0194034806b13a211549628037895200dc00a89c3055a258cb51899c806f12a43a880170e320054156806700ca00e401b803b007a01a403591bf077a258c49f8689050e286430c89d108aa4b142fb87090eba22c4b9486288c33005c38c8039007646fc00a88f309520ef449f82ad12c615beba387e1116251da2a3cfc320460bac81344a9802a28ea194c67b09ad005e00a897d007a184c00a82ad00ce019400b806900d6093c1c7931d0652267487792c486530ab400a896280b70cb484f401580b60f6c194831509520054393899889cb0c541ed84a990365e5a194c05b0d46005449c869106520a3c40889988653016c3518015006e00ec4de829909ca0b6c4bc831311c1016e00a82ad12b900661f28764802b00f430980150ade0ca41568019128a24444ab821b055a244401b803b119a0f1c7cf40198ade006449893391152461c9388914803300542a380190cb646a4454918724e2264a00cc2870d460ca43a9806700ca01a4035933924c222c49808019013e12a48cd88d080334ce4454918724e222c43f08329050e1a1c15b821b12d100562b78329094e0ab40098619002a232448840158ade0ca425380130c321a1c3518015126226dc1438908802b15bc19484a70026)))) (q (q (ReplayFast.packedGroup 6 0x69279bd64501693cd633097ac9e23261c7884f2b88fa117a168c2c105a13ca60be93869e4f0a540734f258d2e1362790d60f03dd3c7e85c83fd21a93c662fb85f91bd93c5e104823a9e27211c59683d1167d3c4638d987b00593c3e38d94e49e1b263428542d3a0be44dc1b9911285870b4c1614efb8cce5c8a20cc02d130e106244ac031006a00bc7c5425f808e225212cc25904aa097a77bcef71df525e637589789e0b0db41b991169e07180498a4f01836a41e2757c50909421172417c82f1d5e3f3c0dc903c80ab264c02a4eff873e1c124c9c0f5132510a6019860b08e210a277dd0fb04ce451a77bc26504da441a776c0431dd93bd6026827100f13bce0208fca9d933b242d54eef938e04a2776c0411f8d1e5e3d587972c3d39260248e489dd709dc13e835e9dc71c641c5874e9cef3f640758f929c6f39dc71b48e791ce3f8a73bc0f301de3df271bcf9901d63f8a112c22502b1239e47390d090a7012407b807880ab214c02a8ff4940709dc13e8158890b121420692fe924f199433b84d8923b249c48e893b14ee24ba4c9c0ed1fc51cce39991e68d2b013434a489580823f2242bc0ed01e23df22bcd36108b210542bc4695938e00b410391f48b4b05b40b2904a82b7215c0ad43f985ca0ba47e042e182ee057213fc74f0b8e16fc0ae416b881a00b2086c68f3059032634a87152375020e94a938080b30164761407d913a525ca614059ab4e19b42d28083021a199436786490c7e1d2477185451ece1bec33b86e91ede3c3478f847301ea09a40b7807d02e605e401f8e771cae15dc018920b00b2141c17092ee80fb3c3478f826901ea19dc336875904fe01e4aeb80f91c26143471b802f00fa117c020877925de4b9427095e9019206c417182e907f23d12086c6f10cee19b437481050d921d3c0bf8983112a4c740258049009e143497792ed1ede3dec73b861d0b02280a041cee30302171404192ab1dcd020e378866d0e8e1d2c7bd8f1f01060434025804d009e5c9473b8ef51eba043e30e836f132d04364c98ee681071d2c78f87471ef606c40c085a51ece19dc336810d1da6071c74b850d1c6e020c077815d297e045c7ae8e5702d657a2086ce771dda3d14775810d021e395ca798f749ddb1d64773831f07e93bae3a58f1f0e8e3dec136875906da56c41a08ee71e6a0c8c1df4ee38bb23dd2770c0f903f91696770921d0b4905ae0b5879c8b4b3b8c77086fb0de2629c33b866d0cca1ba47758ee70d9e169431f862d243e116ca098eed0baa3dd2776c5db256d3bae33686650d9e1bec378848b08fe1692773c66d0cca3b963a386ce9dc719dc336850d01f207f4770c6fb0de205cc0c085a89dbf34e41e58cec9dbb198c33984d69db70d441004ed983be50b21a9c71906a61c1276bced7224e098c87d4ed784ca09a487b425f84be3b5c135825d22313b5e12f910904c244a212fc25f04da09a48884ec983ae1692763d4210059254e19e8952982714b46094ec59fba41e40d990429d6f3e548084eaf905e06dc0da8fc6800b0b9c0024851a10221447f3407f80fe01f47e74ea19f023f0c0d48fd29d33084c4d2400188da000274ad2e123464aba4f2c9e5147529e608198a094e30cd45388ab494e710ac0164a71866a29c45478ab710ca22ec3bd887126722964b468ab08d4b1a241438751092a1a94539865f10be22c497a86d5270129ce36f86d32a4129c619a8a6f9d2a2a3c1eb8ab694db262426b488d94e629d45368a6f14e2223453c4e9587960f445514e8f869a47fa1cac28b0d1248c41ca4e8b8442251a456c71328f913a622388ad2fee13a2744c989248116b638685ac905b05fc083882c8c331c0430c4e85a89648a4a424e8385163b1a1a7c719069d0bbe3f087e5144e0ad497c82ee9d031a24c4a49b9809226e273dc6ef0e0615c20b5c26d006205aca664e798cda19dc2854e718ce619ac2854e6f8ab61762736c2f726d5398e0c085c891db0cb438688ec975b472c4548bac84a76214c45420f841e094a72ace6716a5393e2f1915e99bf1c9c391872519bd39360f381eb01ba178a725c1a92025392607d80789c8b3efc84e81a9207539062d585e1300938f69358db09c7754940f881eb01f201e2717d44d03165c2c4314e2daa3a2112713c70f237a5bb219fd4c50e0a0cfc0d24e258cce1984024804f0a21388e387871319390fae1f58a549a2f1cc468b4e21806a00cc0178fa09c3f386cbbc8d409c375e041f283e31821386639383749c2f57fcb0081a480ef01dc03985c89c230bfc9b1867c93d7202492b81912d1e173432e89ea9c1b193c36a85ca97ef28ec43092f687cf0f9c0c993a097d70cdc11b4bbd97ee2ef45f54e0b83ee41ea704c70b2f5d2fd60c897132d1d2ef65de878317e92ef6c278bbc9c0317cc45587609bff1c142b8841b017d2576036838e910b0f5419587550a5e053444c87fb28dd0ed619e81990769188e34f862290d708541be8360868740c41a190fc8fa74ccc5694637902621aa225c3d70e4e0cbc05196873111091e249895c801f187431b8885104e1f4c225800f048d0a0613d828102b129de3438a77263537f61e4926a9bf318ecbd54df586ae55423e6c4850af7104421d40c583c650b2003c0ed0fd61f9c3e692e50af6001c0624d91852a5fd26c3c361066e093a69ed5eb2c6d) (ReplayFast.packedGroup 6 0x621445d85cb0ef6019a687c5bf1a3a343c95191271566340c516d23f2525258e2df85b1228e348a36ec6a112c642c468e83d1141249fc36886dd28aa22ea4b1c5b11a4636ac1e8988514764bd43bf86db0dc646642f6909f1abe144c61d868f0d563b922f7c5bf1a4a36ec6d683c107862b74b468db7267222a48e8800919ad114e2e185c10b624d5c1e083c32d1a17bc689845312c60e4c6e98d8d1a62373c95183d1265637424b1c5b1228628b43859457115e22a4409918722ba0f44c39926b1a9e1532229c3c107865a342df85ef1a265d6438c85d90e6216c46a884530e8e389428996691ae237ac57d8dd51bca258c6ba4d719ae235bcb6c8dd89ae323a48884d138b62449c6a88d151ae2364c689870b2e8633126b8d29f15a24b8c8138d189aa3365468d8d9f15a614b40c880692e2e333a2f7c3c107865a342df85c10b6235442f78d6b15f635046ea8de51aea06447134d6ba212417a6a8d117195a4b8c84e45ef87820f0cb4685ef1bd62bec6a08dd51bca064424a8681002d17be1e083c32d1a1a442ec85b121a217bc2fdccad1bbd17be999886310c24a0c3e088b310ce17bca2b8b068bdf06442f781ad0a26026c82a43938a5a0e4c3859457115e22a440991870a9a106c30985fb07a249ac42492a31ae121266a884251b2d17eebb18d04872735cc69f8a1f1b361aa49518de70bf21a6c39183931bc600f4346864320261b3c2908078872714b438784250d06389c2fd854d0726289c4244d15a24e366c68a870b2e86331a6a7cd6b2546353c2128d8e9ad735ac2128dd6a2bb344c9518ab324d645661eb8ca8945b16fc8a185c30e6234dc6c98a1507a24a8c2f08ddb24d623043bf91590cce1a343488a2d2eb20efc31684530e321b0471251598d5216c43a386cf0a2617d28a1d143276e462c9f7872711762eac1e88ca2a28716c48a1914787a227928a1cd0b25c62f8a894c63f0d9d449e3a3910ca22f445c88ccdd31a621c2cba18ce4a22f4ccc85898851a7d25ae385945707a225aa889d33318de62143918ab29c4b17843548ee70d9e208cb3b86671c4a0efc06c8507138e4c5a888c52d1bde35dc3878493084a1a0c9d3510d8d1e5e2a884d33310b221846bb88b328ad417e6ef8dd91ade417ca2b51078a261494a8f8a1d00f1404e0059012a1fb377c6f7870f21dd43ee6ca8d9f27de354a87ccd750d0e1d7445788130a9a106c21286131bc9253e6808ced129e33ea87bc38b00f143be29692eb2665434669c8d4b136726cc99950c7809607a2858d25924b61d7a420c8410a2d42769f2927ea1070f744f2507d86fe327a3fbc1310fed41d64f583d120dd1fde3fb948ca0e345141fe89e492d725ac913506f91762eaa474d29528ad237646e88e911d61a843409878a0db1a045de411191620444b50505fa48a602282ec5ed20ba219c36a86d1239541769ed85ec9cff39fc59d42f3a6ba0bca82dc1ef0b265b342c68fdf067d415682a84d8a0b3126c7924eff889e3bfc1e042fb85f64a4282ac49d2e1d4146337866109b213742af85d8a09359a40f75047a5262cea81ec6650cee135a813c1911825403644e8151022640327f0cfe1208e06cc83e502389364d72810c6932df925d63808974800303cc00049db839a276a7e6c6ef1f993e7e0cc8f9e9feb025c0d24a2d8d5228b27a6c3db29f9270e0b294ee921b3d347fa46bf8cd62432322c6a9301d128637a86be8017191400544538942114a4d4c70d1351223e1e9888e8fd31d644e140a981521fa280fcfe90341407639192529f2b57ac7ca500787460fd2023c0470082401a80dc3692fb5404e11883bea0235b74aa7853f0b5d164e0f3859303d93fde1b482da9feb19cc335850c9fdf11f422d4fe98eb2510a7efc7591fbd3f8eba48f9a9fbf0e9c4ee87049fb30db41b590589f9f0b9c7d24fa385d63e8a3cbc0f30f2d3e567ca91ea9f9b1bf43808f5298370f6c60d4f1f9e3e43127e5c41b017e0c1417f84ba9f9318042ff86730cd660ea7e3d4d11c893f0e5f58f530cca19dc269422f9f2a5b4a005c22f001508f6539823c9f8311c42134fbb87860f041678158844710641118f889cef38448ce485790ae39da7d0c493002d3c4609181e89db705f476d4f0f81aa57ec28542299e1e08a47884f9f83363e6619d802c841b08341274f958d2e0b1433e4f258d2e3c947c9c55f09ad3e2e0d48fb29f131a5c14b82da9f0b3fa484181b320a13e060a1811b1e8915a62b48f529efb13fcc514f7b816a0b54af54f638e1a4dca32dc2cb2dc118a632d86291ec644c27b8d73b07853ca64928f289edf41340dc8fe49edb135c2ed42e180420b827adc1671eb50ca633483288133127c04c42e185c207a27b5d1e7041e05627b4d871034a07aa5f5c6630ce6134a539cbeb242110664c48a7308313b1eaa283b51d8d2fae5f5835e9ecf0e8c1e14f65a2720ff4896490d8cea24327b1c2eb22193d7e4e392109ebb018c02f85c8858748441af870105853d6e1b7800484bf010c12f448389065b5a7abc33702b13d5612795f09ea708041a88f289ea309dc7244f4fa09a434c0da907e8cb7196c3144f4d91a639c27a5c13f10753d2605780b12c893d1e1ae82da8c4f02243134f45a40226b41e042df8cc619d416f4edb9db657e279ec2bf059a19f279dc6630cea0b7279cc0890232)) (q (ReplayFast.packedGroup 6 0x45412882490632374c5c283dd28ae22a48c393c524d636349518dd0863316c418c83dd0a0e163c2d88d932546165c6ed43199716515c4549187309e2cd2124c5bf01060454128824906320f741d585fb2316612445d86552d7117ee6cd92a3224e379c6b9869b0e464e0a1d5c0830b7e0454128824906320f7424a98490a5a0a3467943198a5a16c45c983ab16ce1c2ca2b9127115e2d64409854d083610943098b8e849316c484185bf04924a8c8938319276e4fbc3918b5a86332e6c36e8b5c84a316c41288db51b760c642f88bdf13b221a2128c5b104a2377c6568dd484a316c429682511bd61c2c2fd8d9d224e43e22fdc70b0a5a4bd44a6885d0d02204c6f2854d08a7106c30942518b625d7c94f8d9f224e47346bb41158106045412884528b2f1c8c9f344538b7e114c2c5cd1d16e236ac8d28ad688a716fc22985d31a4642c46874453968a019c5bc4251822a020c1284393a5621732128c25122321d4c2e185c10b62114c68a839288a712541d583dd309234fcb77885a875742c45c942518b7e16c412884530b160f741d5858f8be21dfca3643ab8b6234dc1d58d2a8b172e2c5b28b4928ae4a8c1e888a9116e2e22229c4530a0f4f949e244538d422e2c4b58b4884a316c4128845307ba5d6c94f8be31a15114e296845300ce4fbc5a0445396a2269c5ae4251a24e09262f485d90b1d045604185bf0b6204545bd8d251b6a36b46dd83cf1c7e1b5c9ee4115810604546f58d41172a09446ea41158b6217ec2d88cad0b62352cbad8b9c8107114c04181150b7e09242c58db32d1635ec66992a324725284283458b8b7e165c6d58d7919a24a8c91c91270b16355c46288ba8b2f16fc32f85971981197ec2788bb0ef60f5c51d88610b7e108c6be85978bc2449c2ea858e88471d84706875e849316fc1248db32162369220fc70d190909262df85b1083e0924668441f8b7e16c4858824919a90a363938a04822b020c22985b1022a0a3420f84230e161d7c45788a91026461c2cb854d0db614b4bcb8d8d2472311a2cbc41b0c26212495192392ed2141e1eb927124d63142211c75319e6366c6e98d730e4e0f5c95192390a5a124c6f38c530bf20904b428c99077a2fc4345888e883f16fc2298083022a0a342ea842328ae22bc45487fd230e165c28392a3083d17d61ed926a8b170f5c938926b1891141e39885b10a0e331498e83af047e162cc55892518fd165e9f7858f309e178465944238b62108c2f0858f8b6244d43a59070851b16c4893828d0a0e36646638d9b0d361c8c1eb8d208a0f108ca2b88a9230e613c9498cca88473334124c3d713c9045604186a104920454211870b2162359c672872707ae1a1cb4a442399e6374cc1e8d72822b092404186a108a616c408a84230e1642c49d68bcf1972120e39391da8847108c6b68ceb233246c4c27442390b231bc3938cbc822b137c39883bd022a0ebc353863f0b1e165c2c588230e823bfcc0980fd209109260418453051a09241de8115822a107c675907d192509262298083051a1a842e185c1022a107c6758a1517da376c1eb984f117e1f941768c4b0d5634d414f83f10f220c24be282491311107ea2b88a9230e4a4cc278ce8822b42c463787270e4633f2041c4530b7e020c6da8dad1b761d542df8cd70b6204546bf92a32472449c6dc8c3d1ac21cac1e9824109261a1ca3b888f115e2f7c3fe83bd261e321a08ac31917be1a2408a93b11ac21b549d64319877a321c2f888ab283d045624a89fb10e21a944548c3d250650644e84083822a114c9ab80831bd637546ce8cf50a5a4a8c91c91271bd231546ba85f90e560f4c12084930d0e5a1444798e71935020e08a84530b7e16c42ec80830d220ef418c86a9224e481c24186130e8e107c36743199b3e2b4c6678c8106560dfca4440838b7e1cc42e085b1078e580c49285290b16020c9e1861321f61d1c18c841f8a2659a46b843198d525bec28340838b621a3c8938d9f17ae1c2ca2b8083115e144c409854d08365b7c772411588a616c49ab81151bd6375457d8cf50e1614b424a8319077a1fdc64d431999ea37ac39883c717e6249419a86890b16005c1d781871bd25afc5fc411588a616fc39885c10b62045418c83bd1a250c661e389251ad64f0c30941158b7e114c2d88115077a1c4c711894f0632377c64a8dd915e604c4195837f0d0226a218cc52d2666217443088131166153ca2b9350851b1cc41d786a712121c7c2c582318e823f7a08ac68f08a61d642df873112b217642e185c10b620f1cb0189250a5216342c583af12c6045401e86430462441c36794d529a2562c144c1ef074607a208ac69d075e1a3c2df85d90e6216c478c894f20221cac08a945711661dfc3a385f50a265b7c3674115a6ae377c51e8a3917f637bc87e9333092a1a14387841f0846217c839903b226a197c08a816506320c5c144828d23e5344e3898d6a97f3223c62a49639be237745fc868927611c4e01e8613042a106c389870b28ae43bc4578ced288e3252389cddf19421c4c877471f8d1e1d64398931d075e1a9c31f89090b1e165c2c586cf13a21d0438285250e3e0e7c0f846dd8d3640722f7cbf3262633d2229c4530b7e17bc1e083c32d1a1b746d78ad91a3e36cc6d281912d611b762df86dd12c6343c2e5c44b19a2019ec3983d11756) (q (ReplayFast.packedGroup 6 0x1c5c7b383c32d9a3f7c2a990e89bd3043c86686910e6e1d2c38b8df1078237a408c835d034a025404482da9be3043c1d196cd1fbe154c2554de9821e43a43a585c50b8e043c6f485db0d223c7c0ec83f5113e1aac14a97d51c2e09bc16d4de98782171404485db298e06940588fbb003a28c2170d58b05c2551a6dbcf2103d9353e151833b0425043e3a5810e8a331c0c6a7410f8362043c0e681d1039254bc6db83f1269659a4a68806f23aa14246ed8de70bb645ec804914520e63efc89a82691ada059c0178519224a45dc127802b2c2124e678e8e351e1639d46b689389b6f54bc08781d12cd236dc35583f49b6f1d1c41183c31b6d379ea9c868f1f25376e3a38d229baf0cbca1e410facd2043a6dcd005227e44cc83591231adb03b47ad412385d20bac887410faa5e4d2c07c8d6d00ba043c8ea871701d201bc038818103621d1c39b8ce902463b4c4ee8db91fd2154c8b28dd1a26a0ff48a24db999d24ae4aa2824f225e44ec80090671eb6447a091c75902461c041dd410faa5e4d2c07c8d6d0a124754037807103021d1c67492b9021e3b4c2549611075e095470f9341227e41ac891836f198d043e3a38ce925721cdc7738717021e38ea091c717024638ea087c10f024536de367868f0bb6454a6ccd08f205a06a47d84d6da9a254bc6b685e310b6365e7b291489b270ff489c4d6dacd235b26c7c7471afb33a495c4d719baa06446a044d189a23dec05d44d189a23e526b6d52f038a1d1c2f186a9104633a47b84d6b8cbe5bd20dac1b521a93566075830e84c3169480a400f84c2003a6abc6eb0dfe634c05f4d51817e106c76e4d4f937a0eea695c6eb0e021bfc6ff427ba052517211ec27b0479345621d90212785142668a85092ced348e333866f0d9d3456354850d2cee18fc75744dba6c2483c26d4d1381e203b47c14d0f898e0164a764cfd9e6a208a674c6690ce21b3a282c50501f61b0c7be4cd586da25a2665c98727fa00b2288d5fb0a21330657c8afb15c22bacc228ad88a1311fc2844cb39ede434a656c8d71ae518d66e98dc51a7e33cc0c8863499235d443ae4c4982d23122642c26d299930760818c1d0c2d31260b79040983b4f3426441b5a10206d48274bf981aa5dbc9054bdd8dd21bc43a7451181aa14425e7c73f0e6a1c125e3c10329512dde235917096b7059c82547b999be1daa153c7b92a8d0846c3382a704220d825a0c68920d92bd6334830a947b1c943938cda94730f4491788bb10121dec1ca4a31871a43da516c38d07162812508d72d06c12816292852300f127d603a91c884ef09dca1c49e38c7e479a4eac29700590d9e1138366939f178c87449a98eb20a64348897518b607749f149a7a4b2549a4bfd6f103ba4f424b5d31b10c228ea4b3c8bb2a121dec99c8c9092c7002467a4955aa122bd24a7cfe70372413a2e0c6b50b812426348926e885302fc21480151da9240684b903503523ee246ed58b0172185c046850c916f176c42d958b268522ae81e84dd2e11227e292810a911f3bbc20c4225866e089242dc5d90bb6157cbb34859815e1062424d033212a06a47db47f78ad252923b6c3db26465e5a38fcd75013e2fca36ed0191f3a06a4840465f8cbe1b72389c26b04c6097487946dd8dba0b941748f7e8dbb3f3c7c1465f87f206a42fdc5fb05ca0ba47e845fb9faa0b9c84343f987f240941738fc4895712ac86145f58d6a5b7a2e1c4d90d6a19f2177c90105dd024607e80908b831b0433e459781aa5dbc90f4223ac16088a29ac76b117620243bd85970a6a23fc1ca8ba88a6b326429a8bf08b2f5f3c69f448b8916121c36745118d5214422c7d0b701e23e6a087ce1f1e85007e08785bf0bb2007c0fb8ebc821f16fc2ec801f0bfe1d1c3a58f771e36163c025804d009e39cc778810f1eb1163e2df801f0bb21d1c33a87010b8617042c789dd0776165c0e88ebc8b2f007c2df85d91ee5163e3358663077e1b3cb348ebc8b1b17a42c4c5d921d10c96c24918b0caa22ec3b641f5a54e595a041c049009e142200fc5bf0bb2007c19280830b861704366952f03ea0c641e3960321d10eae1ee90d4864b007c3ac80830b8616fc39885c112b21764a97858d078e0c8c1658325058e0c647248ef5007a012c144931d0b1217842c78741075516362e187310b82249419a8a030b1a3924b0182888b1f0e8c77f87d50e0e23dc46e88ee87571d6482d8593074e42ea190c925078d007e04185c30b7e17041d5858f003e0c642cb831f863e0c8403c401f803e27b403389f48b2f165c2fa806717b23a0461b45f59a3a2f1c60e887107b648d45d5459797ba348c61d86a32f9233522c7c5c10b86020c1d583c306460c74192831913aa007c1d783d10b1e515c03388a912aa28448c385f48b1f28545f19113139e4a3c4f14507a5462aca1d5c0830b8616fc2e083ab13f60efe18c83c28757020c2e185c107560f0c18e968d063228bc00f8967143a28fc47b870f079a0a3c51843ab877e0c7418c801f12ce28fc4bf83cd113d0c66191832500f1094692b877b084509263bd941e822b1a1c28a8e008107020c2df811504a209242df85b106322dc41d5946119a10eae9f28da4863316fc18c8db3075635ec95191271b6228b46ac43aba16236ca18cc5b1210616fc5bc90b116c24a8c8938b77145a2d52124c5bf0106) (ReplayFast.packedGroup 6 0x2c472831915f62b8439280830b62178c57589630d5214bc55e931b10ba218442688c10b0a5e8c2208a75075e0374a288dfd15ed02de2978392801702dc6e38a250452020c08785b11bd6002c8ea80771b6a1c2c29585d906422fcca4288af1026153c09587d5219602ec1e189d1064e315418a90b6864316c42ec8db50a5637ac3858751064235044bf8c9b294a04c467a8e511c5a153a190c82b19e90a0e396832f1135002e05b8deb1b8e08a4041810f00160a0c3ea8b390c26379438485e31baa5db429a4283816e14745f9800b034e371c1148083021e178c14186a90eb20c84347902b224d147605b8deb010614744bf8c9b0e1a17bc6e3451d801602dc6f58dc70452020c087851d0faa2ce43098de50e1217be2f18dd512c614d69b98d748a3b17142e380b7144a0c6400581a70452020c2f18d710d52258c74998a10e8e148441142839bd63754297851c8017020c2af800b0bb65d9c2f1400b816e37ac005855f0106562c30985351a821d6414145359bca4ce445491d10bdd14766ea8d411ae24ed4c43400b816e002c67a808312fe326c6e3872d0abe37ac3098de50bee1a0448f83238a5e3752005c0b71bd6020c19185db0b8a171c6e38a250bc635c46ea90590a5e14742e6807910c2002c245c8b326723792191c0b71bd617142e38dc70bb628940588d711baa01e4297800b0b9a379410fc86111664ce205bc3230eb208a4087821f0bb202dc3ea8ebd142502de1148323016e087c2ec807723aa3d7404180bb23d61a3c4e88023049e4c7445389170bc5087e05b83230eb2020c10f848b0d1e178c35491272eda245caa388d32bd5122e10f80b7064608a4041810f06431c5c2e287470e6e0c843ea85571d7a0efe3ac8f288643562c30b80bb2dc202e42f1806f2472376c01280231eaa5fb210fc5630aa602dc19187590452020c0878737043e562c141c5db0d1e131c2f1890d054e449a10fceb726620c8205bc083064625fc05b94a523aa3d741148759021e178c2ec86a91352122c3ea40b78b8a171c19182290106043c3a587470e6e178c4b185db2196176c4bf8759016e1f5475e87f6816f1aa414c897f0d221d6405b82cf059625d441189ad09de14842e08079043e0a0a191c10f0106178c1df83230786432a191c0830bc60efc114810f116e0c8a245c2cb224e3af4c5043238d221d2c39b8741109e0c8c893976d09360b2416586d306bd0c8e865884f1eba1a44354832302fa1f547dd8e0d058a1bf43808534864717242458323028a3afc75e921a92c717142e38e27224d22de08780830bc60efc865810f0452020c2f183bf0e6e213c3a588b706a23afc75e8200916f1a444bc87d51f76383405b82c50dfa14d619c89cc877f17642b185db10b6171c2e2855f224e1a3c947849b063263941df953d063e5ddc7758e1b263a1f7c29a484f8782432a3efc7250e46370a369c07723aa2ce4b1984d28ad336f43928972868722ec3c1877b068508c64488c8e8453020c0c3822915f62b841188aaf0bc62bac45b8aeb0b8e17144fe8568846308a4118439d830e5ee2118cafb15c2061c1e88aeb073a0cbc54d42298106061c1148f5d0bc61b4c6da8dd52896218c95389631a8208c45f98e851bd51b4e087808303ba08a40c385d921a60f5c6798ce5185e336a118c9dd03321aa434889a9240e105c39b823087331f7c67a42298da6371c6ea852f030e37ac2e68861116608a44388bf28453020c3698dc71baa14bc0c385cd10c222cc43192a71bd6178c51285c50b8e076c0ee810f25760c6462a9339224e0e646f285db1a8200f432184ab0332066c42782288e3f1c7cb5b8fb293fb48e4318804d063d25ce6b38be9188e5e5cbce97468da7020c2f185c50b8e07740c3810f0da625cc170966f2eda308c5068dbd13fa358c5f0831f315a3102611ca1f17e235cc18f809f18a60f6c7db4a0d8e4a30bc506831f184530be39288912fbe192cc444c23988e62a45f449738bb6216cb3791268da7020c2f185c50b8e076c0ee8187021e4aec3698c2312fe30bc4b983190e4a27f24b9cc2f0632287c506942f12e530be89385db05c1308e6988d292f76308a369d1a11b8a374c8e18c5286874ce46e742e18e9612aa041c10f1bd2020c57d8ae115d60d0c45b85c70b8a2bec39288e5062606c457c82e1063e298c53a86892f2e0a1c35182ef87b622fc9de86d305dd22de56c984515f115a6bdd8a748647175c3ea865b21950b8619183191c92431a041c10f0b120d0c6f4810f01060b8205bd28f2b1d020e35485c50b8e1cdc3668fc901060c6445b96bb016e432c3ea83bf0eb215a2170c5c50b8e0d0c6f4810f185e0b8487485630db9389e9478318985f0c7418c8a1f13fa28945068725185e22421a1c10f0b1237a436186cd0e821cdc3a5810f0b8e171487496050aa6157c2ed8343219a135c6a8903d1fd253147fa4343b06a59bc164835f063225cc1a1913a9c4b41ec7258f969c1b0f041e18337044e05620f6d60d03d937a66f4810f0b1138061fa96929bd3043c2d8874b0e8e37a457d8ae115f22bac78f87250a5e0f243b588bd247e213455e8585221a110456583af088e2bda6f4c7370b8e1d1c0878de90e2e43a42b185db0dba443434784c71dce1b3c33586ab2ade3c426ffc5db21d137c61d190cc9bd3043c39b8de9219a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e4531422980162abc0498af915c22bec57583d1310a48bcc22931b11762b6455e877b235a5e0a049c00b15f22a1c386800b15f608a4570400b883e024c6e3800b085a2fcc27e833509165afc62a8287062a37ac15a948526720bc46da42b59baa0cd46f58689034e28943ac88b111521f8494182b52862608c04d82151b3a5d9cb30976d054a0a8c2ec89870ad654ec0ac448b8126371c20f842d1baa14bc6f58bf3030e3a142e68db510c2542424544fd812637ac2168bf30d12326ca198cf51b8e37542978deb19361c34396832b123112d6396891e885b024c6f5841f034e371c005842d19365bc415c81871bca375434087090eba22a49418a7b3046123c6ce86a9248110b60498deb1b8e1c346ea852f19ea1cb41958919283d107e0498d751b8e002c6f5841f17e63754297842d066a12d4b5f856f18a912d66f58d75030e5ba443088b328ed10b62ed8d75078e1c7c5f98deb19360f1cc3a9733116231543f09746883f002c2ed89450126371c6ba8dd51bd63d8c64d422184420fc469a80e313a10d0e2ed89448127107c0498a3d00160cd43ac84fd096a088414f879107e234d4b5f9661091e127c0718187068637142e88dd2868714d46178d8d26de0d0c321842c896b12d44b1856909ca314a2b4c6890ec21b4c45444fd947a4f444bf82b92de20f240c381d90ed64d0c45d9257068637146e9908b1b3512d65f88be917421a8c448441f8016024c51e83350bb6251420f96bf030e5adc25a8dc517c236f49428870896b0fc42b486350cae1a8425a97df185e1f746b984fd1b3512d66b3809f096a3eda2b4cbf1185e2fa220fc56912c61b4c20f88a90c961a8c3b08c5292c737145f098a9188125169e896f1077a070c86545d18a5e174443088c126de613c66348d787b647123fbc6a311ad08c61bf88b88127002c04983c70fee08c4269c2210f220fc469a954501c62622118c09309a608c46e28c9918a61c944a288b88fef024c00583c70bb61fdcb999153252e432a3fbc09309a61fdc6e28c530d4618d24a2c37f19e5024e049800b05321d4c3ac89450462371464c8c531ba61c94bcb86a307b614bc45d939f0dca123c6cd89090bfa33cc4b78de2928b1a4414c875904421e441f886ab063a5a7495d97e326b618644c489ad040e070416d84c929da348c472c749095508c61188dbd188222de3c1945884631c9436988a90ec2507c32582308127002c04987f71b8a314c6e987250d46107a3fbc7f7116e22a2049c69105321d6411083f1063a5a74b6292bb2fc6024cb06840f05b6184c1b448b7a30e4a0c3698dbd1ac631046a197968fef51dca0f8c788fbf026cbb34235886a08d2369c725230e1d9c3518c470a5e472a269cbf117d22f842698ba88c6b1c943b3841f117627646e9454f8d564d6c30c42358e3608d228ec49b1d1513f64f996f889a71c34a9344b587ae339220fc89119590e660f297d4872f1a3c9a198110c890c8e3798d2a8017002c6a08d291a7e0c8c68f98451a610c8e0058d411a7e0c8caae83971a765a3401e86132a122f2410a841b1a0a1a243b08a2b11610e5e6948d4113ee4ce2191c00b1956350469487251a7e31b4aae870d064634ec01e9509042a341474e975130e90c8e99c932b115e2acc3fe96f32639002e00584fd1bd5002e0058dc706460f241cb83991b690e5e19183c9001633d4197841f115247446b883968647002c6e38cf5064620ac6da4323801633d420f88b11152474498f8c550d560c8c346803d0c26542410a841b1aea28ac5f9831d2d1a0f04b67432399ea107c4578dc70e5a0cbc3ab8de50bee1c24191889a883f4ce46f2950928ee35d2178d5091bc9002e00582f10fbe0f2420f87f70dae5a1cbd39888883f0f2428e400b85e20f2400584b5147a4c7431f872f047e107c38c88b70e9d107e20f854e896b0bc40058a3d07921c5c31a42f1801628f417886d311ca55743fb870b096a334c6d8968d0d36134a472c719147a4c7431f872f047e1d3caae88b786fa17bc66d8cd3308a3392369d55d0da60bc451e87f70e1222dcb4695090786234e2ed9148916f37846e7878324d51fdeba18cf10d364cacbbd8cef2d1a2eea369c2f10016557438c8a3d0c6b4c7431f872f047e1d3c1be85ef19b633940c88c2e8bdf0cbcbff8e1885e30bc451e955d0a3b14742a7d7432eea5a42178c2f1083e5d0c2f742f185e2002c2a745ef99b623b4630454fa63a18fc397871704961d3c1c7955d078205fc86445359b0642c46de451d8e1a325c34d8a0885e328f470f851d05e214d46088c512e861a6c38497c9189e5a345d045358032427c6a486870d025a2c1978cbb2a1233ba178d31d298200f429a8019213e1a04178453598222514627451d8a3a0cb41978c608a3b427cb48870d180113f667983e30c69134ebe48bda883f1c2c20f44b58e161c246d743938e5e1c54a86408d817647ac60e94ed09761a3c04684d2864313f48c142ef8d4629d2087c29f2fa5020e25a85c08017002c660800b15f22bec5708725010606c42e385c5021e298c34483210bc62bac4fe8a750d460a1cbcb831505dd0c86041800b0b8e043c57c8a630b8a2b844728afb155e178c57598851d024c6c53a8abd063e449a114d52715d5043e0058af915f6020c0878aaf12fe2a1c3868a9b293e613a087c5c50b8e) (ReplayFast.packedGroup 6 0x2fec62c8f171bde0c5410d90f521465564082810e855b016c0058ddf016e0f1c15683851aee4c6c4318781070f3404b6a91c0870b377c9ab830f01b2367a187c52f03f636ecc11885d2a1237bc2a18d00855b016c6ef800b055a35dc98d92832d8a219c8e38d9e855b0fc402d8ddf147e1d6400581a70f461a5c2f18d9f10da144cbbe89d125760c74691964f027b1d2478f40b78782002c02d935703f602dca0f870d115e22cc3bf85f10be616dc15684df027a176c8a98f2d2196073c0e281cb1ffe424483280ef061e160c2bf945e827b002c02d83c103f602dca0f82ad1152474409e868f070a54241c38d391a8a14bc2fb868113ed0e1e3868229142504f6005805b078207ec05b941f055a22a494188b10fc21a3c1c2950911da0e1c69c8bcb1a8a222434488750436197409e43878e1a08a450d8dd902222fba1c2c5d90c6e27646d642ada83e22a48e89283034e178c0fa86df0bb61764c1195091436376469c81112ba62fbc4b18c4c816f377c6a5852f016e0cb40c887d90b9a4b6443187c1035a026c15542538d565e3202dc05b055a094c1c2848b18ee51dc4549187309e317a1c2cc7b19264c6c43088c1309e318a156c05b191632243c182ac84a7002c02d8253070a122c9ef8c830d1e0e1c06c851d174e3d345ff438798fe259c9b743858e4a002c02d8c930a5e472c43385f10be611cc2db8c93184a1c9429791cb102a129c631897712f60f5c64f8381080a03d49644253941a094c245838518d5094e638825319250e1639283d1141248bc32594a0855b613c62e405b80b60f1c15685db03ea432c26f949b1f66432c7978f3120fa454c0e7929703963ffc84890651f163564817816302ce05a40a191390e8a453a156c05b078e41f41568385283e1c344549283230e0e1c66c8bb724963d340c3973318190e1ea93922f09a61f721c2d07d19c2016c1e382ad20fa1c946758bc10a5e472c40a88d709a6305a156d07d055a507c454918723a25a6c654848b194d0ab66758ce104a632ba02dc00b070e016c83e8385055a5b1465b8cd919c230343518728855b41f4156438580b60e1c83e8725070a5b1429a848b0e1a5dfc6074535997a33ac3fb8c16870b0e14245863d0b9d0e1e02d907d01b20e1c66c8ce12162330a1c3c0d920fa0e14245941f2f8233121c2cccd184a33aa156ccb719860454670405b8782016c2ed90cb22a6073c4fe81d122924aec1ed83d11836309c53b8c2083eb178c8a9405b80161e3402d8697078241f415685d92a1223b40fa8d2d1a4e22dc60f405b89be1a5c25383c10e4a41f415685d92a1223b429a872500b6094c29789bf184e26ec8e586a307b61db440a8867260e10141c383850be203d42da92c891db0a5418e901b05b10ab624d86a909be3cc48a9976d1e5e432c0e281cb039e02c479e94d1212241947ff92cb225a0ab4bc3478d8782178c79988ed22a6258c3c681f51a4e42c468848ed87823ccc392915312c625cc29ac48b0e1a23b429a49738e4a016c12989731a31258e3558295063a258a3c6cd2d18861e344d449fd83a2073c8a492bb13f9289e02e8e5a944b06a481c42b586560dfc15a4a13aba63132506cc6920ea32220fad07503ea1a8c61f41f5865a41d40fa8c3e93fb0f6c1e88c1e93d7462446b49d9832227acab8886910c617cc3e08513035a026cb7e46379a4a07ee0fd85b30c6d26a619681f587ca07d4c0149738d4262d469b47df9bba087c6f646df9a3655cc6ca42b79e561b7a09ec41b0fbe0ada06cc68f0a364a3c354849b0eb20a6493480bf13ba354420d80d918b602c41658f370bb22614893910d1aae04f431646ad8e2e1d642ff86ad0e5e5c944b947299a12224202dcc4b00b634da158c70d0e5222c445487e125060ac429789a926e62224344865913b10ac65f78d6f100e27f48cf82b1050e0c4c91c8c4c93fb085410d803d1bb102de6a58bfb065a0a2c0c880b7073527de25a8cb0900f201c5f749d9896a32fa4d4cbfb1ec62f4a4b9c72f240a0e944de8704883f34e420f8cec92c71a5c68782dc928b44b46b6911c81b30364b05491f9942246c64e49198faa0e8c8694807813e35ba3ffc5f90d3e289a3f1d89330e91f761ed83d7181d150e39685428dcb1c5c3a746359b8218d461f46dfa56e118236cc287092a1d5436c86db0dbe464cbeb46d9892a1d5497a86e510be1b649334729a35261d45e9471f87a61a7c17646e3999e1b4e1e991c08c831a74320469388a6315a320c447107221fc27597b10e5118f645e88bb0fe61dec99c863d0e1a61d46b48cb92e5e00f231ed47718ed18d69388cd88ba3542464e45cfa6de33122b7c6f50aed15a68f397d48497092c32096da8a6b5dfc61044fd87b61f8a245c7250a5e2eb2177d87307a201a488a922905dd00260348008885b08cc31e441fa63e313210fc21f30450e7618e92bb2fc65a74b0691e71df50d0ebb3920b0c8908a69ba822885e31c6cbd542ef958a5c52114c1910452193c2e742358d2608d215ac72d04820f4c3ff872884531d7445492830322173c2e6865d0dc6201a049c13f0251002e0058aeb012608a419a8afb15c21c9415a8a6305de22a48c397df2f2e061cb5f8a7485df21c457c42b580162bac114809315c22bec1a183bd056a134c17742b5873a5bc2114c00b15f22b8457d8aaf0452)) (q (ReplayFast.packedGroup 6 0x14e45e740658446148c436805b0d8e1a3c39886490c7e1d1c323864300ca174468b96c1269d17462f085d90a721744764486d8446016c44f89f70bb218fc43695510396071c9a1857e90db176429c87470c7e1cc4363868f10da345c2d589b10bc2487c4ec49f7913e016cace89bb899a276244fc2230d8e1acc347805b0a4635444d495512aae227c4d8c5d90e6214e468b856b0b561784ae684d693531a3c02d8eb713b20f1c1e084b9240d227e291805b044621b6363868f0bb21cc498e87470c8e14e468b85ab0bc2174690f935f09ad148e111805b099a148c2e8955113b1174626685d913b21cc431f87470a72345c51a85ab0bc221b2291c4cd04461acc02d85d913b21cc498e86130c921d1c323873f0a722344aa885d10b561784c02886d08b608e40128029028601b48f58e890782460433c8f028447148caac8223113e12fc4fb489f8d1e1b3c35586a704a9148e02d889f0a4626a425f89b0935325ec4d489bb0bb1227e44f82230d1e27f4aa88eb70bb20f1c1e0937705323fda4fec89f0446013402d85d90e6214e42df87170b561d3c13989a912f6570c0bd8a049353443434784bf2c82487a44fc05b0a471a3c26389a88447443402d93090a46554411181cb113d088e291822303ae554402d9309221a227e2bf85d88447148caa8805b02aa055c0259309221a176429c857f0b7e570c38b952903c21684218889f1d6e01e411183c693ef221c4ec805a9363176439889b093e7345c2ec49d9ab8617624d8c5bf2b861c5c8ff874e8a4726c429184bf00b64c2488687310bb214e42df95c30e2e16ac3a7938f08b526c634786cf00b64c2488689b112f6487c2ec90510e6226fe29c85aa937714e42af87311d9126c602d868f13531b3c266866b0cda176439895c30e2e16fcafc817b0e9d1b7e17286de8dc744dc371912a8dd3355c2bb86e92bd5260e3ac977292f71a3c69184d692ef0b1416a867c92e70dfc66847d989fa536c65287d918320dfc8a049678a820cf4094433f9e623cbc19f495d8b4e013c4d84945a01241cc89291351ada451249ad5a72ab2289c0aa81bf039207f4aeb82ad9f5e041415684ce923f1b9c37685a8861f3ecc187909091b340ec46c917c91db13544c48f4891af44c4801913d20d235b4890446988ca11a48b54005a09a3f9400290ac8fc7305c6078bfd0fc6301a060c7030a8203021c7c155071d22de0ee84aa808f011c021904c8073434c872901702da43a40d881e70b4200e2023d01721ca413401896830f5e403201cd0e1008e3f9417490db202e439401c80312dc520de239846722e916562ca93168fd34dfc44e45a59fca42b482690c31ada42da238c0310066403a130c5a504c205a480542a185421fa48bc847122cd0a86239883682d73bec34b82a11f1205ac26b486d8056009c22d80750285219e3e58982906f11b423a916c8fef530491092368fd311bc23b91688fbf1cc49a787cb0a691f6627e94db18051e361eb872725d2544a3a2d56f29251ca69c98279230118f60cc863c8dc73ff48318d6d22351b7e1748fec8da7334c1eb8db489fb0f4427e460d8952116c23d921f115618346a846599fba410c85480052165193e2df85390e623b2431ec19b0fd118de7ff894520c9030604480c08ba35544aab85a882a705240a394a502a5173ea068e992a75160ea6f81a51e5e0074a628741136115feae1921f0d6114d62d3934f0b5211fca7d451da2a2160483344b5a2163fca1c3d093206206a47da4385af96045202bc10100ae53b2187c1a9205d08be25b822e856315d425c8576855b0ff442441fb80de2572032c69700c904561e083c7135a6204380833d1d11038e2a590e8816f27d4968405b81c602dc02d811518e6002c6508c8d192a4f7c114852f190e1b4436b9509123d038e02d80b7194231f40718c8c822b002c02d80b71942323408a81fb19024f7c6438c9530821a042e841fb80b602dc6468115093632840d380d91a6a2ebc601927d07a6319208acca118fa038e53b8c94816f016c05b800b1b823734a0f88b50f021c341148d2f022a35944549283141607ec6c59553030e274407141fb80b602dc0058dc11b9a507c45a87810e1a08a469781151aca1a3c28e80e2822b373408a8d8b19c60dfc369840713e63112071cc450da6338a05bc0b70016016c15680e30bb607ec1879153219607d40e8929729460ac2187d41f116a1e0445492830eb2069c1e38299070a24242478889061d0e161c28d95022a35ba0fdc00b00b60ab4a0f88b30efe038c2ed85f30a2622a494180b703f60f1c15881f483f71d640d396c52d3a0c742478d23111218cc31f86431b2a35bc41b87de81c7002c02d82ad283e22d43c088a9250622c43f081fb016e038c1c3830f0a5e608c444865d0c9e196425a8cd7199e306406c9509178633ec18a9358870f134c05b40e380b60ab4a0f88b50f0202dc1e380e301b20c3c1c2d41f116a1e04454928330461b8c61a430fae72470467640e3816e0f1c14c800b00b60ab4a0f88b30efe17cc28988a9250622c443f8759034e1e441f887a32d3a24d4355831d091e127c071802d104653dc444863331ae3772156c0b70016016c6ef82ad061e35dc2ed931b22a6432c431929703a21e048148386861f07ec6dd8ddf0eb24d5c0d3830f1b3e036426996612a12) (q (ReplayFast.packedGroup 6 0x176a21dc6a90bd110d6373856e87bf17646ab94ec871f5d9c2b5976c867f00849c686e885a73bf47148f151dd235b473542c993420eea13ccec7033600b2122c6df096908be29c822e8487335c1e98c3c84475734bea41a387e2055e14f92b882ab0a649e640e383460b4c831836f2235036621a871b0aed016e37686fb0dea1bfc29c971a80733e0c7d28f8d1ada3eb2002c05b01b2001401c827d071e27cc071403980b6001436480392a5e03640aa81bf044500e606c803921d105560028157020a016c121815503f9090e02d800501b2055ca9786c90447247c6a3415780b600e406c8157008e1f520abc03902ae0012032c10100c90366002805b01b2088c12192972196091422785e107be4e4c02f83c1078e06640cd83a707524aec16385ce848b016c12192970446432c00f80c100b6090c94b82232196113c2f080050d861b2436686b70e621d3ca7d881d1d920f04b32918f13061354c1242438446030406c805b000a1b2412287d5259a090c02d80c1044609143ea8a27000a0414aac95a700f24b340e5952f01b21b24398871d0e9e53ecb96888b109226b48c7914b1949091611180d900b6001436495a121963e040bd824281ab16ac06a857084870f0400f972d1359088e121800500b600e496682230d861adc3a585d91aae14e438b87312b863b2431e83c11d525c22121c00500724b34060822301b21adcbe58eb7022a176a111c17b2725068e169836d06d6415a060c0d900b6178400281010346088c13e838f2596079cb37983523fe0afc06086b72cde0404a54824305921b0c366874b0e621d0c38e803d1d92013caa78beb1e9219dc24e87051f3e5c22121c74b0bb208be38b95288447088c02d8005020207f40bc81cb038a54bc01c80d90d861b2412287310e9e53ec5ee972d103a222c38e8715135a0a9c8c7969f0fb24522111c039000a016c2f081a301b2088cc1a90ca8447001436186c90d6e016c2c98bdd103a61fc86541a38a4e55ba0a8c035006643fa06cc1dd000a074435b80d902a24e4c0bd93310faa26a42ed415183a203640ee805b0072432c3ea85e10782007c2e840d9800a074402d80d9272605ec0a88157848a432a0a8c9bb0bb5036600286c30d9a1adc01c80d9089e61fc32d80bf08362faa06cc03903a2432a01cc05b0346016c00287310d9200e2032c0572dcd00e637285d8800b00e40a881c302ae0f040e080d907520f1c34882db0fee4aec0df8005030e019402d81b10a9618a446b8731003e4c742d487df0a525d343f181ff9e0a3f648304157807205440e180650445054e14c97a482a300e400280d900ca016c02390cb1cd25b341e089dd033606641d483c70d220b6c1548919074e113c85b81b10b1e007c0a884df254627348f381ff215a0b9412e831b0fd61f9c3eb92e50486032c1b98fe503a641320a8d6cd095609e4a9d8155134a1f7c103931c81b3001401c805b01b207040df96252686152ca6887310a6a16a431f94fa81b3016c0328039000a011c0a887590e621c740a9874b0e921d0c3e581fb2c9252a434880d902ae39a416796cd007a27747ef853f087617d411786ce82af07ecb24829929521f2c044960709a61ca4a608155263a4d3a0a9c0650072054c73484aa82a70194865415180720224002806500b65c440ab83c11e621cc42c140058072019402d81b10bc2075c0ed81dd038a054442b8153219642dc86983c707820ea400f904d0d220b6c13087f7215a0dcc00241538e62560ca9f91ff0a721c5c76485710e9e18fc90f415180b61cc401c81dd03ae178403281510e3a054c3a587490e861f2c0fd964929521a4419f87590532227c36786a70bea487c764853f1192030219fc3c12e22150419f415380ca00e40e288b682a3560c08c953f1e7214e438b864f0ae100e60a9803902a2019402d80470a46152c49a854b2ab2019402d801f0e6206c448f85a90e9e1c0c31f89ad2d7e09540e689448a4700e403290e8870b040c69e415382a200e4032805b008e432c2a5893500ca016c02390cb144e1cc47e385a9123e1c0c4db40478e62554468b81528073016c39885e102a2019429183c7003e1a4401c81cf03a2072caac95a70a9626b4c4086cb2e5a1c04381931d0d6616ac9af92068073016c03281510a46007c1e385e10f660b3c023955103c2078c2d090b7257626b41d7923b09561d243e5871300721ad41c295668f670f1c14c869100b61cc43ea82db0ba226b47c086ef00e605ec3a786430415011e032805b0a460f1c14c801f0bc21d642be81b1059e1ecc1cf83f103ca17444b390b704c221b444f90e1109e1d240fd88670e26011a427ced7109d227e35a87a7099229e2427c261216e016c2be81b1109d21b613090b70afa017c0c2874921d609ac2e7960b13ea213e02390e08b9f1d0c4c285cf0b3e0eba3d9d7cb03ce58344e8956e8ba31d641cf83f10ba2051c0a48029004e228c03a8073049e4c7422d45d18e6214e438b857106461572291d0cb03a2088e2a58d9682a30f04032805b0afa44b4848884f02a245242a58d9282a306c40e481cd07ea41947ff82e3022603b4adf879d0f6605440998167229e1d2c89c4039a16e164c01c40658bb6016c11186c710da148c032804b02aa074c0df810b0c59019611186c70a463544436805b00ca113c1e083a70bb2) (ReplayFast.packedGroup 6 0x4009866b0cea005400881792ab255e40fe80f90616295401acf071de20b9c7184011802a004400087490e0217f43018159050208dc16781f713b63c1c78d83fd1e7d005600880010dd61bcc37f86750cc607dc00a81792b3a21dc31682db1aa203e41e185df1fbe3d2a00acd570f9635442ef40118e92000437c9577002a0c8cac280bf08362fac37c8323002620940084015aab2213cace886c802302fc2fe8a891506109454040019d4e3af40088e590001004600080110a26007c2d88013034e17f400a85ff25262bf457b8ae5160617b439287092775005645d88c10ef61dfc2f6978480230044380801506c6056405f841b0ce6198c1e382cb1ed90056331866b0d9e1d1c00040118e96000675e8ea700226344008881d0d920044436881d10ee02ac00980bf083619cc33180c1002a135c2ef85451bf6000475a4015802221b416f83c70682207443b80c104b2005405580bf006a562c7608e1d00821e2c4018ea51d460e241fe8eab19fe03145a742df90da004440e887704b2005405582a905be0d0474d895119fe3a7a16fc01504b221b4008881d10ee03042ff86012aa23ae472e80430bb21514221857d0b0258a475940118022228c37c83232ad23cba008c8a300223a9c703817b06ae4e4c1e2401191460044af68ea680230cfc45180130e9237ec753801506b205ec05f80350e0217fc30183571bea3d141e383c500221f8c44b82a926161f6416f433f9d7a228c3a4833e878b19d43318e7d18090b7e3c28793017e56a4ada8e8c84b33ad407a8ea2826b0b7c05f841b0ce6198c26b85fd1c063b3c55f8a810436296a060c8591d96098c76640ab90ce3ae200ac0bf08da11bc7b040138182005400987010bfa180c3a5952f026a0d840558f3b0f6504d600a800503ed030606080ab002a004ca97801f0cd619d49a5874b03ee01bc02e80f923aa06c40029579061604fc41d9297037e24e2060c013003e005412c80c1026a4d2a12cc0152cd2004a060c72901570054a688012802b3a9c009801502fa0304243801f015500567538ebd1d820f1499886df0026576c00880c12cf617fc300801f2c3602fc38085db0bb2129c2a2874b0e8e1c5435f8429000a05641b18259002910a642d85e4878b17fc3008013003e586c06086032b3238ac00d8021089d030606080bf083619cc33184d7002610a41e240c19d4e198c33580c100260f14367817d017e106c37986eb0202196c1658e650ac63f0a214cebd0ac6177a1e2c3c500260014060866b0e02198c3a5815906c61b3a1e2cec10026179c00f8ea6826b25e48ea40c18e8e004a055c5c90ac63af2009c0c10026221c05580bf083619cc37c8663026a135c2ed83230bbe3dca055c013018202ac40e81f7039610a444383c488531bcc37f8e40878b004c055881d03ee073c2ff86012c52227a09ac0132b3a0302055c013018202fc20d86730cc64b2c02e80f901fe504c94b81f7107600141ab813f0bbe3cba009cec10182004c05581351d7a176cc688d50826b030400983c5017e1be42ff860306b252dc2a283232a9a56343a4930b1d721c6c23785d703ae00443d384430912002c09a85b7118e10a22ebc0bf08de50b400885d68e37030400980ab0df252dc39483228baf50b42f3857d088702fc01a87df28f502ae08c95651be652544bf8f388027175cc6880130e523af2009cebd1d4e1eb42eb881d018200142ec8141027e19d432386490886012c00981e30c5a02ac7b844438d92110c0f38cff0e3625fcc719707015a176a3d6c09b0f5a03042ec813f0282175c40e86030c02176c2f38e5f005a02b431647ad8de6175c40e80c102561bfc33a87010bfe1804aa883c107760f240d386470f7a22ec43292930f7216ac22d85011cfd175e06086750cc605ec1ac8ebd0bae3a9c1ab83c727260b6a2ebc74901820cfe75380bf083619ac37f86632ad20d5c1e3833f0596566441140c18cd619d438088a30182175c3d6881d03ee06c400281bf038607040ac8cff06220d8c49c47ad914619ac33192cb020e0414a5c45d78f5a355c05f841b0ce6198c44598d109ae175c3eb488b81821eb44518d57017e106c33986632596504c2eb8e448f5b228c38085fd0c0603fc965881d03ee222c00240c191464a5c45180c10de61bfc38086f90dd607dc0e587ac8183228c38085fd0c065e3c40e81f70182222e140815911164842451c86d1d79227e73885e291170b3c11b486d9aae1762433c16f1d4921667658ef8909f26741e347e39d721f7e0b48e5c8fb301140218e608faf3a4470781a91ca51b8e00281f2898f007402f8144848b040c26398a081c71b8c071824509fa30623e5d78f0e0217f43018159059e1eceaac82368f5b07dc51381cf13311ca605f841b0ce6198c7b6471b8cd619d40f297f88e2b3a940b38e5c8e271aac9c84703a9823d5c12746e986ae12aa2d1c7b50265143ea7887ad0a1d16762d1859d12491b96a4b89c28dbf07749fb464f8d1a484a31ec9870ae917d67de8a252135174637e81252f6d173e35986bb2bd5163e37b8fcc86db163c1b6836b207d163e822836f2155160e0a4856d270d15c61b790ac802b0054759456f89de1702174c2e91fc9152e8648f012085149e011801b00420a6c4e6452388de1fb225acc4916b64302227c5db10b217621c7c5d9071e)))) (q (q (ReplayFast.packedGroup 6 0x1c643798d4692072e54525890314562e4c5c282ef2162122c5a58b6716fe1d6414c80c50e024a8c4358b5917221b4c391869b1a42284c1e493c094572c4451586d3172628f4a424a2b962228ac5c78a39147b22a48c3984f166d28ae5258613007a542420d821516b228ac4588871172528e699c8b92944b4a9c45a887094271a1c7d04a0d8016292a505c47329c11e1e239816f0f0d28261a885c8896f001452a4455810e12dc3828454812313dc0484a0186820012222c17308891f763ee973893ff047c0df93f493fb00942098f3693ef1b7cb8842ff83d607a4ab782ff060a1322293c6910a4d03ae0758fe693df1c9ca1f49dd8d1225324edcb71190626ec6684193956606440c98a4e93ab620c0ac4975a7ee433244ec01f1a8d081e8f38207244658b2166c729033d09c62ea933e8243048496f406584e225d202bc06500ae0b32372c6e511391d8e39885e682c304840b046d39b6a36cc3b18b7313aa347c669872715b200143698c3913b62f6c15c8daf0e125dfa4edc6d31872334c39398a88ec72b646d2818b1b4a1b4c61c86a32d161d8c6d949d98e0217a2369cad91b4a36d46d9968b13de122c85887611b4635ec4549283230e5aac5b984570da638f24eacdb51b66112c66949d1a3a2461cb4d49cda66625344318651254e47624e1c3fb076d26ee386875f07da521a40bc37f0e1a4b04200864b27aa205a2dec3dd0b7a516a4dbc5e721d126c60e196f090d71cc438b85390b910ace45a878111621f84159886b080126a629c87310b7e1c742e485ab06a255424cec3cf1c150c1e18384c0933313046cc4985944e13f2469c34d0b91038e27e81cf038a074400295a72ab2289c469898501c60e3451895d7020e1d2467e4253acd2534467e40e3836213f4aac8005130a07440e281cf0396234c34893cb0d96509412980e2930b54bc966921d02f2260e90889798d925cb2469d55911a654bc966921d02f225de53992110c865cb2469d42512ee234c260d4db098125deaac86ab25724e4431f83af19d213cc05b4975a982361a49ac6b70bad13f62ed90ca898313f449a44b385362752224c4c10966175a077c0ef09c211224b3ce67156e0cfc69c49638d5214324acd3c31861251e36f819e8db31a8436c49398d22179249acc19079630a2492c3d122b12486c278cd0923f1c149b192ba92271cc44d286f8921b062cb7688630f8207e4c4c8bae9213023cb33451d8a3a4532479c3c1078a0f0a2ced355060a200a000c0010b39149e0008526848b0004122456f800215ba1c2c0010709173e00085ce8ba300042e845838002160a464c0012ea9020e0008082918f00044b148b78002260a2cac0010b29015e000805680cb000403248ab800225da451c001270d134600084d0877f00041df408d800202321cec0010739227e0008d0e8a0b0004282435380020d4a153c001054d225e0008bce86cf00041b3488d800230722e0c0010b81222e0008908910b0004455487780023b6a436c0012a75219e0008efe8b8700042e148658002407a42cc0012dcd213e0008e7690770004ba242d180020b42416c0012e1120960008f52903b0004744434f80020d3a0adc00102b5200e0008e108fc7000473647df80025eda070c00101c11e7e000879e8eb700043ad436580020d9225dc001097505d600081748fb300044a347d7800234d2048c0010121128600084a08403000410047cb800223ca3dec00112b11ee600098a08f670004c3f47ad800260c23d3c00130551e8e00089cc8f170004bbe47298002599238dc0012cb51c5600087a28e0b0004b4e455d800215721adc00106b51c0600096608dff000448946f980022492379c0012c051bae00095ea89e3000427846df8002531235fc0012bf91ae600090ae8d5f0004afb469580021ae233ec00128d1048600081208ceb0004a7c4673800253a2335c001289d198e00094ec8acb00042b244c980021322301c0012339180600093448bff000490d45fd800249022cfc0010b3d17b600090ba8bcb000490345d7800219f22e4c0010e090a365b6828d1679153e8588b628a232a9c2258a9289d30f8c55044db984a2b9a244ca6723522a32164c719066a0b22237c33527b25a94490446b87b629aa146c52f0519113e35597fa888710bc11b4429813e280213cd54504f10ff634686ce87bf097413190f0878b1a4414a831d1e8e0aaa1b1d84f208d0d660a08184867f062c72a42ef83220bba191d42d1a2d0bce34a96ac85db4a4400080fb05e509d613a8f6a85bf435484081b71fcd0b3616696e084ff1a8c9124259853e153a125d76d09b5069e9a18510826b0f4c17640c58d2225d2060c6af049502fe34e84e881571c5c13f40358e5a221200ac70b13fd004e3448e82801f11ac00740119ab64cac6ae40018022289c00040118002004cb3480108027004cc688010802700049698011802a0004a978011002a00043a580130cea1c042fe86630c065344aac82dd046e0d8409a401580223cbc00080bf083619ac33986750df2198c2ed84d72b3a0f7a008c001002a59a4008401580220004a688d510bb60004a688d510bfe007c009866b0cea4d2ca97955901f255e4486830b006a2232008c0010de61bac00881071da20004008882d31a1004600886f30dd600543a792cd0001005636480119b0a) (ReplayFast.packedGroup 6 0x10da143cd6118ea0a1c5aa8cb51376357a159cd611abe0ebc65a83d72c46184c6ad86810e1227ba143c0051571017e6d58dad08de0a1c45d805f1a3a36b41e891a6850f017c68e88090ef636b41e888f9072a2f6202fc58b066a120c02f8c371b5618ec5ec8315050e1a246d683db31520acca35463b9b5a162c15c8da71b564ce4454918700be23ea2c5cdad0c76017c61b8c8312e61db2241cad70b16120c6d6463b8e4e33422c5cdad000a162a02fcdad15ae017c5b88005211a120e1de8bd91b5621c4237d2351241017e668805f20fa320a02fc05f03620ef46d58bd909061a246d387092d31017e0d8863b066a4f640c38dab090611bcb2686b900be368235cc11912560df464f463b8362162e4ed8daa80bf1aacb5a83350e320a7c3ac869112720c7415596a72796017c03195d90b921ccc18544838b16276c38c8cd10eb20ae414f8bd909061a6434d86a11b5235e46fc97930c761ae4b1648fb99a249c461b48f99b564ce46d3941f2d1a320a47bd0b901e23e72477c6710cd203f4301415b803e05dc0ad48ed94a2294c47688a9230e613c52248ed91da51dc52348ed90e24ce45208a4d11da46b4a2b8a4891db507c52148eb80ba19aa00dc01b149d238e00d8a3c815f006c05744b3803612ca46fc01b122509e600d82788593006c16448d180363c3231ec01b0c79045600d81149197006c476416b803605aa28cc01b0a31223e00d8a2c903b006c66547a38036223a329c01b146118c600d8a04863f006c18f431980360c62316c01b2d91187600d8f5e8833006c20c461b80362072062c01b0189186600d861888af006c22b45b7803618b22d3c01b0f4510de00d8436898f006c4e343f38036575a1b9c01b12ad0a2600d89bc8367006c4d5419d8036269203cc01b1341018e00d899480c3006c4c7405f8036263202ec01b1311013e00d8986805b006c016404d803601e2025c01b0ad604fc53640498b6e17c200dca2700350076100921080370674465805f00ba013c026801d00360124030806303660fcc0cf8e17000a012c94786310bb60a240ee897f0bc2238c48e83af19be18a44ad91da8097017402f80610366232c0318e17003600740cf800507e60674027804d0096131c4bf85e3075e23442ec898b11d642b41b9904c898f017402f80610366018c70b801b003a067c024804b0b4d0fce0d99099119600141f989d30036017405a81b300be0134025806100c6385c2ed84c703ba25fc4a1809f133e3edc7c783731f4d131e1f985db00ba017c03081b300c6385c144c04900960a2486543f38366017c02e80490096018403183f31c2e131c2d3c2892199131e465928f13d206cc0c38a1d2aa62184459805d00be01840318e1707e600140ce897f0bc6250c468948513f50fce84c81b3898e186c0ce83f300be0174024804b00c2018c2d39609133e29e40d998f30c3a277c3558f851286190c51787090ca6271414f86c926b5169e2d383c9098e06741f9804900961c8c34d932b247a22ec3bd941f10e2237c53c81b307f618744ef8f850c862ef246fc90511f65a3447c45a7898e06741f9805f00ba0124025806100c620bcb04929311761deca0f933911f62414b46887111f1131e1f9804f0092012c263882f075e241a263c3f3033a013c1d78a37120e243c45d877b07f6277c438893687e7232c0258049000a5f2c0d8805d009a006c03083f3016a26142ed87d506ae131c1e19731064e1692263c9df2de20fd21f9d28f07e6151446584c70096001402f805d0036018403185d90faa638c4ef96f12afd0fce947804b009207a40ce83f30bc623444eb90b113f50fce94788f713d90676024804b144e06741f988df12150fce50f8049033a289c02581e92d9a007400d95bb147e266c39381870792013c025895f2922285446097bb0efe17c450385b10b4d06761f983c911960674002804f075e28cc51f926b11861e0447783f512be25fc8e2893a91df013c1d78a33147e1a6c1f9819d1336277c1f8893b2f9227021f9ca270096266c02783af1466013451f83d7219e42ac822861d06de435c3a490be833b42640ce804f075e0124485804b144e29e451981b30c3a3e14417804d2e9e23bc14f86c9061506ce0268049009606ca0cec90b1196289c00e801b0092012c4e0819d105e5d841e189df07e5262e4c889972f12262a55fd1cf0ecd06ce81f8fd7036641da4adc69b12b5277e14a831d0d564d6a497d25714f5248e39293d691ef23442f148ef92be28cc120899a91c70174030810f11c60c9a3ffc2870ffd23ae47588ef11764a4c93f89de91df1dec4778871124523be3bd870b23164e0449748eb943a27a44fd89dd1285238e02680490d560c4246dd4010be1232e47788db0092012c51388e311be232a471ca2711ee236c024804b157e07a4b6688eb030e0f24391942311c5237e84c885091b723dc55f88eb0e46236c46888e3276e237a46dc5e311ee2afc475929311764a3c46d98b911c52afe02783ae94f3013c024804b1fc129d6344801914a929ae0f180e08c471cac3114a4f824a3e640ce484190821ed24a4c0271291292e1e58dd6947b1c644e385c88b8704643ef40af893e008425980af0b8528e61ee8cb080d71bac0354a2ba80650b406ac53901a9284e42f88bf2365166685a85a8824304842cc94148de7)) (q (ReplayFast.packedGroup 6 0x1cdc100400388ca008403280472186000c82681131e9e434c66a87af02ce010c50590e10d9a011c255400384ca09a48528003216d011e023846481f71bc437d85a880cb119486580f902f21b8c07d80211b2e0bdc03240fba19603e49654045808a4482010c4650042011e0bc8ee0808b07fc834836f227900860108465219642b41ab90c3008a0dac8694045808e119401090cb06ba42941ab90c304ca0d4475f8045209a05c406fc86b2a9501160d883410089011e232802121960d5c861835d214a09941a0942d1e9e41341b68045822656c2010c465000a554423790cb1d7e3d3c826804500ea01b40be817b00424394861814706da12ac38b80df113a26a402393a50a02121417d811481bf2ccc2c090e921b64adcae2404588ca5544237904d022642b40228f4f1d7e00140a48143023a046c01080e901fa03ec87090b704ba21b4861816706da053c47e87b50f5e58d4b4190e50ace4362010c46502360474010846f1d7e5544002812b01be0b8c436904d02263d3c856800521860db44b48b210f6e1f6c12d8a7d040a283c59e446f88ca05e407c86e288cf1bd429c86be88cb1f5423281cf1c8911960fb87d483e707ec0f94443a0a6440c2c0910081df119c07744278c4a1b7a210c797295510262048465084d004e54f8aa314ae1a6c009441d89122c1a194c02b088502661948098868f14e42b6942d0bfe1662192c7310a721c7437c955082972bac0a58af915f60f7419286d3083a2b84b618a77068e22ea20ecaf902962bec57583dd064a1b4c2108aaf0a721cc437c841c8843052c57585d315f5107654389bb15350d1e3bd8420829710743698347155e240c506814b0bc22b2c57d8aeb15f2274492f88a908432af499c8954883b0d1c5578afb15d62be41e88324868f2834481814b0bc22b2c5758af90eb20d1c19a897f10d6298c4ee86d2868f240c0a58afb141a2a6c39385e115961a84543928b15362bec1eb8af915d6240c506814b0bc22b2c24a925723221fc4195870d15f61c9c350857d247a22f43fe837f28de01f41a3414b941a107454d8afb07ae2be43938731084214e468b86f902962a1c386946f084b4cd43af442195362bec1eb8af915d60c94369441d95f62abc57c844b15350ffe116804c87c31be41fb43b58bb615ca1a4c73906b50cfe568946516050cb619a87ca825f04bc580421995d22b9c10c8aaa84f30ed413c42fd87ae2a5a10cc44b152d04c621584b2825f0044579412d825200b204fc31d052a5ea2019cb2b04362c5a008c09f0022001419f8005034217641e09090802300444549339160d004604f8ab7151a00cc008852d0c0a4a0c8e8918d25ea574c4768ad314aa1764b3a409f813e2c1c34080330eb214b43028e23002204b414c87012a422b4a096c5d9013e2c1c34080330022181448a894d15a5027e04f80110c0a176448a800503ee163204fc00503ee1d6400882990e0200142c640819d3a2cfa019c0331a4a2b74002819103422dec69283f7133900ce0198c87002202043ac8dbb15ba2f7c3409433031621d446788a9083618cc94195531afe1a3cbb382a7221902066dd86810eb2321c008829915ba0014a198b7b1152062c94195530e0235fa019c46f16f5004604080110066349404f85dd0b5e335c1958dbb0d06124c388837f27a622c445788b5106a1fcc3c083452ac60854258809b05325ea4189831d04860ffa040c5cb084a16bc096885d10c2204c459808127a62c1a096d1f10b95028624b84990ee100ce2ee85af025a182c09788450066358456180818a5a22b2019c12f108a20c42ee812d0c1616bc10c860700660cb404f82a90e22124c098852d28fe22b4251854d095a03cc23b88f50f0a1e4cad480a101025a22098cadd000a2dec534880f10c24a62097c12f0b5e04c494191f0826347449418d6115864fb432e8348825b04c432e812d25060bf46b08ac3069314b4b9f42fd825a610c097d1d125062b7400283e117e904b60988291052619442d7832d0bba1c4443987bb0fde0bf430889f12892108420e8add13f206441a48345025e04b4136877130b21de2098c5af026214b40088add03224fb44078861256904c609885af10e60bf4a248add2fb24ac49f642fd8fde0cb46b09877158504c62d791d127da2b0c2d791d127da610c56e409f8b5e1c4404f8add1586299c10d82fd10f21fe4b72409f800a16bc098862f17be2dec04f8dbb03164f22317c0050efa243458b4131826235822eec5af0e22177400886831b761d74454928315ba001496d8b7a8bbb22842e5c5af15860014098c1311c5e2d7a251c52d084a128c0b6854c8b5f321c63e93ef194116862f096ba8b1754e40fe44838a7a0cf42e442318e4e08c2237c00515b910de24d87d887fb190c1fe43958a42194a126c24d0c5d0ace16284c8842f5fbc10b4287833a16ba09ac5e70bd21684bf6406b81fa213a008c2b31aba01ac615869f1ac21c8c1ed923d117a1ff414382b300d630ac6b08d5f0b96340c1ed813500222f3209ac2b300d630ac6b08d5d0d3e1c8c1ed923d117e1f9409a8cb480230ae4008428798ea177465a406b9ac201ac6aa805f0916357a035c2871abe017c0358d030b963582035cd5f0e621d6437c85290a8214fc6b086ab0566357439193bf25261c2492c886f1ab635340c3868d00d6) (q (ReplayFast.packedGroup 6 0x6445a642e599f209f667d8ce705ca33748588cc90f064a8c13e42e599f633e42458ce684fb4a4c67b42098d661aec2eb40fd8eb24d8c07e878b01c9054e0a9802c8247048c7f882e51ff1054e194943882771d642d38115854a00b2084c109071a24ac0bc8141022a146c199411582120e34495813b066a0d8408a82270d6a186c4fa41158d8e05e403987590d8227d48658083097e0a8ca1c410f82921962084c1090716045438c86491a8e0cd413e810f221a24ac2f188872199043e084838b041224aa084c631066a054c084810f21ce0ee441484fc82a718c419a815323ea08262ed88872195054e3188153020e13f20a9c04d0902147c30986b50eb2082411b87b902a508260158023041212942e04115866a1d6408a83350e96484213ec27d159d0fb607f885887d7295423583d315450f9e2df87310e3a50b44df43e38e464efa0f9c17f03e501f63728a0100f90efe38c874f0e5e3daa1b7c959087d0db63308af483e700140f9436b8bf642221b3d073224a0dbc8a2433fa11a5302199c5df21950cc638b85c90aae1d3a181c68f09ad010e0218ef285ff0d342ae4235aa122ef20cbc86b06a21c72050c0a1046a2bca050c235154608d417f8391067e29c43ac830314ce21ac574872d0a5e23c447a8755029621c445488b3116a4a0c3bf87812ae2222402495090932125c580870912360cc419980a1032e17c4bab8a290be60e04b41433f86060bdc386823514ce107445787f32a122c04184c21b2dc90bfe17f8303846a2c1a17fc23514ce08d45519509046a2c0411a87092e562ada11ac2ff046a0c0c1848a590d125424558870907ae27ba184c309060608d41b3950916820cfc5de4367aa1208d418183090d120cfc92e8acd06ce122c57143678eb21c5c398893310d6081419d802d054a1c0219fc7270e1227bc8ca83eb07da061c11088ec86130c0c393823505fe2ab453091db0eb21a8c34d86a114aa2bbc564868f304d0c0e54c823506062954184875914ae1a945499509153a1c2499c952711522a5c8c3886b25260cec9d18a9e86130bfc547430385fe2a3c11a8759053e295c344925d0e022a4a11ac2ff156a0c0c17f8ab514ca2bc41848bab117a22fc3a98a55046a2b9c2978c2515a2542457f8aa1067e150c17b433f8fca1c7c581872f0df20c96144974c846b0bfc5328309156a2bc45d588bf10fe4c043ac84a70a8a15f429c873110d62a8437c833b05ee08d457f86852336518c36c86332baa188c19f430985fe2ad418183eb15410c0e347875915e210dc355861915a221ac26d42ff85fe2bc45328303175622ec40492e115410c0e27482ff88960bfc1c88a9907ce23b45498a5714ea21c424588a90432461c22b9293153d0bfe22590b115310bee1928d1685ef2a3417b984f14fd0bde54588bb0ef62a148c59339247e2a0c544950915010ba600182e7838207da072c0e50d52180a153c2a705d242da161d12322660b9c80242838eae0a0a153c919219507fe29281fe83c31c9c0f042738d860a9a132c6ed08cd098e1eb8816840f09bc103425d89420efa12cc68f04b1096e24e9506840b1d642414201809e1e8a0ffc0ff1bcd07861f185ee82f722ac16141658eb21eb20a7c08f0f3d052685e904306de42a20a3c5c50b8e0132008c011173101160ff8044811b4f3404640218dde20f2001c003004219d4023c1f71d7d008601081e1088a43a2010c021000a051c0e7814f313e000cab78047003e1cc4ac580210e320b2c162808701ee583475f86e902ca0d2c32981490b3e0c0c26484bb0e9212320b2c01f113a06142db414f800a00840a380032b164f440e7814f1e823934260414f828e073c82680032b16011c162960d0d2e05d4ab782e3000a03dc0e78341059638e40a783570ca642dc50c816504c642920b2d58b2c1a118c02182a9202e05940bd90e101ea1fb20bdc4a70986115424390d921b6143c872414f839e000cac580470596008425541478042459401081eb0006562c02382cb01ee051a0a4c7192d5a0c240ce866d0b91051e9658dd08287131c471867d06ce0672048c40d13f9011e00180471e6219d202dc4c11e81011e00190cb008e562c01094a309824522023c6ab0006016c7ba958b2c1a1a5c002804701ee23acacf800506724b2c908405b839e432a023d3cb05ee5ab2010c0032b16008400296f107ea000c01081cd2196000c01081cd2c1a07940ef804701ba0bfc7e582f90602562c1548e39215a41340028341216e436487090a508da03d44a8816702ca430c1ab9016808f000c01081cd1d7d00868fd86748007000c023907e8007119401090cb1d7e000c1ab938d023a046c436400380423afc0018465028605240a381e502f6016c04880750902438c9d286ae80b705ec2be80212196051c00181e50292430c0a190e502de119475f8ed9209a010c870820121b616ac47089bf00b6119c1ae85e900ea429426f814f04ca4364b0e882714163e6a100c1e50a0217a20bdc147000607942f3414f882234520a4c021000643a40f28762828f0084874414388ca008406fcebf0286432a032c4f9100623bc27840218006119407c81791c29000e001844508ca0194001955106a205c475f80de800701940108465008e051c872814900063e6a0a4c2731345051e03280471d7e11940a1c58f022b) (ReplayFast.packedGroup 6 0x4f42078cbef008e377c99c88b30efe3704a41805e810b34e46ef9339116a1e0445987bf115247444589301115e1a0438485f7142e286c676836b23b25c5c141840508060214148818d0a6209a41c187730ee21e943e48137040606bcc0f861101e2584a023c5451bbe21c41548a1b008e176ca848dd90356325400283c70222086c0fb8d3921465a9411d41ab808e176c6ef887111661efc45491d10552092caac95a703ee1294280821f08c6061c0e081ab02560a3435587d7053e48dc9078311259a0ebc7b5424b9bbe21c445491d1094a011c2ed8ddf10e222cc3df877f1152474445882a90496178c24d824d0fae0dca126cc4d095a128c1e68d38849737042ed868f0e2e43342f88ec307860e5c2d8821f1b2a061c1d183a9035604ac14686ab0fae1ca424784b90562190421a804f049a3772023c2a9049607dc02390cb078e065c4db424b9bbe21c445987bf0efe22a48e882a9000a12946e085010eb2118c19a85490776061c0fc8d6f0496153638089ce8497569c94b8ed32c96092c46d4549853e1f7425645019bbe21c445491d106e50c566ef88711152474418a83739a724c4c67643159bbe21c439885d9116a1e04002871906e6140418a4373800a1c6419a807906e6150e86581c307711406174800303b643a218ac50106260c540d18c4c8a03101420383c90fba0df40ab86c91139129667693131a720cb63ac832c88c7377c1e483f109491136acf91d50e6e158c226810700b221dc8a9444dab3e041c8ea85630e8e1d2c0828ce90bc607dc35481c503a2208c7b88d968593199433c82db0785039e14f80e683733e440dc8f8681c306c4a16933e816702cc0ed81dd03ae1ce43a1874b0e9203842f182c90b56176c192838b071a223c347844d25761aac6be882d063e59bc23c903c889b1a3ca6f824f263a183479c851e8593038416485e2864b1be4164c5390bb1038639c80e10df2176c19285d881c31aa439c874301c2176c347882c826b126c2ed40e1816613a435481db03ba07141c687490cca39e43678ead0982118c95d84792cde5d9c2ed40b38e721d0c2f485e70166068437c833500f25d342ed40b38bd2179c39c87430e961d242a182c9079e02cc226850101c216ac4df86fb0baa141488640e19d5a0382059c5e909d2179c05980e10cee04d2059c1f705920f3c951837d105e41ec4b3979f0165150e02985da8a4b17642ed853d0a761a5c25985d68a3f1764a9485da8a1f0fdc3eb83fa89f30f0c86644e98a3e0e52179c023004e0bca23bd16122aa152481942cb867a00b2006c5810019064e23a847716ed02ce0c98b88811702cc165808b1ee111f60bc90ca81df11f42e381470c6214842ed8578801b03bc00685a289b71adc36187288993000c99f42359772136c5da8bc3178213245db84e917664a8c5df9293117648fc3bd8bb1267208d2274cbc124ba497c5a095091761136e5e18bc109922edc9db8723177e4a8c8588bb289932f0c5dc848b1781130e8c7874e89771cbcb21976b0df112c62ec821fade2087cb98828d8eb20cd443585db051a542425184b1075622a445a91870f0212ec5eb8ccf30c230d225dd459309e3022258cc331b3e33346c48bd50e5a1392251c5db0d1e54243ac83350d52146c38082a3051221b444b86cf04e65d041c78158851b54249ab84a309620eac45888a9230e18d424a828d1b962f9ca298c4489634d5c6e6828d1b7d128e9ab84a30fba12b49b788bb11861dec3c083ab17da471462544ad9bbe2fbc252d27d1899128ec118495184a217c43088b3075631645fd94531bdd0eae5a08760851b125450990b118863724a298be4843f1d6419a886b2de202842ed81f70bce542484083ab031643341cb828d16de2e645c1821f17390a36251848b0519128e2a78b80872f1a3c356839687575bc43ac833510d6176c347950907562e2c5c68b0f170e2df45a08f4d0e121c9458d874d086e2d921d5d6f101421d6419a886b0bb607dc2f383ab1b82377c5f79471189a1aac14f866319da1b74a16951a87571a3ca848759066a21acb7883dd0756128c5f68dbf0b7a1c948668c4b092e0e84355878b0626020c3318d230dba156c44b44a387560f743ac8b41219a1d841d088a90e02461cb61927f1b0112861ae89b4893301b403883c909821aac18f97c4892f206c3b544898d161ffa194c32914b50196032859c890f24d416e448387ee0f3c864446fade2066c46f41438056008c0a1444795a62c142238ae888db23b41ec8a5488d71bdc39e921088cf3aec1c2446590da48421e7c8471e260f3c51c4115b10204541dd446387921d64336867909820c7c186436b924a3b7a175c2eb06d511568208fdb037242fa1cdc86b0bcd01a63af87610daa1b5c3288069073500e601c8fa8888b4adc22e443f879e41ea161c123058510c63148045181110761aa940d04250ece2648bc686db000c7f2433388e65a0210bc6ab0d9e208c327836c829f1c6450441278e320d2c2e4401ba80e07dc4ba808f033e0464093811f24a2068402c96eb0bb6176438b85770dbe0ac421884cb2bea053c00d878b03420ea402c87012711006e928808f0036068433a83b3271619c407388c9042e4e5a050c5db0142176200ec7370e960072194c0a114bd0bae2fd908505d63f4a0c4c3291a6606245c343298316))))) (q (q (q (ReplayFast.packedGroup 6 0x134adc921080330144147809d00a2006498f92a7116a230c99c945724e22b74580950928ee2b0a00cc0511546006410e81430d0e22a454894572a122a5210ec28f00321a8c340881104f902765838aa10d462042028c14b156e2ad40288aa5043a2a9c04e8aad115248fc24992832526222455992a30431087655a8051154a1a1c11086a10ece22fc45d88350ef6601c9e9841b0c262ac204ecab500a251dc552405180a22ad4a848ab10d02088410e809c84432ad4392872304322acc9518aa724ba2ab210ecaad156a087455887092672549c4548219230e4a4c283421daa12014204ec051156a2a9c350876711761dec99c95091561014655a8aa900a202720d7c8ff11760bd494e91a6829b0fa40a698d906f5050e14783e50d461da2073c339066e131c206841881934de48d49457065101ae03583d907aa3032035cb1907a62cca030c0e727120eea01ac759077a050a00acaa3002a1b1c35582990eb21a441c282ab077a027c01a806b089203241b44015843a2a8c3ac80350e2a018400a406b8eb200d438a831d0d561a4458397e32faa0fc40358675089e0aac04f8633077a085417b870d1d3a1fd4980887f0c1e0054bb78b00806b2c1c5618687035e1e3c01a83bd0fe60bdc4579432835f0c7435587590e0a1a440d782f70e320ef4b78810929961e9c213844e835f1a445838ac30d0e0c7435582990eb21c340d7875d115e1fcc74e82152f520e1410ec63f089d06be583870d047e1d64582839d0e560f24212930e80c30c74582872b0bf20a64583875110f6220c92b877b0fe220040d78af300c2088426981b107e2061c1de92891c120bdc11f870d06560dfc070889906f214bc03e4061960a1d640d7871515a61a74579870500c2220c4008881255221ec92b848f063a1aac39588ed26662b741ea821d2faa02f4275886b088d087611f91e7261e47bc17b41af9106200443d87f1063a2c143958759160e0e741e48035047e479c98796a9077a0bda01ac78f12960ef410a89e105ed005618e86ab160a1cac569869d160e06bc10e97e32faa576415583bd05ee0cac00a837f15861a1c01a421d863a1aac34882990eb208fc8f386212f5218cc10dc385089d00d6386894b042a32441a2401586562c1c38688ed0eb21c143958ad30bf201845798015006a080e56e886b15d106be18e86ab05321d641f88791073a4a244758221047e479c7c483b30c4218cc22741ab911e1b3a0c6cca31a1a342c0c68d0713964ce20c6cd0d1a1606ac633870d007a085474e87ef0fe6461c457818c8357342c0d5842d178a1a2468694a1309d06aeb468d0d15662f14c5288bb0ef621c4685418d8eba192ca8940938672024a070c32b2e4d021639887171455011e5798dd5010a15f407080c3000a1c641a08ddf26ae1cc40d785db0bb254242a280470a72376437c8709267234e445888af115221fc8e88ced06d64764b8b832f266e195c148818d06fa0e046a386330c7e607c6ee81ab043906be061800501e2377c86580851d7e065c18a8bef077a34e4b468dd900be515c45a87811152474407090e50b7216ec3858a17143633b41b597172ee24cdc202818707021fb409bc0ed06d9021607080c3000a0d040788dc10016021486590e50b66080c02f40858186002c6e08005068203c42ec85db0a8a011ca848bef1bb202144bf83bd2199038607080c3000a0d042ec85db0e8e1cdc2a285bf0aa64ddc6e086f9035d03860618005068203c40708dc10016432c09b85450407011c5f7968d077a06be0428dd8826f37046ef93df00bd0386078801f2195030e10180f11bbe37540708dc10bce4f7c76190e900be176c02395090d1e2fbc6ec985f0a2604dc06183430d521bfc89440c39bbe43a409b85130d1e3b0c5c680c300363c9c17686dd0d8a15ac10a982112f5030e6ca85131d863f9c06184e1189a4374355844f0e0a0c7411141379d862e3433a84bd26863f9c3828d9501863132070cddf1baa080c0788731026e35bc2ed947721963afc459877f0f7e471c6ca86a91bfe17cc28980e1013619d432d87b9035e0ff4038812b1e1e1c743cd805e81c31aa42ed8ebf171a3e6c40386910a4e03840d09697074e067c2f2819d0b92047c27d88e081c3000c07087d4826f1cc4078813721d2176438b85d90a7243347618865068e147c36e41378d1e375407885e90876126c28d81370bb2432c75f84d90e021ecc1fe9864826f1cc45c680f1008e1c5c29c8bef0bfa34e40d081372ec20f84433420381e2080c2ec85db1baa16c46ef95091bb2616c2f84203a196007c4db4137971a34e40d08967087d03ee83993ff22f903c66ea81f7000a03c4b468dd90222377c101805f28ae22a48e885d905d204dc1b5841f266e0a5418e86ab25760df418581c903a203ec3a3801f04a503ee39887191a8e03ec31f867304e9080e07881370afa07dc00281111a721c641a08ddf26ae1514b4685bf1bb21c2499c88b1115e22a445a887f23a21e04676836b065e4764b8b9337080a195c0c6837d1a8e18cc31f981f1bba080c0d5c72b284e187c3e8840b0a6d03c60fb8bef01e23704023831481e32fbc078804700bd03c62be80f11bb2377c5f78871115e204c3858453308d04de0788dd903ee5a3400240f183ee00141a08ddf1b8233b407881111a7220ac04241119362) (ReplayFast.packedGroup 6 0x146a2b933916ea507c4388b252d1a2c2a01fc25120dd00c68ea80508037176c34781b12d2e26040c3801b268600c40cf94a700ba0b3404484db2572020c26b86990d4e15ac2bf825721aa048c3ee806b2f722c7a018c5db00364d0c3478717094e06c492881a11302049408c811f0a7a1b7c3ad886b112e098401f901921aa15dc28f82b10e5e115423090ed006206e425f878b04da064c07588e700d61f74964884331664bca00dc5db0d1e06c40d080fd0035027604e80c101b6094445d80d714cd036e04e8a6081af0f745d540cb84a221a42f9847301961f1c385945727de26cc4578517102620fc4f387892d0201040de409d81ae03040fb85d921960f0c1e3809d2e6a0f740238bdf28ae48a4a2640d78182151406b80db07ba51b443096ab125a24a406e80ef916a230c8d340dd87ba51b43bf85f10be611cc3e288010f02100c202816f01ea09a43c3947b0fda2014392977f0dae1c340a6838881b7035c06080470316032c12887c10f8e1e044349721035a17c42f9816d08e603cc49e89410a8a036c2be947b046a0e04bab40db808e062c5f381bb0469035e0608bf301ae036c5d440d781ae07dc29c873101921be424140db937608d2064c0c90785035e5f980c117c25b0c45d877b26722ef4a84947717a1032e43188b50845032637c83c681832c5c587848b161a42c458482350e4e4a8c589869b112102fe002800680bf542402f40bda18615c4826403588de1cc401a40a7802a0fea03bc3d7182d01a69148068809b06c40fb85d921d2176404e81b103ee0cd4b78875900ee029c0008f4f07920e8402685e914aa13fc06d830111be082410983550de5029e0d885e680ef06c40fb85d900ee4cfa04ec1b103ee132487480778002179a028c077064d01360268a6724fa2c1a026c04d14ca27aca2c404da8b622ec3bd947728ae21c41944019805a04fc30e40138d2213e2003c01300a22c1c00386f10e621cbc39a82191542006458192af14aa22ec404931314ca113c04e87050a262b44247950a80771c9c55040138026001c37887210e621cbc537801914aa0a54355831d0e0a123c01d804d23ce5f54bf197db017a073419081e50136144c86e844709ce144204dc31d0d561cd4411404d8d560a543788691013e1cd410d403b94de07dc2f383f721a9004e1e1801314de00ea009c3c900a2001c3978012807702848a440278e1a0322003c05114de02fc0268027000e2a8c54f932b035e09f4b4682f6800f02fc028844b00a20cbc05f804d000e009c00c8a55160a2b4c395803b115247448ec97170ca20a4c148809b129a2bca04dc01914aa02fc0268007004e00ec4588839106a2b4c58288f511e20a5418e86910552014456e809b158654245808047123661040ca85290a6608643ba87770ee216fc3ca87ab103e029c06082d9042a18e47e0981e81831c5c05f804d004e006452a83c1068204e406080b12a520d5c0a085b70e9d03061e0809f11e637dc1a7409b8e2e052c45284af0a2a124410c809b083614e42df82ab11e615da01dd33928ae2c0456e803d2d1a54248f383c10f1d009e537801300a1001e02680bf14de014400380138026112c3e78a66800f013400c8a5514de0c7414a809d0c8e1924363800700b2009c1fb81f71d59009ebed80dd0bc247f473c40078032013404e87490e8e192439f8a55052a0c7415486ab0e0a1c541ce85db07ee21540d897db23ce28d410794cb013e3b5c0138e0d0b920f043dc834100da03a407f826521d242dc7f282190076057c18d80070885027652a8295063a1a4415486ab14de113c88685db013a0e14278897d013d027626f8f411ef23c241fb885504d606c471980ed06361e84065404d8032295431f83af01ae0c742278143028e0ebc00c8a550c7e035c227847b01824c7405f8a6f029601440d782f7013a077c37e80ef020601343298bdd02fa3eea077c719089e144c04f83c506aa0efc44e85b101de4174474805e83bf1c64227847b052a1a443558705070a104c04f845906aa22720a3c3af0032295431f80d7089e144c220931d047e02fc53780511546051c9518ad3008e273424a8add0e2e16fc3a7837d03be194432591d9302a138a0efc32f0ec24ec445786db2f8d051e10c814715a64d843098b010d0261040234147889e0c740a1c4ed221a13cc38285db1ee9035e1d7801914aa4c7411f80c10c7e02fc3558a6f00a2035c5338aa305161a24989972b065e203440587070da21c2438587e10ffa0dd45808add06fa184c30a8393028e16fc290936081af01442258067153102fe00c8a5514de01445838aa10e4e0cbc49f86e110961ff405f931d047e3864c55837d05ee035c74a8a6481af18fc38c874f0b620ebc2208b070e4e027444e82190b0a14bc57840bf95422c1c00c8a5500a22c0c34d88112f920a1453281430782052c00c8a55154201445838b030d365f245328727065e29bc37087fd0e3202fc11f98911c3218cc1be844f0e9e144c2d88abe817f006452a8aa1160e014434d97c914ca0c74408865d0e4e0cbc53786e1246624fc95486ab2fc65ab4bea83f7017a037406b81df03ca2b4427580bf08820a1c10c4143863a1a4435582d923ce5f8c3c797d507ee07944639152813b1a4418e829505b208b438c82ab0d5618fc1d7844f08f60e1408186fd0ca6)) (q (ReplayFast.packedGroup 6 0x27443888a9116622d4941877f0f7e1e0403580a3030e0ea40fc870116ae492c5af40a380060ef40fb83350eb21c6403586a9014602d4333867b10765cec3ea83c906ba3f8c20240b58e32000c0fb806b01461aa405a88dd0a1a1f5436684a0816b179c2cf85f30a265fb2051c49b2d76146cbf680698b3e179a033c06700d20cd43ac818280d3021c0048b53079e00fc5a4406791da021c2ed81f70bb2019c19a85e7219a0ef410f95090292061c1d183ab01d6435445492832aa6614c06140678012021c5a38b4909162d4a004c06700120e44043974307960cbc4b393a880cf021c59a806911d9002604387090daa0e4403382e5170e23b40c4800880cf028c033968d0139028e043870d164e2cac06b808680cf021c1458067167e28948ec4067810e0f4403386d10dae5e9c5104067810e019cb958b34810f2e7459e872707ae021c05e8b970bee028c5bc870f016a2e040768b5d2f2a2e2a076c52b0eb22e741eb87270ea61a3c0a388bf117a21fc426889b120616cc915858708820dc41d78b9b12e21dbc07586330d52146c24d8437221a1c6c28540b581462de40438759167a02d438c833501da051c45d92570e6201e45c58701266603aa076cb5d01462de459e8b9d07ae2f8c5c540a3810e2cf4076832d014503b659e808701ee051c45d9257017a2e5c5c085e7171614bc0768b29066a0524c1180ea82931d6438086ff0512225c88640f7967a03dc051c0a3165103de0438759066a03dc4358b810a5e2e2a07bcb5d167a2e741eb8bf7171503b65ce87270ea625bc45d8146817b03b458a80870eb22cf45ce83d70d1a03dc5948719066a051c46187810c2600f4321822b017a1e2c201837d0292499410383930c5611e42ca8565241e0dba0a4c0ed167a021c3468147007a2c5405e878b0d560a7c4618781173a0f5c202831307fa4d8cbee40bd973a2cf43938b1d298202f413f4147b09e2e7207bcb15173a0f5c393837f11722c740a3823f261e1ff407b41478d560a7c3468b9d263a2e6c34d92c106265f7407e83fc81ef2e741eb8819080503b604382b9016b2ca459e80a3a0fa2e72043cb3d16a22e741eb80a3102a10145ce8b3d0e4e2d44197909f163a0f5c370923307ee0c4c0768b9b0d365f24408809d050a1a44bf192bb047e479c3b782db0c6603dc04390a7221a02d2076cb9d0e4e0cbc84f8b1d07ae1b843fe863f263a1cbc11f81e1261e0df459487190e9e03b474a8b1481db4aec22796191d5a247a05ed31d1f55012620695f50985007600e8759096e0cd40248c55001621ac6088c470da61c9c9db4049803a12dc0a180bd174a1a2419a87190eb2313443888b1106a0124398886b0df201e461e8a55129a30d4ba68c2d085223543494049817a12dc626801d02862e9443888a92506306445a878111661dfc45887e10d1225944b08c451112610453b865d277201242f885f30b6a4b241c08317080d02f625b8335003a1d6405e801d096e03b40a1c97f077a044486640bd84a2122c01f88bb07ae02f4606886b181503b66078b9f139621c205ec70b216214b41f1984f181230549518c0c80ef146c88691b52df9007652a801d1746077c62c83c9000a5bc401a81871896248c621401d982e12dc00e807700163164621872505520f5cc2784971176230418992570efe520c61d80bd030e224c62540bd866a1d64b9d85190cd219c42f988972fd5007625b833500ee310c3ac83c918b2305c392800b309e125c64f88c106260df43bf948318760074803821f017a53040768159022b1cbc31f833081db5304154825704aa008c037955923d626d205ec0ed21d2078c05e40ed83a207241b3401d866a1c643ac921106c20074aa5833f02924c7441481d12b4e087c222851c80ef12dc62c8077066a1c643ac873110d6314c37c80791896176461d81250a7e15040a1814701da04520efd3d1096d073638c841d113906f619d82ca8377438487281b9a1b6003482641af803617620d6d6970471067e1fc8546815f1a5c057408bb06a022a049c53d012501f60d8807c832b1bec13241918a76096a0c7c3c9060d02be01280ae83171cc429a41218ea222f445d889b0ef619343ae40698452064436a80690b9903d62b0812081971c2c3af88b30efe17c42dd85f3116a1e04202840304d203d4065418390d617620b7d50510661f0c32a892e82db124c24a8d5282bf01743eb414d898a019209cc1832fd904ce1eb88bd11861ff43c08e19080208fc189928881db151400281392e62176400181b107924fa40a6852d18262f8c51d8bab13ca063c430877f118616e497a85f30f02144c076840513263f943cc851681db06c40e881c91c8640248399135026603b4420414d99d62fb4625872709c9051e1d19735038a45920a1c005066a150c873413992fe04442c441258a5a2f8c51d8ac110c21c0497a8ad0813b027458a41238cf65f42081c3230e3903ae5b6810301d603045b740eb82061cc407585390df22c8c5988b6d06fe507c45a878108060f5c5b7410396da2d8c0818b6f2a4e2d92081c0eb0eb22db436887090e161c345b48b6116460ae419a8b0910d6190c1788b6f26c20ebc5b5869b23b503ae5a18b6516da2cc452588ec81bb21ac06040dba5462cea06bc2ef11d9030602888a9230e07dc2ec806b25460d8a035c5e921d1) (q (ReplayFast.packedGroup 6 0x9c56f82fd007d00ce01980150916298443888a9230e613c54c4033800e0a6400a87590066017c44587012d8a123c52a86a3248e4e7c45d88c51575017e00a848b159100ce00a89a726de22ec3bd94772672515c55d805f15d9009e0138a99002a1c9c1eb806b00d2001c3ac802714c200d439882f70e1a098c019832b062608fc98e8aef314a16b4995824102422aec5768a550a520964618406b80d2009c00a806b07ae1c9c43888a9230e5e5cc52927f14aa2bbc22b8ac880d7009c54c4069802a0024003802700d201ac04382f680d70184b784069802a00241ee80ef0f02101420181f7000e1d6405097352e3e432c1cf83c710d60132013c015007e094485883d711762a4c94992a3153d00560138077000e005405380a0802b0304013807703ee001c19a87190eb2005403590e900d2245a03bc007004e03040a18a6710e222a494188b10fc21a2434783350eb22bcc05080c315d261044448ad30cba01dc380810d0c8e225c32182890af5030e43585a10fa62b72060cac315e651dc4549283000e009c19a875926364fbc10140a7814e4f4200ac14b03ee001c00a846d00121d64579806b21d2032c06285e710d62b72013c2f70e1a001c01382990182005455183eb06fe035c45788b501861fcc3c0801f1d3a0384200821502560c4c01e97a901b204bc11785da81b31c7409740d7a83e0bda061c37f115e22d43f987811d3a100410a83132d51009e17b8a670e1a009c45787f301862c0401e82152dc9030e45787f30611030617b870d000e0a6457480c301ae2c1406083ae81af001c14c80c315a6005452a82b51545030e00387590e022b0c53b8af281832ba456993610c262c04340952315e502fe8b285db00ca07c425391650182151405f849b0c8a140c27a805920d6425c8b1915f02d2030c8ab856b099a40d42108fb8818745948b1808120d6425c0f880f9259605a42a284a70836567c010903508423ee444f84d102aa484402340bf818215140f881b1094e02fc8b2808120d6425c8b181130186456cae785810f6201f44109035081215ac8ab40c381f24d84ad381fd08b205e438b84150aed03062ec9164817f27cc8b240bd9dc618c204ec09d000d02a61e1921080cb019404e83f680cb027400380a903ee002416f867500ca50b436e409d83ee43a403280a9013a03d40548065285a02f404e80c101861be42ed80d701b219d40fb86dd01421a5c05f87170f5a26b410282b102c201cc4a9820b06ca05aa06bc4bf029a00844d640c3815202f433a81f700ca50b436e8065015250b4060809d0186176c07a843509961b9c15886f701425bc42f2974f1359030e37394d902ee0592060c1f70b12030403240bd83ee002416f8065015250b4a0385db0bb203d405e80a1017e030629c896c817f1c5c34b82b12e9e179205ed40700ca02fc4b680a90bb2019407a85db03ee50b405e40bf8152501c2ec806501ea176c0fb942d0a7202f638b95290db902ae36080fc815307dc76140a3814601741138efa8147135c09885d680cb01940fb83f70101019604e81f700ca087c874406583ee37fc04e87170eb2002442880810d1e019425386751f3a0fec28782e305f209648118d23217223dc9ec806d03f61cd41e388a3218a0aa436e826901520c6a04ec1f70b11022607c810500de176c04481a1038a06fca6f81b107861b2c4a24089800e03fc156406180121d643488089074e0e8c0fb806124a25a5c04e80a3023e04ec2f481af21d1028e004809b0146179a04ec00902b61d0404e809b929e4352044c08924ee02243ac809b0e6e1d044a340898d220a643ac80970112121a04dc1f70156179c86581f700120a643ac96a50bb61764041801b075a02d404d83fa816b1c5c36f85c90c020174313830281570a643ac873101561c04b5285e913e602bc4ae40ab83ee5a942ed90e901471cc414c87590bd2149c445819d290101861d183a7077a1a4414c875901fa19d4030866f01460394b36806f07fa06b4bd440a3863a027cbf183fd06d1021e4dd8a9880c30a643ac888b0e0a0182040c1b503d60022033c7310b7e1ac438b80ab00ce4e9423f8643034d019e39885bf10d61ac438b80ab1cf64adcb23931d243d011e05f81a10782011a028c5d90bb61334ae185e6808f011c00380bf001201442a595511d6e432483c8ea9036e19d47ee4051817e0fda023c0bf03ed004686587d505660b54233400980ce0024051808700a222bc3f980471656004401e82150101011e043800900a222a48c3806701460304c2780b4802300240338011008d00cec5582490ff500260198009010e0f5c01f8067164e521ca0f400980122cb401980c30d1a184ca84842f08361d640438903165e1a1ca3b88b1106a601c05e80eb06760cf409d40c38066021c17293391152461c0618b3521624a4c06d80ea8187021c0338b210e1a02d401940bd810e019c590870d01ba02d65999527166900ce59f808700ce2cac386837f016a2e6499c88af0fe63a74019821500122d4c3ac8087266e0f24b6592bb0cea027a05ac06716560dfc19580870e1a00f4a84821516be0d14ba893788147021c386870b1649019e004806716a6028c45491870012613c59640a3810e002499c945728ee2d345a29509031902762f685e680cf240c3ac8067010e23b40fb90cb077a) (ReplayFast.packedGroup 6 0xc0c05884f8809307a404080d107e900f6002800b0bb204fc2ed802900621bc437b886b043e552c7b481e915aa0fd418280a709f100d612a894904ad00c60058029000a1c642ed8e59006a00c428d86c71a8e178a018c00b0bb200a40028e59006a087c2b581410bb600c45ee903d0b6e02c41e18ea88063002c01480050bb6176401a8e590e32087c7378031112e0d4401e40319cb2351c2f180310d52015c886403d801615ac002813f02821a3c73781b10c921b2432386b3112e16dc31f833701d2021c107805d0096082442980b104225f140f184b5021d00d60058e6f06ae0d34754886c80630e3c2f1402980521a3cace8179243a002c7378005110e17642b5804b207a25ec19b88968053176c005c00b2b3a00d4aa58003005207a40f385e300621a3c086851b09362ce4bf68053114e11e431f8048806300d4001954b005207a400581e70bc61aa400280e306ba0d5c32d803d1dae019c348897f058a0fd475f87b911560e1403895fb02a25f5417182a9008601542278747242e12d4018406786ae0d4435483c31446185c05c80bb0eb204fc08a8025004601c422e88d0806b1cc401480050e32002c75f85ff006a14e42df8141274a21ac0cb835305fe0cdc50886490c8e173c429881d01c6019a01ac7310052001438c8ebf0bfe002c0b883490d5e1ef40018043096a079c0f4874f00ea01b42f086c90d661b1c321863f0b9e026404687b900aa3cdc46582a912fe4d7c11383f51dae0544171803180621fb485b4031906e11a48b94029801250b4264400b8052001401890cb06ae0d441ae8ebf0e32002cbb6803d139e007c435889d01321b1c26a4031801600a40028179243a1c64443858b1a46249c26a849d093e1cd4263855d0ce5002e0058029a85a00240fb84c880170214865800b006a00141ab835d1d7e000c38c803d00fe05c40f3804307ea0ef4b7b86bf028a1cc40148031087a12d43648e211dee1b3471b90eb05424d4ca5e407f800a021486583571d7e002c01a8351022a478c0018085000a050475f90cb0016065c09f815d03ce00d41fa83a106ae019c1ae85e31a9e1b0c2d3400b810a00148658357218642dc134800306ba3afc0d8803500ce032c005954b03ce010c06f84b50bc60fd403f84ef0742170203fd0e510ae43847cd8fe508e6282c017807f0f124b944da907f0f2a114428a80a48197000c0428ebf000a432c1ab80350e3206c444e81970c9218fc0b882550b49019e0f481712a96045c0334035806a0012064c759059102160bc8005243a021406581950e6203341ae80c9029e19e4bd440cd800a05e40ca87310e323cc4469873102f2001438c8f311eca1afc8a481c91a2d032e001808502f2487400281b1019607d4443850881971134aa58179243a0d741ab8ed7110e07f489a850901d23efc839917b22fa4024882802f055e0ccc006879522ee57742cb916e810b05e490e8003000a1c640e881cb01c60d741a8803d010a051406a85e3089a033406592b7110e5fb206ac731003e0352042c00506ae072c38c8029023a03342f08731003e2274466863f01090336002835706a20d740e88179243a1c642f1844d0d52032cad388870a161174afa863f0e9d032e33d8efb135d030e1408ee2818314ec2ec40adaab2569c1f9817900bd029e34b829511d619ac33196ad044e1f8c77d40a18bb21c5c28f409d80da1eb2044c1c30e9602249a5409982e2553c3e688cc810f02b40668098810b3fbc22d847f0e9d01f62ec800280ef0054865406b80ca432c0288eb680d300ac179405faf1e3eea01fc6910d2a0b6a01dcdbb17be090c93e4035ae6223ca019cd111b12330c2258d8a804f1d94218401587361762003c015006600245838af1000e1d640138a65014200d452a83ef007600fc2f4843b25462c0c93588bf09122b04347976d122e043428d87012b1609ccc4e86eb0b3633a40de8896807f00ec00a8b070066002401a8a5507de009c0508af1000e019417d818718262b6a01dc01515e22c1c019803b001100d600a8af100660024583803500772b9c2f38065030e05bc5504035807600fc01a403b802a00ec583403f800e0a7c01380a1002a2bc43ac803300122c1c346878b07ba049456d83e7020613ec2f44035800e0a7c00a8759006a2b4438080151582009c050814b15e200cc0048b072d7a4f9c56d85b1010900d601380a1002a2bc40038033160e137c2f482fb18de2b6a019c007002a2bc400a8b07004e29940198a550d460f6ca2c88bf0fca21f411f8aa10e3e00d2019c0270142005401983352d7e0fc40c38aa12d6a0a7c00a8b070eb20f5c1238a3b024a2b044308adb0fae123c53d819715cd00d698e8b028067009c00a8a6505ee2c1c550823106fe0cacc278a55053e0fc40994027800e00545838033002a2bc414c8759006a0314445870109f62b041d78b030e461a6c013925315ce21ac56d4035802a2bc456886a1006617a4013897f24b22a8417b984f07ae0dfc1958ac7117a1e343f9807d01c100ce00a8af1002a2c1c0138ae7006601840324033802a2c1c01a8aa105ee1c9cc2783d706fe0cac56388bd15b61ff41bb8d16804f0a643ac8015184a2b444458701091e2b049cf896b0d460f7452a96c5001100560138007002a179c04e8061002a07dc01385e7014243a200ac033002a)))) (q (q (ReplayFast.packedGroup 6 0x3c8c02f8e048023009400880290dfa19b40118065000a0084005808502b2484416786dc805300942ed8ebe804b002c01280290bb61f52014c0210022019401280290d22006401b85d70046001400583852c1a348cbee87490c7e09d2014c0250022008403280052de200a41fa81ec806f00840088065000a5bc435585db00710096010801100ca0014b7880190e02009435587450051009601180210022019400296f10d22006400585d7093e1274263802521961f540428fba804b004400c800b0cc61b72011c0110042019400296f10045004601080252de20044011c31d0045004600c800b002217642ed8049006e1c0425c95c30bc500de0248025006e00442ed85d900425bc438c801900161c14445802907ea55bc2f184cd0b264d32024c025006e00442ed80212de21c64005866d0dfa02140ac9211059e010431f802904ea0e64bf14041913a44342f14011804a00dc01096f1002200e475f87048073130401c403d8e321bf41a58209111622742f140118042002c3ea90cb059e5bc433b866f0022348c3a4863f04ea3eec706833900ba1ee44a5849900730fd4869403780420094b78800b07ee0f3c712805121a500960108019000a011c01283fb077603142f44025808e1d640108691003200142f3800900161aac2f4803d0ade10dc0ba87d50e3a113c3dc82710e7e0272011c0212ac200a4260808b2191008600580210046009400283c3006e00e42ec8025004200647b881d10046002c7224039804a001401083c300323dc40e880230016087c722402580ca002401180210032002c1e383c31ee21d6419a81f7009a1f5443580410bb5008e01c802100323dc4ba783c30eb22234046810107fa01bc03883c7066a0194004800b009a21ac02080b9004a008c21c8237076a1d2c0ac4041a81e143a01cd58b0042006400581b1000a00e4024804101fe5e3c1e18f712ab2562419a96bf03a21c0c4a240418082012600280210016040495e83352d7e019a020c039000a06c4ac580210016012417183c3066a014c00f87310186010438185a5000243a2020c039216e562c010800500a604dc00f857d00323dc41aa80750e92437c85290eb04ce002c0d88fe521d201040f18471202e413413087e880a7008400c80051ee200e4ac5800b00ae0d5403581e900ea438402a87490e96178c69190eb04c21aa4029813908ea42842388eed17f21af4a5e4075911e185a035c00500420f0c3ac80191ee200e438c8a6b21d1015e002802100920f0c19a80191ee20b8c01c800b0362562c0ac94c10b4a078c8744049800a00841e19731003900e6010800509620f0a010c0390042002c75b90cb00321d2c2ec85db014214e4ba685e32199008600580391d6e562c8658e2b00320084a15921106be1bf40248273042e0fd426090c88093190c11e40398042002caac803901fe534496589768073556400c80212856002c187807f0d5600c49088a730dfa1a3432185d72e5a54bcb348dda80634b349658749020e176c34786ce80430014005802103ee3ada010c04700320ee419e94eb000a0edc4e1815f2e9e1d64004958b29360234a8b8ec48033002c33c86710032008401890cb1d6e015c44693cd19d20ff4037874900d629cc002403180420f1c010801900160f0c1518335009200c401bc4b10fa900c633886790cd222343d98ce88043006433d86710cf224e43828021058a00a600583f509823892010c67b0ce224e402380190cf2002c8658eb7057e05ec1228080803319ec3388679001600dc03280052ab200a449c829705361c146c883f509824c7401880752292176c2ec8525010e0064215819108ca05ecae197671e560082018c037005219ec03286790e0a19c449c84c107ea001400582c505a20af4043815900622122014c03700ca5564ad380050ce219a40058039078600a415182a5053e0cd472180490d9e041cb3489c90ca653ec0f8812902b2054c03e40498e92190c4ea4039806e012401c407f80160fd44cc403980160e1a01bc6710cd2002c0fb9559000a073c0e88037009200e41e1830f01c63664260807f259a54bc4c1407f8e321c4c488863f035629ca01cc0370092002c0fb81d1039e556414f801d041a390c32f82eb033e35ac75081a91f4500de00581f703a2073c0e581b12ab219ec3388679055224e43828d91098201fc16282d1057a5bd46b58d1307be0c6c3f587e70f524b94043803912623f147ea8feb006e3fea043d2cb0e92041c411407f801619ec33889390cf21c1426081f703a20014071807500fe021644780818e92208a03fc6790cf619c4005817b1b3101d696682ba80cf280c193404981fe4f32018c339053619c433c86690bb6176407380a32cd20082014c3a107ea0a541e1400b801600a4032803107ee0fec3ac829f007b17a438085da806300a4018942d007a002441780650de21cc439a85eb0d5213dc282882319d23dc42a5403d8052002c018803d001250b473786f9079e3ab40a7854a807b00c4014942d001220bc00580651cb2011c3ac89ad0dee046c2c1938d00da5cb4ae5827b074a0822018c1f7005300a40028031069a0d5c0058719007a012475485c880931bec2ad835a8063001400585d90ab600f437c856b0282176c01480311cb21c643a786470b6e1acc363863f0aa20124aa586b126be) (q (ReplayFast.packedGroup 6 0xfd426080130bb64592006c009002a000c02387190dbe06940478013012e258c4fb838b29be093c98e83f5098200840d8800b0c5a0c0c30690510bb218042bf834b2c1e393c835900522b600348a8401580061d6c3ef4013808e002401080130006071405990ca8027008400181db03ba002402383c32576130400980b31e81004e00487390042000c0ee81db07864aec2608691008e00241aa834b29be12a40e287190dbe27dc09384b321a6176c031803f0bb2180444240098012004c4bc8047003602a2009c00900524c740108019004a000c005960f008e009c01181db006e16dc00a8bdd2e5a004c0ac92110d9e0f0c16097e309e2242201bc00303b6126486a40238042002400c8025004e00a4001800b2c1e06c40238719031e0b4c01b86bb0e6a008a01bc003001600840048019004a583c014818f004e07bc02387192e5a484486980410bb5009e014800303b207740134029808e00a4324826f2e5a0562014c0471ed618fc1df402787ea1aacbea84f8804b002c023871900061cc46a386bb0c7e16dc13a86b30d92126401283f503aa07640ee81230539009602387191a8e1b1c364863f04ea002c2db8003004a047c0e997110215009602387191a8e1b1c364800b0b6e18fc001802503b6034c0c540258e6206c402387190006042c16989f680330024010800b000627fc414929705ce556490e801903f9008e359882c803306c4023801924225cb431f8275093236e200cc3c31c1a4aec36584c11b710026010800300320f0c00f80092cd254bcad394d10112398c6ed8f248013008400c80030012008400c801f00460094001800b2c1e0f0c25485d910b658442e283af0632009c80381d90d5615a404f40278016011cc3890d5098e12641ff8158804b216c2f14023804200641e1800321d207740ed90d325761302010c1f70001006602380030362006486589ff10520b9cb34952f2ab2363c260870311ad006602392110bb2176c2df855f0dfa011c235871900061a3c2e889f710b613742f196692199002e0238073071a002c1e1801914e64844321972d0302171c2ec90ca8033011c0a085d900160f0c23e400b80161b24348800b008e0e34001801917ba5cb435b85c30037056416392108033002c0c085c7063a1304ab085d921a5002e3488047071a1c64001800b0c7e1a9c397874f0302171c2ec8ebf1059002e00c85c70bb2002c874800b000200640398047071a05f47b585c7000607740ed85d9031e434a00cc00b000206c4023838d00e6000c00c81dd03b6075c95d8359098209542ec88d68033002c0008073000600640e981d50e26130486a40198d22011c1c6806d00060d640c28119002a176475f87de802b000435586a91c01002e023838d00e6000c4ff882902f24a5c17381f71ed6011c1c681b1031e36e2004d4c71f75000600081a10005000600180610016000400580031302002400a809b24ea43a486683a70305005600580031302002404780ab21d25a5c92885db0bb206f400d87370169000600a90cb00020f1a00ac003130200542ed83b113b10046104874e8017002c6f880028017000c1d683a3130201da000c0030012179cb4b800111be023c659400380421a44005801103ee001438c8025004e1764001849d085614eca0986088007008400881f7000a044400183f5004200440fb80050222000c26080270bb2006401180250e0200440fb80052b4e00a401c8037098e116ca9584588053009c2ec8025002207dc010855f0052582c0e781c7017d00a600881f7000a008400195590d2200640118027004a12e42eb86a704aa5ab42ec8559099a002c01481cb120100de0128021002207dc00281110032002c01c84c7006e01a411380ad1c1a4b343624039804a00440fb80210d22127cb059413039e071c9a580be806f009c2ec8025002207dc00295592b4e002c016820108662724a97934b1bb607fa014c4c70259009e01b8019004600943808021002207dc00281b12ab2569c00186910016009c16e806901fe0fccab7824f259605cc31b9138804f008c0128021015e00dc00c8701002207dc00281112ab2569c001800b00721c0c706802901fe0fccab7805f02e60ce4263805d0b820fd42608091004d00e61aa978f0d8900de00881f7000a0084aac800300164b3438196ad2a5e009438c81112b4e008c34880190d6e02bc36486cd0bae18f4a14849d20aa4af430e40258bb60094014c021002207dc00281110006002c1fa84c110910096010801103ee001408895592b4e000c01186910032002c1f983ed2c1a05cc33783f503e2038c01e805e8007008c01087050022002c0fb95a72ab200140888003093e1274263802507e602b40bf9210804b00440fb80050046008400186ab00320c74014869100160b6c012822703fa23ac0b980930bb23912001c01103ee001400c86ab00420c74ad380230e0a1a4400583ed2f4a0b6c1aa82332bf600949a581fd076a058c0b985d51f5e002c44a8021063a0b8c15480030bea40dc26782d7008609a4291402580421a4418e801905b60044011870501f2041cbee89e31a45008e01180250cda00440108019063a07dc014c1cf03a20c32012c759008e1bf433680110042002c011831d010e484402f8e131cae06a474b40238dfa1d64008800b09820fd47238e870352) (ReplayFast.packedGroup 5 0x1b0c36685d721d243ac7cd920903b6075c2f18193005e097c71b8fe5096a137cb0a879d0f1209b48614017801612aa00ac0090006002c86583a90eb21532009c7370e6a1ce4398872f0dea004400580090042000c3ac85d90bb6004c1d487010bc6005401584611e3e00243ac870101061a3c38c800b0d6e175c15884b92a960504246831f302d005600480030eb20ea438085e30d1e06640cd815f00ba106400e82572b9222dc22f95c10585004e347800904f2551487381092a0610ac13b8ce88023002c004802100060e8c0ee90cc801b002c01680c12195002e0018829001600240018011001a041c35a929705ce07dcaac92cb246e001438182c30039004696686b700060024364952f020a002c0fb80050222070419a892b00ce280c1d483bf062100360058009000600340fb8005038a07040d1801d066a05643fb82c2801b002c00487590006061c0f9817f0e921d2c38c833527a253d46918d7d19d2592c87383552c7e07dc0e2801d001a59dc2ec80130c5200d41d792152c4619fc00880f1007605b423b80172da900468b288d92f650036001800903e64f44b2583350e321d2c3ac800d10da00c42ed855909b900360058575002615cc2088a5c8017000c94b8003023205e40a2800927e60cd43ac886b03ee0704ad39559243a221c0d18509003a0b0c12a863f0975002600480031e72000c0048119034a025c04a800d0b820024001800d0016011c37886c70d9a00447989605017a176a008c35d01910036001800902320694047809700420034009801112c6077407183c311e6016c2934011802a000c0048119034a025c00680130016051401080470e32004437886fb003216fc9d28d47090a3b2200cc5e300b1004600a8003001204640d28097001a023c04a807b0016051401081b1008e1c6400c960f0bc63efc8a2917b20e6402401780f302ce004439782b70b2245dc01980c701f61e7439d8c8522fd004602387190006002408c800b028a069404b8095002a00640068011104a07d200cc7310b7e004200ac003001204640d28097001a004c047800b028a0084af68e8f01c6258c798886b03e9004e34784d8801b000ca6f80090232002c0a280470bb61a3c0254009801a0024009805880130054004804709d2223c0128018802b0024006874b0df6004c0508f74801b002402387190006003400d801513ee008a00ac6ab0d1e0052011c5db0012003401180470e32000c00d86df0d56002c8658829243a07f406781a4804b02dc27e8023808e0f0c1aa809e801b002402384c107ea0034274888f016e176c869400d801a006e39c8008801b0064347800c8033))) (q (ReplayFast.packedGroup 4 0x1b0c35b80090df2000c0cc83350e32002c45b8417003209742e385c50e9605647a88db68033000c00486f9116e018c1d4871900161d643a790e9071a0d542ed8db71a9e5d343f140178012008400580150d9a1b2400180130022066c19a8719064a237c0d9889d003e0d5487290e11a9e61747f290e90362002419a871900161d6400181d70b3e06e200ac0130022002c0048015064a239400a8009066a00440098719036600840058079064a43a400480030336237c19a87190eb2076c2cf8157075e073200ac0130022002c004802100061c6400a81db0bc6055c00e8017221a176cb5b80e3054e097475840178d5200240ab83350e321d6436386470c7e5ef49b48629026a142a00ac011001604f401080130022002c00a8019002e1a9c367868f1bfd00660058588802f002400880210016004c00a8ce921ce348c37c800303360cd438c804f002e1d3c874841d0fae176a00bc00900261be400580110aa60b8200ac0090df2000c0cc871900161b0435a8109116e018c20b8015002e09742e3874b044a26e46db40178012042438c80030e9e57b444783b4802b0024001810907521be40cd87190eb215542248481081e0e543a7401380221ce400980170016002401080030e621ce439b8013002a5adc86583a90e6a1cbc0d887590d6e) (q (ReplayFast.packedGroup 2 0xc00280008007002c0048003001a0ef4030897f2199003600580090042000c0cc819b03620cd438c87590022004c37c80150d6e1b0c36486cd002e00341d488b70032076c0eb85e309f6137c38083af0bb6006c12e874b140643ac7b590db215a0114007401b801606ec7f2400d8012551400640198d92) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35263 : (runProg 6 (evenMask 217) (s35263,get4 s35263 0) p35263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h78 h91 h96 h109 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have good : Claims4 f s35263 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R (R Z6998 u30 30) u47 47),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),Z4602,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5201 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5986,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3791,(R (R Z7304 u16 16) u47 47),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R Z4787 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5372 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6246,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4092 u109 109),(R Z7548 u46 46),(R u68 Z372 68)⟩,⟨Z1172,(R (R Z4893 u78 78) u127 127),Z1172,Z1172⟩,⟨Z2021,(R (R (R Z5508 u91 91) u126 126) u127 127),Z2021,Z2021⟩,⟨(R u121 Z2943 121),Z6466,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4314 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1399 32),(R Z5027 u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2198,(R Z5717 u109 109),Z2198,Z2198⟩,⟨Z3339,Z6719,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R Z7091 u46 46),(R u65 Z28 65)⟩,⟨Z890,(R (R Z4670 u112 112) u127 127),Z890,Z890⟩,⟨Z1724,(R Z5227 u109 109),Z1724,Z1724⟩,⟨Z2635,Z6050,Z2635,Z2635⟩⟩,⟨⟨Z249,Z3854,(R Z7399 u16 16),Z249⟩,⟨(R u117 Z1065 117),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R (R Z5417 u126 126) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z6300 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4150,(R Z7601 u46 46),(R u65 Z427 65)⟩,⟨(R u120 Z1218 120),(R Z4937 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2066 120),Z5546,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2999,(R Z6534 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4374,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1475,(R Z5066 u112 112),Z1475,Z1475⟩,⟨Z2233,(R Z5753 u109 109),Z2233,Z2233⟩,⟨Z3388,Z6798,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,(R Z7191 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z4733 u78 78),Z935,Z935⟩,⟨Z1765,(R Z5278 u112 112),Z1765,Z1765⟩,⟨(R u124 Z2701 124),Z6122,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z291,Z3885,(R Z7439 u16 16),Z291⟩,⟨Z1107,(R (R Z4847 u78 78) u126 126),Z1107,Z1107⟩,⟨Z1962,(R Z5454 u91 91),Z1962,Z1962⟩,⟨(R u128 (R u120 Z2899 120) 128),(R (R Z6338 u16 16) u47 47),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z482,(R Z4187 u127 127),(R Z7708 u46 46),Z482⟩,⟨Z1288,Z4967,Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z5571 u112 112) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6588 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z733,(R Z4416 u126 126),Z733,Z733⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5100 u91 91) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2276 124),(R (R Z5795 u109 109) u127 127),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3458,Z6888,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R Z7244 u46 46),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R (R Z4760 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R (R Z5320 u91 91) u112 112),Z1817,Z1817⟩,⟨(R u117 Z2737 117),Z6182,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z329,(R Z4016 u78 78),(R (R Z7475 u16 16) u46 46),Z329⟩,⟨Z1128,(R (R Z4869 u78 78) u112 112),Z1128,Z1128⟩,⟨Z1984,(R (R Z5479 u91 91) u126 126),Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z6402,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4249 u127 127),(R Z7787 u46 46),(R Z545 u91 91)⟩,⟨Z1336,Z5002,Z1336,Z1336⟩,⟨Z2174,(R Z5671 u127 127),Z2174,Z2174⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6654,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z749,(R Z4546 u126 126),Z749,Z749⟩,⟨Z1565,(R Z5158 u112 112),Z1565,Z1565⟩,⟨Z2445,(R Z5838 u112 112),Z2445,Z2445⟩,⟨Z3531,(R Z6939 u16 16),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R (R Z7031 u46 46) u47 47),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4618 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5211 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2575,Z6002,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z206 65),Z3795,Z7334,(R u65 Z206 65)⟩,⟨(R u53 Z1030 53),(R Z4793 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1863 68),(R Z5382 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),Z6262,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4114 u126 126),Z7567,(R u68 Z379 68)⟩,⟨Z1177,Z4910,Z1177,Z1177⟩,⟨Z2025,Z5527,Z2025,Z2025⟩,⟨(R u57 Z2951 57),(R Z6480 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,(R Z4330 u91 91),Z602,Z602⟩,⟨(R Z1418 u60 60),(R Z5031 u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2216,(R Z5723 u126 126),Z2216,Z2216⟩,⟨Z3353,Z6734,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7114 u46 46),(R u65 Z32 65)⟩,⟨Z897,(R Z4686 u126 126),Z897,Z897⟩,⟨Z1738,(R Z5234 u127 127),Z1738,Z1738⟩,⟨Z2658,Z6068,Z2658,Z2658⟩⟩,⟨⟨Z254,Z3873,(R (R Z7413 u16 16) u30 30),Z254⟩,⟨Z1076,(R Z4816 u78 78),Z1076,Z1076⟩,⟨Z1931,(R (R Z5423 u91 91) u109 109),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6312 u16 16) u30 30),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z436,(R Z4157 u109 109),Z7641,Z436⟩,⟨Z1235,(R Z4950 u126 126),Z1235,Z1235⟩,⟨Z2083,(R Z5552 u112 112),Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z6546 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,Z4380,Z657,Z657⟩,⟨Z1481,(R Z5081 u112 112),Z1481,Z1481⟩,⟨Z2238,(R Z5763 u109 109),Z2238,Z2238⟩,⟨Z3415,Z6820,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3712,(R Z7196 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z944,(R Z4741 u78 78),Z944,Z944⟩,⟨Z1787,(R Z5287 u109 109),Z1787,Z1787⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6138,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z304,(R Z3971 u127 127),(R (R Z7444 u16 16) u30 30),Z304⟩,⟨Z1114,(R (R Z4851 u78 78) u109 109),Z1114,Z1114⟩,⟨Z1966,(R Z5458 u91 91),Z1966,Z1966⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6350,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R Z492 u78 78),Z4198,(R (R Z7737 u30 30) u46 46),(R Z492 u78 78)⟩,⟨(R Z1313 u30 30),(R Z4971 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2151,(R Z5580 u127 127),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6602,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z737,Z4490,Z737,Z737⟩,⟨Z1553,(R Z5108 u112 112),Z1553,Z1553⟩,⟨(R Z2290 u112 112),(R Z5805 u126 126),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3488,Z6910,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3759,(R Z7261 u46 46),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z4768 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5331,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z6198,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),(R (R (R Z7483 u16 16) u46 46) u47 47),Z334⟩,⟨Z1137,(R (R Z4875 u78 78) u127 127),Z1137,Z1137⟩,⟨(R Z2002 u47 47),(R (R Z5483 u91 91) u109 109),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2931 121),Z6416,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4254 u91 91),Z7806,(R u4 Z555 4)⟩,⟨Z1340,Z5006,Z1340,Z1340⟩,⟨Z2178,(R Z5681 u109 109),Z2178,Z2178⟩,⟨(R Z3233 u64 64),Z6666,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z753,(R Z4552 u127 127),Z753,Z753⟩,⟨Z1570,(R (R Z5165 u109 109) u112 112),Z1570,Z1570⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R Z5846 u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3546,(R Z6944 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R (R Z7072 u16 16) u30 30),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4632 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5215 u91 91) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6018 u47 47),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R (R Z7358 u30 30) u46 46),(R u65 Z213 65)⟩,⟨(R u53 Z1041 53),(R (R Z4801 u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R Z5391 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6278 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4122,Z7576,(R u1 Z392 1)⟩,⟨Z1181,(R Z4914 u112 112),Z1181,Z1181⟩,⟨Z2029,Z5533,Z2029,Z2029⟩,⟨(R u57 Z2955 57),(R Z6494 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z609,(R (R Z4340 u91 91) u109 109),Z609,Z609⟩,⟨Z1447,(R Z5037 u112 112),Z1447,Z1447⟩,⟨Z2221,(R Z5727 u109 109),Z2221,Z2221⟩,⟨Z3372,(R Z6761 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R (R Z7134 u30 30) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z905,(R Z4702 u126 126),Z905,Z905⟩,⟨Z1749,Z5263,Z1749,Z1749⟩,⟨Z2665,(R Z6086 u46 46),Z2665,Z2665⟩⟩,⟨⟨Z270,Z3877,(R Z7423 u16 16),Z270⟩,⟨(R Z1097 u30 30),(R Z4820 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1949 u46 46),(R (R Z5430 u91 91) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2848 117),(R Z6320 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z459,Z4166,(R Z7656 u46 46),Z459⟩,⟨(R u57 Z1250 57),(R Z4955 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),(R (R Z5559 u109 109) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6556 u30 30) u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z705,(R Z4390 u109 109),Z705,Z705⟩,⟨Z1490,(R Z5090 u91 91),Z1490,Z1490⟩,⟨Z2242,(R Z5769 u112 112),Z2242,Z2242⟩,⟨Z3424,(R Z6839 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R Z7200 u16 16),(R u4 Z144 4)⟩,⟨Z966,(R (R Z4749 u78 78) u126 126),Z966,Z966⟩,⟨Z1796,(R Z5293 u112 112),Z1796,Z1796⟩,⟨(R u53 Z2725 53),(R Z6153 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z315,(R Z3986 u78 78),(R Z7455 u16 16),Z315⟩,⟨Z1120,(R (R Z4857 u78 78) u126 126),Z1120,Z1120⟩,⟨Z1970,(R (R Z5465 u91 91) u109 109),Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z6366,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z515,Z4218,(R (R Z7760 u30 30) u47 47),Z515⟩,⟨Z1320,(R Z4977 u126 126),Z1320,Z1320⟩,⟨(R Z2161 u46 46),(R Z5656 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6618 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z741,(R Z4510 u127 127),Z741,Z741⟩,⟨(R u32 Z1557 32),(R Z5131 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2320 u46 46),(R (R Z5818 u109 109) u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3496,Z6919,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R Z7280 u47 47),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R Z4775 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5338 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z6210,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4045 u78 78) u127 127),Z7492,(R u4 Z346 4)⟩,⟨Z1157,(R (R (R Z4881 u78 78) u109 109) u126 126),Z1157,Z1157⟩,⟨Z2007,(R (R Z5489 u91 91) u112 112),Z2007,Z2007⟩,⟨(R u121 Z2935 121),(R Z6434 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4282 u109 109),Z7818,(R u68 Z574 68)⟩,⟨Z1355,(R Z5013 u109 109),Z1355,Z1355⟩,⟨Z2183,(R Z5688 u112 112),Z2183,Z2183⟩,⟨Z3317,Z6682,Z3317,Z3317⟩⟩,⟨⟨Z757,Z4566,Z757,Z757⟩,⟨Z1593,(R (R Z5176 u112 112) u126 126),Z1593,Z1593⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R Z5868 u126 126) u127 127),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3564,(R Z6968 u47 47),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z7079 u16 16) u47 47),(R u65 Z23 65)⟩,⟨Z879,(R (R Z4646 u109 109) u127 127),Z879,Z879⟩,⟨Z1706,(R (R Z5221 u91 91) u127 127),Z1706,Z1706⟩,⟨Z2611,Z6034,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3835,(R Z7373 u46 46),Z225⟩,⟨(R u117 Z1058 117),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R (R Z5401 u112 112) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6286,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),Z4142,Z7586,(R u65 Z418 65)⟩,⟨(R u32 Z1196 32),Z4928,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2055 u56 56),(R Z5540 u126 126),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6510,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z637,(R (R Z4362 u91 91) u126 126),Z637,Z637⟩,⟨(R Z1471 u30 30),(R Z5046 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2225,(R Z5733 u112 112),Z2225,Z2225⟩,⟨Z3382,(R Z6787 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R Z7163 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z914,(R (R Z4729 u126 126) u127 127),Z914,Z914⟩,⟨Z1761,(R Z5270 u112 112),Z1761,Z1761⟩,⟨(R (R Z2692 u56 56) u60 60),Z6106,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R Z279 u78 78),Z3881,(R (R Z7431 u16 16) u47 47),(R Z279 u78 78)⟩,⟨(R Z1102 u30 30),(R Z4839 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1955,(R (R Z5446 u91 91) u109 109),Z1955,Z1955⟩,⟨(R u120 Z2895 120),(R Z6330 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z465,(R Z4182 u126 126),(R (R Z7693 u30 30) u46 46),Z465⟩,⟨(R u121 Z1271 121),(R Z4960 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),(R (R Z5565 u109 109) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6570,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z722,Z4400,Z722,Z722⟩,⟨Z1498,(R (R Z5094 u91 91) u109 109),Z1498,Z1498⟩,⟨Z2253,(R Z5782 u127 127),Z2253,Z2253⟩,⟨Z3446,(R Z6853 u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R Z7223 u46 46),(R u4 Z158 4)⟩,⟨Z970,(R Z4754 u78 78),Z970,Z970⟩,⟨Z1813,(R (R Z5312 u126 126) u127 127),Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z6162,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z322,(R Z3996 u78 78),(R (R Z7464 u16 16) u46 46),Z322⟩,⟨Z1124,(R (R Z4861 u78 78) u112 112),Z1124,Z1124⟩,⟨Z1974,(R (R Z5473 u91 91) u109 109),Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z6382,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4234,(R Z7778 u46 46),(R Z540 u91 91)⟩,⟨Z1328,(R Z4995 u112 112),Z1328,Z1328⟩,⟨Z2167,(R Z5665 u112 112),Z2167,Z2167⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z745,Z4520,Z745,Z745⟩,⟨(R u32 Z1561 32),(R Z5149 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),(R (R Z5827 u109 109) u127 127),(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3503,(R Z6934 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3783,(R (R Z7297 u16 16) u30 30),(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4779 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),(R Z5356 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z6226,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4052,Z7514,(R u68 Z365 68)⟩,⟨Z1163,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1163,Z1163⟩,⟨Z2013,(R (R Z5497 u91 91) u126 126),Z2013,Z2013⟩,⟨(R u121 Z2939 121),Z6450,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4306 u126 126),Z7835,(R u68 Z583 68)⟩,⟨Z1365,(R Z5019 u126 126),Z1365,Z1365⟩,⟨Z2187,(R Z5709 u109 109),Z2187,Z2187⟩,⟨Z3327,(R Z6696 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4587 u127 127),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5186 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5966,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,(R Z6979 u47 47),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R Z7005 u46 46),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4604,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5207 u127 127),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5990 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3792,(R Z7305 u16 16),(R u1 Z186 1)⟩,⟨Z1018,(R Z4789 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1859 68),(R Z5374 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6250,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4096 u112 112),(R Z7557 u46 46),(R u68 Z373 68)⟩,⟨Z1174,(R (R Z4896 u78 78) u126 126),Z1174,Z1174⟩,⟨Z2022,Z5522,Z2022,Z2022⟩,⟨(R u121 Z2944 121),Z6470,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1400 32),(R Z5028 u127 127),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2199,(R Z5718 u112 112),Z2199,Z2199⟩,⟨Z3341,Z6722,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7095,(R u65 Z29 65)⟩,⟨Z891,(R (R Z4671 u112 112) u127 127),Z891,Z891⟩,⟨Z1726,(R Z5228 u112 112),Z1726,Z1726⟩,⟨Z2639,Z6054,Z2639,Z2639⟩⟩,⟨⟨Z250,Z3861,(R (R Z7401 u16 16) u30 30),Z250⟩,⟨(R u117 Z1067 117),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),(R Z5419 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),(R Z6302 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4152,(R Z7602 u47 47),(R u65 Z428 65)⟩,⟨(R u120 Z1221 120),Z4941,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2068 120),(R Z5549 u126 126),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3010 57),(R Z6536 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4376,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1476,(R Z5071 u126 126),Z1476,Z1476⟩,⟨Z2234,(R Z5754 u112 112),Z2234,Z2234⟩,⟨Z3390,Z6806,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3706,(R (R Z7192 u16 16) u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4735 u78 78),Z938,Z938⟩,⟨Z1770,(R Z5283 u126 126),Z1770,Z1770⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6130 u30 30),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨Z301,Z3886,(R (R Z7440 u16 16) u46 46),Z301⟩,⟨Z1108,(R (R Z4848 u78 78) u127 127),Z1108,Z1108⟩,⟨Z1963,(R Z5455 u91 91),Z1963,Z1963⟩,⟨(R u128 (R u120 Z2900 120) 128),(R (R Z6340 u16 16) u47 47),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4188 u127 127),(R Z7723 u46 46),(R Z487 u78 78)⟩,⟨Z1302,Z4968,Z1302,Z1302⟩,⟨(R Z2131 u109 109),Z5572,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6590 u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z734,(R Z4418 u127 127),Z734,Z734⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5101 u91 91) u127 127),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2278 124),(R Z5797 u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3462,Z6889,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R Z7248 u30 30),(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R (R Z4761 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R (R Z5325 u91 91) u126 126),Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6186,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z330,(R (R Z4020 u78 78) u109 109),(R Z7477 u16 16),Z330⟩,⟨Z1129,(R Z4870 u78 78),Z1129,Z1129⟩,⟨(R Z1998 u47 47),(R (R Z5480 u91 91) u127 127),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),Z6406,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4250 u127 127),(R Z7788 u47 47),Z546⟩,⟨Z1337,Z5003,Z1337,Z1337⟩,⟨Z2175,(R Z5673 u112 112),Z2175,Z2175⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6658 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z750,(R Z4548 u126 126),Z750,Z750⟩,⟨Z1566,Z5159,Z1566,Z1566⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R Z5841 u112 112) u126 126),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3538,(R Z6940 u16 16),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7038 u16 16),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4620 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),(R Z5212 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6006,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3799,(R Z7339 u46 46),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),(R (R Z4797 u78 78) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5388 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z6266,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,(R Z4116 u126 126),(R Z7568 u30 30),Z384⟩,⟨Z1178,Z4911,Z1178,Z1178⟩,⟨Z2026,(R Z5530 u126 126),Z2026,Z2026⟩,⟨(R u57 Z2952 57),(R Z6482 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z603,(R Z4332 u91 91),Z603,Z603⟩,⟨(R u124 Z1435 124),(R (R Z5034 u109 109) u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2217,(R Z5724 u127 127),Z2217,Z2217⟩,⟨Z3355,Z6740,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7124 u46 46),(R u65 Z33 65)⟩,⟨Z899,(R Z4690 u127 127),Z899,Z899⟩,⟨Z1743,Z5248,Z1743,Z1743⟩,⟨Z2659,Z6070,Z2659,Z2659⟩⟩,⟨⟨Z257,Z3874,(R Z7414 u16 16),Z257⟩,⟨Z1077,(R Z4817 u78 78),Z1077,Z1077⟩,⟨Z1937,(R (R Z5424 u91 91) u112 112),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6314 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z440,(R Z4158 u109 109),(R Z7643 u30 30),Z440⟩,⟨(R u57 Z1239 57),(R Z4951 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5554,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3014 57),(R Z6550 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4382,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1484,Z5082,Z1484,Z1484⟩,⟨Z2239,(R (R Z5766 u109 109) u126 126),Z2239,Z2239⟩,⟨Z3417,(R Z6825 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3713,(R Z7197 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R (R Z4744 u78 78) u112 112),Z950,Z950⟩,⟨Z1788,(R (R Z5290 u109 109) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6142,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,(R Z3976 u78 78),(R (R (R Z7449 u16 16) u30 30) u46 46),Z306⟩,⟨Z1116,(R (R Z4852 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1967,(R Z5459 u91 91),Z1967,Z1967⟩,⟨(R u120 Z2904 120),Z6354,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z493,Z4206,(R (R Z7744 u30 30) u46 46),Z493⟩,⟨Z1315,(R Z4972 u112 112),Z1315,Z1315⟩,⟨Z2156,(R (R Z5586 u126 126) u127 127),Z2156,Z2156⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6606,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z738,Z4491,Z738,Z738⟩,⟨(R u32 Z1554 32),(R Z5114 u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5806 u127 127),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3489,(R Z6913 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3760,(R Z7262 u47 47),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R (R Z4769 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z5332 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),Z6200,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4032 u78 78),(R (R Z7484 u16 16) u46 46),(R u4 Z335 4)⟩,⟨Z1146,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1146,Z1146⟩,⟨(R Z2003 u47 47),(R (R (R Z5486 u91 91) u109 109) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2932 121),Z6418,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4266,(R Z7808 u46 46),(R u4 Z560 4)⟩,⟨Z1346,Z5007,Z1346,Z1346⟩,⟨Z2180,(R Z5682 u109 109),Z2180,Z2180⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6674 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z754,(R Z4558 u109 109),Z754,Z754⟩,⟨Z1571,(R Z5166 u109 109),Z1571,Z1571⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R (R Z5852 u112 112) u126 126) u127 127),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3547,Z6950,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7073 u16 16),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4642 u109 109) u126 126),Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5216 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,(R Z6020 u47 47),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R (R Z7359 u30 30) u47 47),(R u65 Z214 65)⟩,⟨(R u53 Z1043 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R (R Z5395 u109 109) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z6280 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R Z7578 u30 30),(R u1 Z398 1)⟩,⟨Z1182,Z4916,Z1182,Z1182⟩,⟨Z2030,(R Z5534 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2956 57),Z6498,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z615,(R Z4346 u91 91),Z615,Z615⟩,⟨Z1464,(R (R Z5040 u112 112) u126 126),Z1464,Z1464⟩,⟨Z2222,(R (R Z5730 u109 109) u126 126),Z2222,Z2222⟩,⟨Z3373,(R Z6781 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3674,(R Z7141 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z908,(R Z4704 u126 126),Z908,Z908⟩,⟨Z1750,(R Z5266 u126 126),Z1750,Z1750⟩,⟨Z2666,(R Z6088 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3878,(R (R Z7424 u16 16) u30 30),(R Z275 u78 78)⟩,⟨(R Z1098 u30 30),(R Z4821 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1951,(R Z5443 u91 91),Z1951,Z1951⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6322 u16 16),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨Z461,Z4167,(R Z7657 u47 47),Z461⟩,⟨(R u57 Z1251 57),(R Z4957 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R Z5560 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3039 121),(R (R Z6558 u30 30) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z716,(R Z4392 u109 109),Z716,Z716⟩,⟨Z1495,(R Z5091 u91 91),Z1495,Z1495⟩,⟨Z2243,(R (R Z5772 u112 112) u126 126),Z2243,Z2243⟩,⟨Z3425,(R (R Z6844 u30 30) u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3729,(R Z7211 u46 46),(R u4 Z148 4)⟩,⟨(R Z967 u91 91),(R (R Z4750 u78 78) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1802,(R (R Z5296 u112 112) u126 126),Z1802,Z1802⟩,⟨(R u53 Z2726 53),(R Z6154 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z316,(R Z3988 u78 78),(R (R Z7457 u16 16) u46 46),Z316⟩,⟨Z1121,(R (R Z4858 u78 78) u127 127),Z1121,Z1121⟩,⟨Z1971,(R (R Z5466 u91 91) u112 112),Z1971,Z1971⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,(R Z4222 u109 109),(R (R (R Z7763 u30 30) u46 46) u47 47),Z523⟩,⟨Z1322,(R Z4978 u127 127),Z1322,Z1322⟩,⟨Z2163,(R Z5662 u127 127),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6622,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z742,(R Z4512 u127 127),Z742,Z742⟩,⟨(R u32 Z1558 32),(R Z5137 u127 127),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2321 u47 47),(R (R (R Z5821 u109 109) u112 112) u126 126),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R (R Z7287 u46 46) u47 47),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R Z5339 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z6218 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4046 u78 78) u127 127),Z7499,(R u4 Z347 4)⟩,⟨Z1158,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1158,Z1158⟩,⟨Z2008,(R (R (R Z5492 u91 91) u112 112) u126 126),Z2008,Z2008⟩,⟨(R u121 Z2936 121),(R Z6438 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4288 u112 112),(R Z7819 u46 46),(R u68 Z577 68)⟩,⟨Z1358,(R Z5014 u112 112),Z1358,Z1358⟩,⟨Z2184,(R (R Z5691 u112 112) u126 126),Z2184,Z2184⟩,⟨Z3319,(R (R Z6690 u46 46) u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4582 u126 126),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5177 u112 112) u127 127),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z5935,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3566,(R Z6972 u30 30),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7084,(R u65 Z24 65)⟩,⟨Z882,(R (R Z4647 u109 109) u127 127),Z882,Z882⟩,⟨Z1712,Z5223,Z1712,Z1712⟩,⟨Z2613,Z6038,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3837,(R Z7388 u46 46),Z228⟩,⟨(R u117 Z1059 117),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R (R Z5402 u112 112) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2817 53),(R Z6294 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4143,(R Z7588 u30 30),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),(R Z4929 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2059 120),(R Z5541 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2980 121),(R Z6518 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z639,(R (R Z4364 u91 91) u126 126),Z639,Z639⟩,⟨(R Z1472 u30 30),(R Z5049 u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2226,(R (R Z5736 u112 112) u126 126),Z2226,Z2226⟩,⟨Z3384,(R (R Z6789 u16 16) u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R (R Z7167 u46 46) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z915,(R (R Z4730 u126 126) u127 127),Z915,Z915⟩,⟨Z1762,(R Z5275 u126 126),Z1762,Z1762⟩,⟨(R u120 Z2693 120),(R Z6110 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3882,(R Z7432 u16 16),(R Z280 u78 78)⟩,⟨Z1103,(R (R Z4841 u78 78) u109 109),Z1103,Z1103⟩,⟨Z1957,(R (R Z5447 u91 91) u112 112),Z1957,Z1957⟩,⟨(R u128 (R u120 Z2896 120) 128),(R Z6332 u16 16),(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z469,(R Z4184 u126 126),(R (R Z7694 u30 30) u47 47),Z469⟩,⟨(R u121 Z1279 121),(R Z4961 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),(R Z5566 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3086 124),Z6574,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4413 u126 126),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1499,(R (R Z5095 u91 91) u112 112),Z1499,Z1499⟩,⟨Z2255,(R (R Z5788 u126 126) u127 127),Z2255,Z2255⟩,⟨Z3451,(R Z6859 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3735,(R Z7224 u47 47),(R u68 Z159 68)⟩,⟨(R u4 Z973 4),(R Z4756 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z5317 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z6170,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,(R Z4004 u78 78),(R (R Z7470 u16 16) u46 46),Z323⟩,⟨Z1125,(R (R Z4866 u78 78) u126 126),Z1125,Z1125⟩,⟨Z1975,(R (R Z5474 u91 91) u112 112),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z6386 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z541,Z4236,(R Z7779 u47 47),Z541⟩,⟨Z1330,Z4997,Z1330,Z1330⟩,⟨Z2169,Z5666,Z2169,Z2169⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6642 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z746,(R Z4522 u109 109),Z746,Z746⟩,⟨(R u32 Z1562 32),(R Z5150 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R Z5830 u109 109) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126)⟩,⟨Z3505,(R Z6935 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3786,(R Z7298 u16 16),Z175⟩,⟨(R u68 Z1012 68),(R (R Z4782 u78 78) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R Z5361 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6234 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4060,(R Z7518 u46 46),(R u68 Z366 68)⟩,⟨Z1165,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1165,Z1165⟩,⟨Z2014,(R (R Z5498 u91 91) u127 127),Z2014,Z2014⟩,⟨(R u121 Z2940 121),Z6458,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4307 u126 126),(R (R Z7837 u46 46) u47 47),(R u68 Z586 68)⟩,⟨Z1367,(R Z5020 u127 127),Z1367,Z1367⟩,⟨Z2188,(R Z5710 u112 112),Z2188,Z2188⟩,⟨Z3331,(R Z6704 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4588 u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5192 u126 126) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5970 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3574,Z6983,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7006 u47 47),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4614 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5208 u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2560,Z5996,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z192 1),Z3793,Z7320,(R u1 Z192 1)⟩,⟨Z1023,(R (R Z4791 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5375 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6258,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4100,(R (R Z7561 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1175,(R (R Z4897 u78 78) u127 127),Z1175,Z1175⟩,⟨Z2023,(R Z5525 u112 112),Z2023,Z2023⟩,⟨(R u121 Z2945 121),Z6474,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,(R Z4326 u91 91),Z595,Z595⟩,⟨(R u32 Z1405 32),(R (R Z5029 u109 109) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2210 u47 47),Z5719,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3351,(R Z6727 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7098,(R u65 Z30 65)⟩,⟨Z892,(R (R Z4672 u112 112) u127 127),Z892,Z892⟩,⟨Z1729,Z5230,Z1729,Z1729⟩,⟨Z2648,Z6058,Z2648,Z2648⟩⟩,⟨⟨Z251,Z3866,(R (R Z7407 u16 16) u46 46),Z251⟩,⟨(R u117 Z1069 117),(R Z4814 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),(R Z5421 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2822 53),(R Z6306 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4154,(R (R Z7627 u46 46) u47 47),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),Z4942,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2072 120),(R Z5550 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3011 57),(R Z6538 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4378,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1478,(R Z5072 u127 127),Z1478,Z1478⟩,⟨Z2236,(R (R Z5761 u109 109) u112 112),Z2236,Z2236⟩,⟨Z3412,Z6809,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R Z7193 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z4736 u78 78) u91 91),Z940,Z940⟩,⟨Z1773,(R Z5284 u127 127),Z1773,Z1773⟩,⟨(R u124 Z2707 124),Z6134,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z302,(R Z3915 u91 91),(R (R Z7441 u16 16) u47 47),Z302⟩,⟨Z1110,(R Z4849 u78 78),Z1110,Z1110⟩,⟨Z1964,(R (R Z5456 u91 91) u109 109),Z1964,Z1964⟩,⟨(R u120 Z2901 120),(R Z6342 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4190,(R (R Z7727 u46 46) u47 47),(R Z488 u78 78)⟩,⟨(R Z1310 u30 30),Z4969,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2136,(R Z5576 u127 127),Z2136,Z2136⟩,⟨(R u124 Z3094 124),(R Z6592 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z735,(R Z4420 u127 127),Z735,Z735⟩,⟨(R (R Z1551 u78 78) u126 126),Z5103,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u124 Z2282 124),(R (R Z5800 u112 112) u126 126),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3465,Z6892,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3756,(R (R Z7253 u30 30) u46 46),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R (R Z4766 u78 78) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R (R Z5326 u91 91) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6190,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z332,(R (R Z4024 u78 78) u112 112),(R (R Z7479 u16 16) u46 46),Z332⟩,⟨Z1134,(R Z4871 u78 78),Z1134,Z1134⟩,⟨(R Z1999 u47 47),(R (R (R Z5481 u91 91) u109 109) u112 112),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2929 57),(R Z6410 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4251 u127 127),(R (R Z7791 u46 46) u47 47),(R u4 Z548 4)⟩,⟨Z1338,(R Z5004 u109 109),Z1338,Z1338⟩,⟨Z2176,(R Z5679 u127 127),Z2176,Z2176⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6662 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z751,(R Z4550 u127 127),Z751,Z751⟩,⟨Z1568,(R Z5163 u126 126),Z1568,Z1568⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z5842 u112 112) u127 127),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3540,(R (R Z6942 u16 16) u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7053 u16 16),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4624 u109 109) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5213 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6010,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R Z7349 u46 46),(R u65 Z208 65)⟩,⟨(R u53 Z1033 53),(R (R Z4798 u78 78) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1865,(R Z5389 u127 127),Z1865,Z1865⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6270,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z387,(R Z4118 u127 127),(R Z7574 u46 46),Z387⟩,⟨Z1179,Z4912,Z1179,Z1179⟩,⟨Z2027,(R Z5531 u127 127),Z2027,Z2027⟩,⟨(R u57 Z2953 57),(R Z6484 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,(R Z4334 u91 91),Z605,Z605⟩,⟨(R u124 Z1436 124),(R (R Z5035 u109 109) u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2219,(R (R Z5725 u109 109) u112 112),Z2219,Z2219⟩,⟨Z3357,Z6755,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7128 u30 30),(R u65 Z34 65)⟩,⟨Z901,(R Z4691 u127 127),Z901,Z901⟩,⟨Z1744,(R Z5257 u127 127),Z1744,Z1744⟩,⟨Z2660,Z6078,Z2660,Z2660⟩⟩,⟨⟨Z258,Z3875,(R (R Z7419 u16 16) u46 46),Z258⟩,⟨Z1082,(R (R Z4818 u78 78) u109 109),Z1082,Z1082⟩,⟨(R Z1945 u46 46),(R Z5426 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6316 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z446,(R Z4159 u109 109),(R (R Z7648 u30 30) u46 46),Z446⟩,⟨(R u57 Z1242 57),(R Z4952 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5557 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3015 57),(R (R Z6553 u30 30) u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4384,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1485,(R Z5086 u126 126),Z1485,Z1485⟩,⟨Z2240,(R (R Z5767 u109 109) u127 127),Z2240,Z2240⟩,⟨Z3420,Z6830,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3719,(R (R Z7198 u16 16) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R Z4745 u78 78),Z956,Z956⟩,⟨Z1789,(R (R Z5291 u109 109) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6146,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z309,(R Z3982 u78 78),(R (R (R Z7450 u16 16) u30 30) u47 47),Z309⟩,⟨Z1118,(R Z4853 u78 78),Z1118,Z1118⟩,⟨Z1968,(R (R Z5462 u91 91) u126 126),Z1968,Z1968⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6358,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z512,Z4210,(R (R Z7751 u30 30) u47 47),Z512⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨(R Z2157 u46 46),Z5653,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3098 124),Z6610,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z739,(R Z4506 u126 126),Z739,Z739⟩,⟨(R u32 Z1555 32),Z5128,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5816 u126 126) u127 127),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3491,(R Z6914 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,(R Z7269 u47 47),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z4772 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R Z5333 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z6202,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4042 u78 78) u126 126),(R (R Z7486 u16 16) u47 47),(R u4 Z340 4)⟩,⟨Z1151,(R (R Z4877 u78 78) u109 109),Z1151,Z1151⟩,⟨Z2004,(R (R (R Z5487 u91 91) u109 109) u127 127),Z2004,Z2004⟩,⟨(R u121 Z2933 121),Z6426,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4270,Z7810,(R u4 Z561 4)⟩,⟨Z1347,(R Z5010 u126 126),Z1347,Z1347⟩,⟨Z2181,(R (R Z5685 u109 109) u126 126),Z2181,Z2181⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6678 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z755,(R Z4560 u109 109),Z755,Z755⟩,⟨Z1572,(R (R Z5170 u109 109) u126 126),Z1572,Z1572⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5856 u127 127),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3550,(R Z6961 u30 30),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7077 u16 16),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4644 u109 109) u126 126),Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5217 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6022,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R Z7366 u46 46),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),(R (R Z4803 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R (R Z5396 u109 109) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z6282 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4130 u91 91),Z7580,(R u1 Z401 1)⟩,⟨(R u32 Z1184 32),(R Z4919 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2032,(R Z5535 u112 112),Z2032,Z2032⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6500,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z618,(R Z4350 u91 91),Z618,Z618⟩,⟨(R Z1469 u30 30),(R (R Z5041 u112 112) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2223,(R (R Z5731 u109 109) u127 127),Z2223,Z2223⟩,⟨Z3375,(R (R Z6783 u16 16) u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R Z7142 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,(R Z4706 u127 127),Z911,Z911⟩,⟨Z1755,(R Z5267 u127 127),Z1755,Z1755⟩,⟨Z2670,(R Z6090 u47 47),Z2670,Z2670⟩⟩,⟨⟨(R Z276 u78 78),Z3879,(R Z7428 u16 16),(R Z276 u78 78)⟩,⟨(R Z1100 u30 30),(R (R Z4824 u78 78) u126 126),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1952,(R Z5444 u91 91),Z1952,Z1952⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z6326 u16 16),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z462,Z4170,(R (R Z7682 u46 46) u47 47),Z462⟩,⟨(R u121 Z1268 121),(R (R Z4958 u91 91) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),(R Z5561 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6560 u30 30) u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z717,(R Z4396 u112 112),Z717,Z717⟩,⟨Z1496,(R Z5092 u91 91),Z1496,Z1496⟩,⟨Z2247,(R (R Z5773 u112 112) u127 127),Z2247,Z2247⟩,⟨Z3427,(R (R Z6845 u30 30) u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,(R Z7212 u47 47),(R u4 Z152 4)⟩,⟨(R Z968 u91 91),(R Z4751 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R (R Z5297 u112 112) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R Z6158 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z317,(R (R Z3990 u78 78) u91 91),(R (R Z7458 u16 16) u47 47),Z317⟩,⟨Z1122,(R Z4859 u78 78),Z1122,Z1122⟩,⟨Z1972,(R (R Z5471 u91 91) u126 126),Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z6374,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z526,(R Z4224 u109 109),(R Z7772 u46 46),Z526⟩,⟨Z1325,Z4992,Z1325,Z1325⟩,⟨Z2164,Z5663,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6630,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z743,Z4514,Z743,Z743⟩,⟨(R u32 Z1559 32),(R Z5146 u126 126),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R (R Z2395 u109 109) u112 112) u126 126),(R (R (R Z5822 u109 109) u112 112) u127 127),(R (R (R Z2395 u109 109) u112 112) u126 126),(R (R (R Z2395 u109 109) u112 112) u126 126)⟩,⟨Z3500,Z6923,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3778,(R Z7290 u47 47),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4777 u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5353,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z6222 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4047 u78 78) u127 127),(R Z7502 u30 30),(R u4 Z353 4)⟩,⟨Z1160,(R (R Z4883 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2010,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2010,Z2010⟩,⟨(R u121 Z2937 121),(R Z6440 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4290,(R Z7823 u46 46),(R u68 Z580 68)⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨Z2185,(R (R Z5692 u112 112) u127 127),Z2185,Z2185⟩,⟨Z3321,(R (R Z6692 u46 46) u47 47),Z3321,Z3321⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4584 u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5181 u126 126),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5954,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7085 u30 30),(R u65 Z25 65)⟩,⟨Z885,(R (R Z4648 u109 109) u127 127),Z885,Z885⟩,⟨Z1718,Z5225,Z1718,Z1718⟩,⟨Z2623,(R Z6042 u16 16),Z2623,Z2623⟩⟩,⟨⟨Z243,Z3840,(R (R Z7392 u46 46) u47 47),Z243⟩,⟨(R u117 Z1062 117),(R (R Z4807 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z5407 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R Z6296 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4144,(R (R Z7593 u30 30) u46 46),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R Z4935 u126 126),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2060,(R Z5543 u109 109),Z2060,Z2060⟩,⟨(R u121 Z2981 121),(R Z6522 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4366 u91 91) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1473,(R (R Z5056 u126 126) u127 127),Z1473,Z1473⟩,⟨Z2228,(R (R Z5737 u112 112) u127 127),Z2228,Z2228⟩,⟨Z3385,(R (R Z6790 u16 16) u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R Z7173 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z916,(R (R Z4731 u126 126) u127 127),Z916,Z916⟩,⟨Z1763,(R Z5276 u127 127),Z1763,Z1763⟩,⟨(R u124 Z2694 124),Z6114,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z281,Z3883,(R (R Z7434 u16 16) u30 30),Z281⟩,⟨Z1104,(R (R Z4842 u78 78) u112 112),Z1104,Z1104⟩,⟨Z1959,(R (R Z5452 u91 91) u126 126),Z1959,Z1959⟩,⟨(R u120 Z2897 120),(R (R Z6334 u16 16) u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z470,(R Z4185 u127 127),(R Z7701 u46 46),Z470⟩,⟨(R u121 Z1280 121),(R (R Z4964 u91 91) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),(R Z5567 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3088 124),Z6578,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4414 u126 126),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1531,(R Z5096 u91 91),Z1531,Z1531⟩,⟨(R Z2266 u60 60),(R (R Z5789 u109 109) u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3452,(R Z6874 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R Z7235 u47 47),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R Z4757 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5318 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z6174 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z327,(R Z4008 u78 78),(R (R Z7471 u16 16) u47 47),Z327⟩,⟨Z1126,(R (R Z4867 u78 78) u127 127),Z1126,Z1126⟩,⟨Z1976,(R Z5475 u91 91),Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z6390 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4246 u126 126),(R Z7783 u46 46),(R Z543 u91 91)⟩,⟨Z1331,(R Z5000 u126 126),Z1331,Z1331⟩,⟨Z2171,Z5667,Z2171,Z2171⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6644 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z747,Z4530,Z747,Z747⟩,⟨(R u32 Z1563 32),(R Z5155 u126 126),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R Z5831 u109 109) u127 127),(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩,⟨Z3527,(R (R Z6936 u16 16) u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3787,(R Z7300 u16 16),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R (R Z4783 u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z5362 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6238,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4061 u91 91),(R (R Z7528 u30 30) u47 47),(R u68 Z367 68)⟩,⟨Z1167,(R Z4889 u78 78),Z1167,Z1167⟩,⟨Z2016,(R (R Z5501 u91 91) u126 126),Z2016,Z2016⟩,⟨(R u121 Z2941 121),Z6460,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4310 u127 127),(R (R Z7843 u46 46) u47 47),(R u68 Z587 68)⟩,⟨Z1394,(R Z5021 u109 109),Z1394,Z1394⟩,⟨Z2189,(R Z5715 u126 126),Z2189,Z2189⟩,⟨Z3333,(R Z6716 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4596 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1611 32),(R Z5193 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5978,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,(R Z6992 u30 30),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R Z7018 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4616 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5210 u91 91),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2573,Z5998,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z202 65),Z3794,Z7323,(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R (R Z4792 u78 78) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R Z5381 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6260,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4104,(R Z7562 u46 46),(R u68 Z378 68)⟩,⟨Z1176,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1176,Z1176⟩,⟨Z2024,Z5526,Z2024,Z2024⟩,⟨Z2946,(R Z6478 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4327 u91 91),Z599,Z599⟩,⟨(R u32 Z1406 32),(R Z5030 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2212 u47 47),Z5720,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3352,(R Z6728 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7109,(R u65 Z31 65)⟩,⟨Z895,Z4674,Z895,Z895⟩,⟨Z1734,(R Z5233 u126 126),Z1734,Z1734⟩,⟨Z2649,Z6066,Z2649,Z2649⟩⟩,⟨⟨Z253,Z3868,(R Z7409 u16 16),Z253⟩,⟨Z1070,(R Z4815 u78 78),Z1070,Z1070⟩,⟨Z1924,(R Z5422 u91 91),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6310 u16 16) u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4156,(R Z7639 u46 46),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R Z4944 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2078 u112 112),(R Z5551 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3012 57),(R Z6542 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4379,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1479,(R Z5080 u109 109),Z1479,Z1479⟩,⟨Z2237,(R Z5762 u109 109),Z2237,Z2237⟩,⟨Z3413,(R Z6814 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3710,(R Z7195 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R Z4739 u78 78),Z941,Z941⟩,⟨Z1782,(R (R Z5285 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6136,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z303,Z3931,(R Z7442 u16 16),Z303⟩,⟨Z1113,(R Z4850 u78 78),Z1113,Z1113⟩,⟨Z1965,(R (R Z5457 u91 91) u112 112),Z1965,Z1965⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z6344 u16 16),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4194 u91 91),(R Z7728 u46 46),(R Z491 u78 78)⟩,⟨(R Z1311 u30 30),Z4970,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2145,(R Z5579 u126 126),Z2145,Z2145⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6594,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z736,Z4474,Z736,Z736⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z5105,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u124 Z2284 124),(R (R Z5801 u112 112) u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3467,(R Z6902 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3758,(R (R Z7254 u30 30) u47 47),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R (R Z4767 u78 78) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5328,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z6194 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z333,(R Z4026 u78 78),(R Z7481 u16 16),Z333⟩,⟨Z1135,(R (R Z4874 u78 78) u126 126),Z1135,Z1135⟩,⟨(R Z2001 u47 47),(R (R Z5482 u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),Z6414,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4252 u127 127),Z7803,(R u4 Z554 4)⟩,⟨Z1339,(R Z5005 u112 112),Z1339,Z1339⟩,⟨Z2177,(R (R Z5680 u109 109) u112 112),Z2177,Z2177⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6664 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z752,(R Z4551 u127 127),Z752,Z752⟩,⟨Z1569,(R Z5164 u127 127),Z1569,Z1569⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z5845 u112 112) u126 126),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3545,(R (R Z6943 u16 16) u47 47),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7068 u16 16),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4630 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5214 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6014 u46 46),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R Z7353 u30 30),(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R Z5390 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6274,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4120 u127 127),(R Z7575 u47 47),(R u1 Z389 1)⟩,⟨Z1180,(R Z4913 u109 109),Z1180,Z1180⟩,⟨Z2028,Z5532,Z2028,Z2028⟩,⟨(R u57 Z2954 57),Z6486,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z606,(R (R Z4338 u91 91) u109 109),Z606,Z606⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5036 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2220,(R Z5726 u109 109),Z2220,Z2220⟩,⟨Z3359,(R Z6760 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R (R Z7133 u30 30) u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z903,(R Z4692 u127 127),Z903,Z903⟩,⟨Z1746,(R Z5261 u112 112),Z1746,Z1746⟩,⟨Z2661,Z6082,Z2661,Z2661⟩⟩,⟨⟨Z264,Z3876,(R Z7421 u16 16),Z264⟩,⟨Z1088,(R (R Z4819 u78 78) u112 112),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R (R Z5429 u91 91) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6318 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z452,(R Z4160 u109 109),(R (R Z7649 u30 30) u47 47),Z452⟩,⟨(R u57 Z1248 57),(R Z4954 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5558 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z6554 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4388,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1487,(R Z5087 u127 127),Z1487,Z1487⟩,⟨Z2241,(R Z5768 u112 112),Z2241,Z2241⟩,⟨Z3422,(R Z6835 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R (R Z7199 u16 16) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),(R Z4746 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,(R Z5292 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2724 53),Z6150,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,(R Z3984 u78 78),(R Z7454 u16 16),Z310⟩,⟨Z1119,(R Z4854 u78 78),Z1119,Z1119⟩,⟨Z1969,(R (R Z5463 u91 91) u127 127),Z1969,Z1969⟩,⟨(R u120 Z2908 120),(R Z6362 u30 30),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z514,Z4214,(R (R Z7759 u30 30) u46 46),Z514⟩,⟨Z1319,Z4974,Z1319,Z1319⟩,⟨(R Z2159 u46 46),(R Z5655 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3102 124),(R Z6614 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z740,(R Z4508 u126 126),Z740,Z740⟩,⟨(R u32 Z1556 32),(R Z5130 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5817 u109 109) u112 112),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3495,(R Z6917 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R Z7275 u47 47),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z4773 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5335,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6206,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4044 u78 78) u126 126),Z7490,(R u4 Z341 4)⟩,⟨Z1153,(R (R Z4878 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2005,(R (R Z5488 u91 91) u112 112),Z2005,Z2005⟩,⟨(R u121 Z2934 121),Z6430,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4274,(R (R Z7812 u46 46) u47 47),(R u4 Z566 4)⟩,⟨Z1349,(R Z5011 u127 127),Z1349,Z1349⟩,⟨Z2182,(R (R Z5686 u109 109) u127 127),Z2182,Z2182⟩,⟨(R Z3237 u47 47),(R Z6680 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z756,(R Z4564 u112 112),Z756,Z756⟩,⟨Z1573,(R (R Z5171 u109 109) u127 127),Z1573,Z1573⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R Z5862 u126 126) u127 127),(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨Z3563,(R Z6967 u46 46),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7078 u16 16) u46 46),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4645 u109 109) u127 127),Z877,Z877⟩,⟨(R u65 Z1703 65),(R (R Z5220 u91 91) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z6030,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R Z7367 u47 47),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5398 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),(R Z6284 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R Z7584 u46 46),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),(R Z4920 u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2053 u56 56),Z5537,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6502,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z620,(R Z4352 u91 91),Z620,Z620⟩,⟨(R Z1470 u30 30),(R Z5045 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2224,(R Z5732 u112 112),Z2224,Z2224⟩,⟨Z3376,(R Z6784 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R Z7148 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R Z4708 u127 127),Z913,Z913⟩,⟨Z1760,(R Z5269 u109 109),Z1760,Z1760⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6092 u47 47),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z277,Z3880,(R (R Z7430 u16 16) u46 46),Z277⟩,⟨(R Z1101 u30 30),(R (R Z4825 u78 78) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,(R Z5445 u91 91),Z1954,Z1954⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z6328 u16 16),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z464,Z4172,(R Z7688 u30 30),Z464⟩,⟨(R u121 Z1270 121),(R (R Z4959 u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2105,(R (R Z5564 u109 109) u126 126),Z2105,Z2105⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6562 u30 30),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z719,Z4398,Z719,Z719⟩,⟨Z1497,(R Z5093 u91 91),Z1497,Z1497⟩,⟨Z2249,(R Z5778 u127 127),Z2249,Z2249⟩,⟨Z3428,(R Z6852 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R Z7217 u30 30),(R u4 Z153 4)⟩,⟨(R Z969 u91 91),(R (R Z4753 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R Z5302 u127 127),Z1808,Z1808⟩,⟨(R u53 Z2729 53),(R Z6160 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z321,(R (R Z3992 u78 78) u91 91),(R Z7459 u16 16),Z321⟩,⟨Z1123,(R (R Z4860 u78 78) u109 109),Z1123,Z1123⟩,⟨Z1973,(R (R Z5472 u91 91) u127 127),Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z6378,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z532,Z4230,(R Z7773 u47 47),Z532⟩,⟨Z1326,(R Z4994 u109 109),Z1326,Z1326⟩,⟨Z2166,(R Z5664 u109 109),Z2166,Z2166⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6634,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z744,Z4516,Z744,Z744⟩,⟨(R u32 Z1560 32),(R Z5147 u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z5823 u109 109),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3501,(R Z6933 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3780,(R Z7294 u16 16),(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R Z4778 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5355 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z6224 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4048 u78 78) u127 127),(R Z7508 u46 46),(R u68 Z361 68)⟩,⟨Z1161,(R (R Z4884 u78 78) u112 112),Z1161,Z1161⟩,⟨Z2012,(R Z5494 u91 91),Z2012,Z2012⟩,⟨(R u121 Z2938 121),Z6442,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4305 u126 126),(R (R Z7827 u46 46) u47 47),(R u68 Z581 68)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨Z2186,(R (R Z5707 u126 126) u127 127),Z2186,Z2186⟩,⟨Z3323,(R Z6694 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4586 u127 127),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5182 u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5960,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3569,(R Z6978 u46 46),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7087,(R u65 Z26 65)⟩,⟨Z888,(R (R Z4668 u112 112) u126 126),Z888,Z888⟩,⟨Z1720,Z5226,Z1720,Z1720⟩,⟨Z2634,(R Z6044 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z248,Z3841,(R Z7398 u16 16),Z248⟩,⟨(R u117 Z1064 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5411 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R Z6298 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4146,(R (R Z7594 u30 30) u47 47),(R u65 Z424 65)⟩,⟨(R u120 Z1215 120),(R Z4936 u127 127),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2062 120),(R Z5544 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2982 121),(R Z6524 u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4368 u91 91) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1474,(R Z5065 u109 109),Z1474,Z1474⟩,⟨Z2232,(R (R Z5752 u126 126) u127 127),Z2232,Z2232⟩,⟨Z3386,(R Z6796 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R Z7189 u16 16),Z88⟩,⟨Z917,(R (R Z4732 u126 126) u127 127),Z917,Z917⟩,⟨Z1764,(R Z5277 u109 109),Z1764,Z1764⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6118,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z289,Z3884,(R Z7435 u16 16),Z289⟩,⟨Z1105,(R Z4843 u78 78),Z1105,Z1105⟩,⟨Z1961,(R (R Z5453 u91 91) u127 127),Z1961,Z1961⟩,⟨(R u120 Z2898 120),(R (R Z6336 u16 16) u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z476,(R Z4186 u127 127),(R Z7702 u47 47),Z476⟩,⟨(R Z1282 u91 91),(R (R Z4965 u91 91) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),(R (R Z5570 u112 112) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6586 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z732,(R Z4415 u126 126),Z732,Z732⟩,⟨(R (R Z1548 u96 96) u126 126),(R Z5097 u91 91),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u124 Z2271 124),(R (R Z5794 u109 109) u126 126),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3456,(R (R Z6878 u46 46) u47 47),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R Z7238 u30 30),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R Z4758 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R (R Z5319 u91 91) u109 109),Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z6176 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z328,(R Z4012 u78 78),(R Z7474 u16 16),Z328⟩,⟨Z1127,(R (R Z4868 u78 78) u109 109),Z1127,Z1127⟩,⟨Z1977,(R Z5476 u91 91),Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z6394,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4248 u126 126),(R Z7784 u47 47),(R Z544 u91 91)⟩,⟨Z1335,(R Z5001 u127 127),Z1335,Z1335⟩,⟨Z2173,(R Z5670 u126 126),Z2173,Z2173⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6646,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z748,Z4536,Z748,Z748⟩,⟨Z1564,(R Z5156 u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z5837 u109 109) u126 126) u127 127),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3530,(R Z6937 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3789,(R (R Z7303 u16 16) u46 46),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R Z5365 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z4076,(R Z7542 u46 46),(R u68 Z371 68)⟩,⟨Z1169,(R (R Z4892 u78 78) u126 126),Z1169,Z1169⟩,⟨Z2018,(R (R Z5502 u91 91) u127 127),Z2018,Z2018⟩,⟨(R u121 Z2942 121),Z6462,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4312 u127 127),(R (R Z7849 u46 46) u47 47),(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),(R Z5022 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,(R Z5716 u127 127),Z2193,Z2193⟩,⟨Z3337,Z6718,Z3337,Z3337⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5200 u109 109),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,(R (R Z6997 u30 30) u46 46),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35263 ok35263)
