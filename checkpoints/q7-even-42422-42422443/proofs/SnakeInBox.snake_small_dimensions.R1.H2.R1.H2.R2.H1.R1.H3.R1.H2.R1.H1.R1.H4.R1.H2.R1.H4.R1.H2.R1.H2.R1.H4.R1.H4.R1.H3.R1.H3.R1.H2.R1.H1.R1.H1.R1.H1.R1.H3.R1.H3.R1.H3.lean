import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20523 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1835104) (lf 548875) (lf 548875)) (node (lf 16040468647) (lf 14899380244) (lf 16040468647) (lf 16040468647)) (lf 122610110881943) (lf 16712130791)) (node (node (lf 10805715085) (lf 1022425976460066828) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 107762877497376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401323032608) (lf 3260681)) (node (node (lf 14698373275) (lf 124807186972732) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 118759872987196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9150666052579048063176) (lf 3178841)) (node (node (lf 15503515811) (lf 6936651389728249266190) (lf 15503515811) (lf 15503515811)) (lf 15638012103) (lf 132507192074417) (lf 119858310889516))) (node (node (node (lf 1188989886728962064) (lf 136354072559706) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1369121227708629008) (lf 6936804516513626652694) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 66526963769417) (lf 136905641238745)) (node (node (lf 12013723795) (lf 15234924564) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 7674692301558441803812) (lf 135802102669463) (lf 135802102669463)) (lf 57731139018789) (lf 3211553)) (node (node (lf 103364428988556) (lf 1022435876628267088) (lf 103364428988556) (lf 103364428988556)) (node (lf 1564735) (lf 114362497499206) (lf 1564735) (lf 1564735)) (lf 109412288176133264657432618) (lf 3391845)) (node (node (lf 12416524455) (lf 87970459942926) (lf 12416524455) (lf 12416524455)) (lf 13624713357) (lf 974947) (lf 123157382692916))) (node (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 999887088541499418) (lf 12148170899) (lf 12148170899)) (lf 1117015867454455960) (lf 2056411)) (node (node (lf 117657945956498) (lf 1022421579755667488) (lf 117657945956498) (lf 117657945956498)) (node (lf 66524279119897) (lf 6936804530807277813808) (lf 66524279119897) (lf 66524279119897)) (lf 131407277777095) (lf 3375413)) (node (node (lf 123156108083344) (lf 5903597691702104670220) (lf 123156108083344) (lf 123156108083344)) (lf 14161600707) (lf 7584194661) (lf 3457393)) (node (node (lf 1532075) (lf 1044957168870948878) (lf 1532075) (lf 1532075)) (lf 1504262753647902734) (lf 2056419) (lf 1490998))) (node (node (node (lf 9664848010) (lf 126459138850916) (lf 9664848010) (lf 9664848010)) (node (lf 101716973740197) (lf 7231871362397781671968) (lf 101716973740197) (lf 101716973740197)) (lf 68725987057755) (lf 1720444884832141374)) (node (node (lf 10805780631) (lf 1022418281623388198) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 103366441533496) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 62129454227497) (lf 3547567)) (node (node (lf 125906229436579) (lf 7010555458514021908492) (lf 125906229436579) (lf 125906229436579)) (lf 126458200129735) (lf 8523751535) (lf 3416479)) (node (node (lf 103915728511141) (lf 7674584206371291693076) (lf 103915728511141) (lf 103915728511141)) (lf 6107586579) (lf 16712114357) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 2031736) (lf 1204363) (lf 1204363)) (node (lf 12819194023) (lf 7010456384819777716246) (lf 12819194023) (lf 12819194023)) (lf 122609976631495) (lf 17114783959)) (node (node (lf 14027071633) (lf 1022405085873045518) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 122056528855072) (lf 34638441930775) (lf 34638441930775)) (lf 123709622460577) (lf 3195149)) (node (node (lf 12684894363) (lf 12617474108) (lf 12684894363) (lf 12684894363)) (node (lf 33539064504365) (lf 108864402407486) (lf 33539064504365) (lf 33539064504365)) (lf 9150666052579047833768) (lf 3293529)) (node (node (lf 2751782949) (lf 6936669404126758780942) (lf 2751782949) (lf 2751782949)) (lf 14564335817) (lf 132507057660081) (lf 136350985551916))) (node (node (node (lf 1384601) (lf 126458870415456) (lf 1384601) (lf 1384601)) (node (lf 11879686289) (lf 999903580947726358) (lf 11879686289) (lf 11879686289)) (lf 12691900407449987383320) (lf 1121531563521933528)) (node (node (lf 7748434236364146507923) (lf 138003608682518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 108862657576996) (lf 105015642742935) (lf 105015642742935)) (lf 130307766132901) (lf 3195173)) (node (node (lf 4228128795) (lf 16846028880) (lf 4228128795) (lf 4228128795)) (node (lf 8523341879) (lf 118761215164496) (lf 8523341879) (lf 8523341879)) (lf 1941707) (lf 3359079)) (node (node (lf 15637749925) (lf 96766553096206) (lf 15637749925) (lf 15637749925)) (lf 15906414733) (lf 811059) (lf 138550545711156))) (node (node (node (lf 7453250302387237781643) (lf 139654889193596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 103364428267546) (lf 12550824099) (lf 12550824099)) (lf 12765696388745191374874) (lf 14020088513050675347548)) (node (node (lf 1253401) (lf 1022435873407041568) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 104465416306736) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076870068535266394310) (lf 3227961)) (node (node (lf 11476967587) (lf 81373255860236) (lf 11476967587) (lf 11476967587)) (lf 178125716103234) (lf 7315693613) (lf 3424627)) (node (node (lf 1417261) (lf 6789077440436839301140) (lf 1417261) (lf 1417261)) (lf 12396716473473078722576) (lf 1859763) (lf 125356540198966))) (node (node (node (lf 3288473615) (lf 131956831289446) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 91270202834976) (lf 99517816152213) (lf 99517816152213)) (lf 140202699612375) (lf 140203773386943)) (node (node (lf 12416393365) (lf 1022425978875985968) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 108863999754296) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66528037642281) (lf 3260741)) (node (node (lf 810742502202319010) (lf 101164465455116) (lf 810742502202319010) (lf 810742502202319010)) (lf 5436416071) (lf 1040495) (lf 3539325)) (node (node (lf 130304812884133) (lf 6936804515414115024916) (lf 130304812884133) (lf 130304812884133)) (lf 14698569923) (lf 1135043461982748852) (lf 131953878499386)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (node (lf 16040583311) (lf 7010483406417541988374) (lf 16040583311) (lf 16040583311)) (lf 135804653068439) (lf 16577650871)) (node (node (lf 1812111379) (lf 16845488142) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 127554087092256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709555343520) (lf 3178773)) (node (node (lf 10805747853) (lf 124807723843652) (lf 10805747853) (lf 10805747853)) (node (lf 1423171021246464044) (lf 122058542121022) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 893003) (lf 3440987)) (node (node (lf 3288670245) (lf 6125039686479826386958) (lf 3288670245) (lf 3288670245)) (lf 745547) (lf 8892402629997261095088) (lf 123156845821996))) (node (node (node (lf 1138699) (lf 139653010145376) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 118757322850326) (lf 132503030833297) (lf 132503030833297)) (lf 136903762043033) (lf 1121531562716496056)) (node (node (lf 12147925139) (lf 1022420479841370138) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 96768163708966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 134705543946405) (lf 3309863)) (node (node (lf 1812127759) (lf 16846094424) (lf 1812127759) (lf 1812127759)) (node (lf 17114325175) (lf 14496268376) (lf 17114325175) (lf 17114325175)) (lf 1958091) (lf 3359083)) (node (node (lf 1400875) (lf 103363622961166) (lf 1400875) (lf 1400875)) (lf 129756332376204) (lf 2056437) (lf 123157382692916))) (node (node (node (lf 147337511043085) (lf 125358956118106) (lf 147337511043085) (lf 147337511043085)) (node (lf 33538930286629) (lf 122056126201882) (lf 33538930286629) (lf 33538930286629)) (lf 122610245066955) (lf 114852565098911132447113276)) (node (node (lf 5972893719) (lf 1022408385884373028) (lf 5972893719) (lf 5972893719)) (node (lf 136901614297257) (lf 118759067680816) (lf 136901614297257) (lf 136901614297257)) (lf 62129454243941) (lf 3391803)) (node (node (lf 12013887651) (lf 6125039685380314759180) (lf 12013887651) (lf 12013887651)) (lf 15369576645) (lf 1974509) (lf 3408249)) (node (node (lf 26941055082509) (lf 6051252713483388846100) (lf 26941055082509) (lf 26941055082509)) (lf 15101206673) (lf 8389599349) (lf 138550679928886))) (node (node (node (lf 5435957261) (lf 1022395190134030348) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 6936804522011184791584) (lf 101716973625493) (lf 101716973625493)) (lf 139653010940122) (lf 1148555359906676926)) (node (node (lf 14564139161) (lf 15235153968) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 14899675192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136904835915945) (lf 3440975)) (node (node (lf 1026919682631073957) (lf 107761535320076) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5973286981) (lf 17114718439) (lf 3441023)) (node (node (lf 8707709976289488486540) (lf 7674692292762348781588) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 48934106488855) (lf 8121147479) (lf 117660227125306)))) (node (node (node (node (lf 335889) (lf 123159932829786) (lf 335889) (lf 335889)) (node (lf 1071961176731369614) (lf 87970996813846) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9076798002144061472918) (lf 13872496543863466164280)) (node (node (lf 10403094675) (lf 1022420479438716948) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 7674674287159932289060) (lf 105015777091735) (lf 105015777091735)) (lf 1892579) (lf 3293461)) (node (node (lf 846764701211852940) (lf 1022435875957178438) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685058221) (lf 7674737355146901635140) (lf 12685058221) (lf 12685058221)) (lf 909355) (lf 3318163)) (node (node (lf 7046832169) (lf 7010483402019495477262) (lf 7046832169) (lf 7046832169)) (lf 14698504387) (lf 974965) (lf 102266661453876))) (node (node (node (lf 5033271307) (lf 138553766936676) (lf 5033271307) (lf 5033271307)) (node (lf 3959873587) (lf 14899396630) (lf 3959873587) (lf 3959873587)) (lf 1008925627905540248) (lf 1007707)) (node (node (lf 3691192343) (lf 1022408385615937568) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 104464745218086) (lf 66524279136309) (lf 66524279136309)) (lf 1892455) (lf 3211569)) (node (node (lf 1318945) (lf 127558584352872) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 15570108508) (lf 13356277955) (lf 13356277955)) (lf 2056395) (lf 3285391)) (node (node (lf 11611234467) (lf 114358739402766) (lf 11611234467) (lf 11611234467)) (lf 5033746447) (lf 2056439) (lf 9150611980239078457396))) (node (node (node (lf 11611021453) (lf 125359358771296) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593337380) (lf 6789140497428692369440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1126021967331868826) (lf 139105000063164)) (node (node (lf 3825475609) (lf 124805576359972) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 7305757431078695960632) (lf 833265998702641304) (lf 833265998702641304)) (lf 62129454243913) (lf 3522875)) (node (node (lf 10773348923201055662114) (lf 87970325725196) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 127008023060679) (lf 15906676909) (lf 3187075)) (node (node (lf 90673421238059478307651620) (lf 7231844334202947633172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1080987069898621072) (lf 8389566517) (lf 131953610063926))) (node (node (node (lf 9731956877) (lf 1022408384273760268) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 101165807632416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332555800657) (lf 3383707)) (node (node (lf 12550627475) (lf 1022435875017654328) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 107764756545596) (lf 105015911276699) (lf 105015911276699)) (lf 136904835899593) (lf 3260753)) (node (node (lf 10847144912192706764834) (lf 127552744914956) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 7047159881) (lf 62129454063665) (lf 100067101294636)) (node (node (lf 12819243179) (lf 104463537258516) (lf 12819243179) (lf 12819243179)) (lf 119311441748167) (lf 8523800631) (lf 136351925076026))))) (node (node (node (node (node (lf 286739) (lf 1867876) (lf 286739) (lf 286739)) (node (lf 12819243151) (lf 127553281785876) (lf 12819243151) (lf 12819243151)) (lf 135804250415303) (lf 16712130775)) (node (node (lf 11879456909) (lf 1022431474018287628) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 108862389141536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123710025179345) (lf 3293449)) (node (node (lf 981886983751221386) (lf 1044959920737026108) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 12617220156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9150666052579048063144) (lf 3211609)) (node (node (lf 15503646887) (lf 7010438366023221690382) (lf 15503646887) (lf 15503646887)) (lf 14027399365) (lf 132507191877809) (lf 123156845821996))) (node (node (node (lf 1253521) (lf 138553095848026) (lf 1253521) (lf 1253521)) (node (lf 11216124826914660876304) (lf 101165136543766) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 12691792317210438467608) (lf 136905641238713)) (node (node (lf 14161207443) (lf 16845537300) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 8560136017098110894116) (lf 105015642841255) (lf 105015642841255)) (lf 107598678076773038304280644) (lf 3244321)) (node (node (lf 103364831641740) (lf 124808529150032) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228341815) (lf 118760544075846) (lf 4228341815) (lf 4228341815)) (lf 1958125) (lf 3424613)) (node (node (lf 15637749927) (lf 90169483231246) (lf 15637749927) (lf 15637749927)) (lf 15906513093) (lf 974931) (lf 125356405981236))) (node (node (node (lf 13624270987) (lf 138554572243056) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 87971265249306) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 2056379)) (node (node (lf 963870386017198226) (lf 1022424878290599968) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11511025036863824265240) (lf 101166881374256) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 135805324288167) (lf 3424565)) (node (node (lf 1335331) (lf 6493893502061884063756) (lf 1335331) (lf 1335331)) (lf 14161633475) (lf 8389533805) (lf 3482023)) (node (node (lf 1400971) (lf 14899331086) (lf 1400971) (lf 1400971)) (lf 1712209) (lf 2056403) (lf 117659958689846))) (node (node (node (lf 1187857) (lf 131956697071716) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 7674593220167616217120) (lf 101716973740181) (lf 101716973740181)) (lf 123710025195735) (lf 1720444884832075838)) (node (node (lf 12416393367) (lf 1022435873809694758) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 999903583229427768) (lf 1531963) (lf 1531963)) (lf 66527500738633) (lf 3178821)) (node (node (lf 99517413531813) (lf 7674638245168773726220) (lf 99517413531813) (lf 99517413531813)) (lf 126458200121538) (lf 925807) (lf 3441021)) (node (node (lf 97318390243469) (lf 8560027921910960783380) (lf 97318390243469) (lf 97318390243469)) (lf 14698602707) (lf 16980549861) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 2064508) (lf 1335435) (lf 1335435)) (node (lf 11476983951) (lf 84672461881366) (lf 11476983951) (lf 11476983951)) (lf 122609976631447) (lf 17114783927)) (node (node (lf 14027202705) (lf 1022413881966198798) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 10738171936) (lf 31339772698647) (lf 31339772698647)) (lf 123709958062288) (lf 3244301)) (node (node (lf 10403094669) (lf 16845865020) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860085) (lf 114361960628286) (lf 68723570860085) (lf 68723570860085)) (lf 9150666052578913616040) (lf 3342681)) (node (node (lf 3288670247) (lf 7010456380421731205134) (lf 3288670247) (lf 3288670247)) (lf 15638077641) (lf 132506789224625) (lf 138550008840236))) (node (node (node (lf 1646745) (lf 131956428636256) (lf 1646745) (lf 1646745)) (node (lf 16174686381) (lf 104463671476246) (lf 16174686381) (lf 16174686381)) (lf 123709622509769) (lf 1121531563521933496)) (node (node (lf 1243022086067363858) (lf 1044959918186889238) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 135802505322647) (lf 114360215797796) (lf 135802505322647) (lf 135802505322647)) (lf 134705812644037) (lf 3309861)) (node (node (lf 2214780943) (lf 124809066020952) (lf 2214780943) (lf 2214780943)) (node (lf 12819325111) (lf 13959397456) (lf 12819325111) (lf 12819325111)) (lf 1941675) (lf 3408231)) (node (node (lf 12416589993) (lf 6936804512115580141582) (lf 12416589993) (lf 12416589993)) (lf 129756332376260) (lf 679987) (lf 139650057355316))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 999903581216161818) (lf 12550824083) (lf 12550824083)) (lf 12765696388745191309338) (lf 14020088513050675347516)) (node (node (lf 1677910037) (lf 1044959918857977888) (lf 1677910037) (lf 1677910037)) (node (lf 101717107974313) (lf 107763951239216) (lf 101717107974313) (lf 101717107974313)) (lf 9076870068535266394278) (lf 3277113)) (node (node (lf 12013838499) (lf 7231799293808627335180) (lf 12013838499) (lf 12013838499)) (lf 1459221259681833026) (lf 8389500973) (lf 3506547)) (node (node (lf 26941055131661) (lf 6936651393026784149524) (lf 26941055131661) (lf 26941055131661)) (lf 15101206729) (lf 1728691) (lf 126456051843126))) (node (node (node (lf 5435957263) (lf 136355548954736) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 7674638256163890004000) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621479638) (lf 1148555360443678942)) (node (node (lf 14563877013) (lf 124806381666352) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 114361557975096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789404901) (lf 3342661)) (node (node (lf 1026915284316102818) (lf 7010609501709550452748) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5973286983) (lf 16175194343) (lf 3359103)) (node (node (lf 6936768500368374268044) (lf 7674674278363839266836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569875) (lf 2023543) (lf 136351925076026)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (node (lf 855780697633505422) (lf 7231844335302459260950) (lf 855780697633505422) (lf 855780697633505422)) (lf 9076798002144061571270) (lf 2039929)) (node (node (lf 5570207763) (lf 1022405086275698708) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 6936768495413189017636) (lf 105015777091763) (lf 105015777091763)) (lf 827491) (lf 3195157)) (node (node (lf 12684894357) (lf 15235317828) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 12751437886) (lf 12685107381) (lf 12685107381)) (lf 892971) (lf 3473755)) (node (node (lf 3825541157) (lf 6493974567954688507918) (lf 3825541157) (lf 3825541157)) (lf 1663171) (lf 1085498367919390896) (lf 136350985551916))) (node (node (node (lf 1006739467) (lf 126459138850916) (lf 1006739467) (lf 1006739467)) (node (lf 1080961228892078224) (lf 122055857766422) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 136904298930377) (lf 1121530463204868280)) (node (node (lf 12147957909) (lf 124804905271322) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 101166210285606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9003074085041039229124) (lf 3440941)) (node (node (lf 4228079639) (lf 127558583386204) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044470) (lf 14899937368) (lf 139650796044470) (lf 139650796044470)) (lf 1958059) (lf 3391851)) (node (node (lf 3959791659) (lf 999903580410855438) (lf 3959791659) (lf 3959791659)) (lf 129755929673868) (lf 2007267) (lf 125356405981236))) (node (node (node (lf 11610988683) (lf 126458467762266) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286613) (lf 14899429402) (lf 33538930286613) (lf 33538930286613)) (lf 122610245066907) (lf 139105000128748)) (node (node (lf 2214797333) (lf 1022418281489170468) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297241) (lf 11811913776) (lf 136901614297241) (lf 136901614297241)) (lf 66527500755045) (lf 3440955)) (node (node (lf 8338730055520019054755) (lf 6493974566855176880140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125357748953282) (lf 16175177901) (lf 3424633)) (node (node (lf 33538393350157) (lf 6125039689778361270292) (lf 33538393350157) (lf 33538393350157)) (lf 16174948497) (lf 8121131109) (lf 139650191573046))) (node (node (node (lf 3288604689) (lf 1022399588180606988) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 7231952427191074488352) (lf 134702591025317) (lf 134702591025317)) (lf 139653010940118) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 11812167728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 127555697705016) (lf 105016045559987) (lf 105016045559987)) (lf 136905372803301) (lf 3457359)) (node (node (lf 1368103) (lf 108861046964236) (lf 1368103) (lf 1368103)) (lf 7047028805) (lf 1958119) (lf 3473791)) (node (node (lf 8707709974640019669132) (lf 7969840197942238478356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12618104419557713788950) (lf 8121147447) (lf 119859250413626)))) (node (node (node (node (lf 598033) (lf 125358956118106) (lf 598033) (lf 598033)) (node (lf 1071961176731336846) (lf 91269531746326) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 9076798001593970114710) (lf 13872496543863466033208)) (node (node (lf 12013707411) (lf 1022435872601735188) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 8560118002699601379364) (lf 135802505339063) (lf 135802505339063)) (lf 1859779) (lf 3326229)) (node (node (lf 87971266199692) (lf 1044959921408114758) (lf 87971266199692) (lf 87971266199692)) (node (lf 16980091061) (lf 8560181070686570725444) (lf 16980091061) (lf 16980091061)) (lf 811083) (lf 3490145)) (node (node (lf 7046897705) (lf 7674566188674247294990) (lf 7046897705) (lf 7046897705)) (lf 14698504331) (lf 958547) (lf 1474612))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 127553416003606) (lf 12282405043) (lf 12282405043)) (lf 1117015867454570648) (lf 1007675)) (node (node (lf 5838921751) (lf 1022413883174158368) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 108862791794726) (lf 66524279136297) (lf 66524279136297)) (lf 57731273252903) (lf 3244337)) (node (node (lf 1297089471455625232) (lf 2056414) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624713411) (lf 15571075176) (lf 13624713411) (lf 13624713411)) (lf 2056363) (lf 3375473)) (node (node (lf 12550774955) (lf 118756785979406) (lf 12550774955) (lf 12550774955)) (lf 7449665551) (lf 2023651) (lf 9150620987438333214772))) (node (node (node (lf 1187981) (lf 126458870415456) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337364) (lf 6936714450018637217824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1126021967331803290) (lf 2089087)) (node (node (lf 5972959257) (lf 1044959919126413348) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424628740264) (lf 7674692312553558081592) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 66527500754985) (lf 3244349)) (node (node (lf 99517145063587) (lf 7010501415318493364236) (lf 99517145063587) (lf 99517145063587)) (lf 117661167575234) (lf 2072813) (lf 3219847)) (node (node (lf 90673421238057828838834188) (lf 7674566191972782178324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1728595) (lf 7852564533) (lf 136351656640566))) (node (node (node (lf 10805715087) (lf 1022413881831981068) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 103364830920736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332555800609) (lf 3178761)) (node (node (lf 14698111123) (lf 15235219512) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 108864268189756) (lf 105015911211163) (lf 105015911211163)) (lf 136904835899561) (lf 3342673)) (node (node (lf 12282306727) (lf 81373390077966) (lf 12282306727) (lf 12282306727)) (lf 13490512069) (lf 13577312605488510992464) (lf 102266124582956)) (node (node (lf 11879669903) (lf 108861583835156) (lf 11879669903) (lf 11879669903)) (lf 119311441748119) (lf 7986798679) (lf 9298140900131284402234))))) (node (node (node (node (node (lf 548899) (lf 1884262) (lf 548899) (lf 548899)) (node (lf 16040583345) (lf 5903651740395191353366) (lf 16040583345) (lf 16040583345)) (lf 119311441649815) (lf 16712130743)) (node (node (lf 14026940557) (lf 1044959917515800588) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 114359947362336) (lf 1499191) (lf 1499191)) (lf 123710025179297) (lf 3326217)) (node (node (lf 10805797013) (lf 12617277500) (lf 10805797013) (lf 10805797013)) (node (lf 9224227823600260169882) (lf 14899707964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8855486620552901755048) (lf 3227993)) (node (node (lf 1035927981128999074) (lf 82472901722126) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14564270277) (lf 132507057856721) (lf 125355869110316))) (node (node (node (lf 1384593) (lf 139652607492186) (lf 1384593) (lf 1384593)) (node (lf 1369155862660448272) (lf 7969840199041750106134) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 12691900403601495359512) (lf 136905641107641)) (node (node (lf 12013756563) (lf 1022405086409916438) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 103365099356196) (lf 105015642841239) (lf 105015642841239)) (lf 107598678076773038304280612) (lf 3277089)) (node (node (lf 2214813719) (lf 1044959922079203408) (lf 2214813719) (lf 2214813719)) (node (lf 69823216705591) (lf 14899789894) (lf 69823216705591) (lf 69823216705591)) (lf 1941731) (lf 3457381)) (node (node (lf 11879653541) (lf 91268994875406) (lf 11879653541) (lf 11879653541)) (lf 14027366541) (lf 974899) (lf 131953475846196))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 96767358402586) (lf 12282388643) (lf 12282388643)) (lf 51133398278171) (lf 68727329235005)) (node (node (lf 117659959230615) (lf 1022425977802244128) (lf 117659959230615) (lf 117659959230615)) (node (lf 94300641405253634983526424) (lf 7010609521500759752752) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 128108608413863) (lf 3473717)) (node (node (lf 2617548835) (lf 7674485122781442850828) (lf 2617548835) (lf 2617548835)) (lf 8338874188302428700867) (lf 7584194605) (lf 3359091)) (node (node (lf 12550758563) (lf 127552879132686) (lf 12550758563) (lf 12550758563)) (lf 7584096337) (lf 2056371) (lf 119858981978166))) (node (node (node (lf 1140973581) (lf 136354743648356) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 7969741125347505913888) (lf 103915996995749) (lf 103915996995749)) (lf 140202833862875) (lf 14093884496544902529086)) (node (node (lf 14563877015) (lf 1044959919260631078) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 104465953177656) (lf 34638710399003) (lf 34638710399003)) (lf 66527500738601) (lf 3195205)) (node (node (lf 125905692598437) (lf 96766418878476) (lf 125905692598437) (lf 125905692598437)) (lf 1646665) (lf 8523735143) (lf 3473789)) (node (node (lf 130304007577765) (lf 6936768486617095995412) (lf 130304007577765) (lf 130304007577765)) (lf 14430134467) (lf 16980549813) (lf 125356808634426)))) (node (node (node (node (lf 1597579) (lf 2080894) (lf 1597579) (lf 1597579)) (node (lf 12819193999) (lf 6789122477532624715798) (lf 12819193999) (lf 12819193999)) (lf 135804653068487) (lf 16577781975)) (node (node (lf 1204243) (lf 1022431474152505358) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1044957170078908448) (lf 34638307581975) (lf 34638307581975)) (lf 123709958062240) (lf 3260685)) (node (node (lf 12684845205) (lf 138003609010238) (lf 12684845205) (lf 12684845205)) (node (lf 68723570860077) (lf 999917877283455038) (lf 68723570860077) (lf 68723570860077)) (lf 909421) (lf 3359067)) (node (node (lf 3825541159) (lf 999883789201260558) (lf 3825541159) (lf 3825541159)) (lf 15638143177) (lf 1085498367919587536) (lf 117659287601196))) (node (node (node (lf 1646761) (lf 136354475212896) (lf 1646761) (lf 1646761)) (node (lf 16174686377) (lf 107762206408726) (lf 16174686377) (lf 16174686377)) (lf 136904298930391) (lf 1121531563521802424)) (node (node (lf 151734215417874) (lf 16845553686) (lf 151734215417874) (lf 151734215417874)) (node (lf 135801968320663) (lf 118758262374436) (lf 135801968320663) (lf 135801968320663)) (lf 134705812644005) (lf 3162407)) (node (node (lf 4228128791) (lf 1044959922616074328) (lf 4228128791) (lf 4228128791)) (node (lf 140200551866551) (lf 14899871824) (lf 140200551866551) (lf 140200551866551)) (lf 1958115) (lf 3424615)) (node (node (lf 15637815465) (lf 101164599672846) (lf 15637815465) (lf 15637815465)) (lf 114362766885004) (lf 111830139851395718072385586) (lf 117659824472116))) (node (node (node (lf 1206988890464952330) (lf 138552827412566) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 6863008549520194945170) (lf 104463939911706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 104576584816600607743361050) (lf 14020088513050675216444)) (node (node (lf 2214797335) (lf 15235022880) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 108863462883376) (lf 101717107974297) (lf 101717107974297)) (lf 9076870067985174806694) (lf 3309881)) (node (node (lf 11476983971) (lf 7969669056758351577100) (lf 11476983971) (lf 11476983971)) (lf 178127595176005) (lf 16175177957) (lf 3252619)) (node (node (lf 33538124898341) (lf 7969669061156398088212) (lf 33538124898341) (lf 33538124898341)) (lf 16174948553) (lf 9224480056518695862450) (lf 131953610063926))) (node (node (node (lf 2214731789) (lf 139654083887216) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 999895885037305888) (lf 103916265447573) (lf 103916265447573)) (lf 123160269373654) (lf 1148555360443678910)) (node (node (lf 12416458905) (lf 1044959919931719728) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 118759604551736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136904835916005) (lf 3162439)) (node (node (lf 1026919682362613922) (lf 103363488743436) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 7047028807) (lf 17114734831) (lf 3383707)) (node (node (lf 8707709976289488486564) (lf 8560117993903508357140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981902380672499858) (lf 8523817079) (lf 138550948364346)))) (node (node (node (node (lf 106663500726410) (lf 136353804124246) (lf 106663500726410) (lf 106663500726410)) (node (lf 1071961176731369638) (lf 7674566193072293806102) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 8191327264458147414166) (lf 66527500640313)) (node (node (lf 1812127763) (lf 1022407285298987028) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 7010555471708161441828) (lf 101717107957911) (lf 101717107957911)) (lf 843875) (lf 3227925)) (node (node (lf 12684894349) (lf 16845930564) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 14899724350) (lf 12685107373) (lf 12685107373)) (lf 909411) (lf 3490139)) (node (node (lf 7046766629) (lf 6789122473134578204686) (lf 7046766629) (lf 7046766629)) (lf 1794251) (lf 1085498367650955440) (lf 138550008840236))) (node (node (node (lf 1812045835) (lf 131956697071716) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 10067083286) (lf 3691421747) (lf 3691421747)) (lf 136904298930329) (lf 1024123)) (node (node (lf 98966248267922) (lf 1044959918455324698) (lf 98966248267922) (lf 98966248267922)) (node (lf 9076653868811560468630) (lf 103365233573926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074085041039229092) (lf 3457325)) (node (node (lf 4228079631) (lf 1859676) (lf 4228079631) (lf 4228079631)) (node (lf 1597507) (lf 127557845188696) (lf 1597507) (lf 1597507)) (lf 1859787) (lf 3457387)) (node (node (lf 3020251147) (lf 104463134605326) (lf 3020251147) (lf 3020251147)) (lf 129756332327052) (lf 2007251) (lf 136351522422836))) (node (node (node (lf 1155211) (lf 131956025983066) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 127553684439066) (lf 31339638464533) (lf 31339638464533)) (lf 122610245001371) (lf 1139548161054703804)) (node (node (lf 3825410069) (lf 1022420480512458788) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280873) (lf 14899609648) (lf 136901614280873) (lf 136901614280873)) (lf 57731273498665) (lf 3473723)) (node (node (lf 1351717) (lf 6789122472035066576908) (lf 1351717) (lf 1351717)) (lf 6912925767) (lf 16980484325) (lf 3449251)) (node (node (lf 59926672416781) (lf 6789122476433113088020) (lf 59926672416781) (lf 59926672416781)) (lf 132506252353737) (lf 8121131061) (lf 117659958689846))) (node (node (node (lf 5436088337) (lf 1022401787203895308) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 7674674284960909033504) (lf 134702591025301) (lf 134702591025301)) (lf 139652943790294) (lf 3416479)) (node (node (lf 1269787) (lf 16845766704) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 999903583497863228) (lf 105016045559963) (lf 105016045559963)) (lf 132506789388489) (lf 3490127)) (node (node (lf 1324087979945549858) (lf 114358605185036) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 5973352521) (lf 2089199) (lf 3539327)) (node (node (lf 8707709976289488437388) (lf 8560136008302017871892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12618104419007622332438) (lf 8523800679) (lf 123157785346106)))) (node (node (node (node (lf 335897) (lf 126458467762266) (lf 335897) (lf 335897)) (node (lf 1071961176328683662) (lf 999895884366217238) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1777753) (lf 136905775456473)) (node (node (lf 14161191059) (lf 124804502618132) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 101166076067876) (lf 101717107859607) (lf 101717107859607)) (lf 1859747) (lf 3162391)) (node (node (lf 103364831690900) (lf 15235334214) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091053) (lf 108864805060676) (lf 16980091053) (lf 16980091053)) (lf 811051) (lf 3514795)) (node (node (lf 11342766245) (lf 7969714093854136991758) (lf 11342766245) (lf 11342766245)) (lf 14027415749) (lf 958515) (lf 117659824472116))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 6936696432321592819738) (lf 12550840499) (lf 12550840499)) (lf 1117012018962432152) (lf 2072827)) (node (node (lf 10256777044238889312274) (lf 1022418281220735008) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 66524279136281) (lf 114360350015526) (lf 66524279136281) (lf 66524279136281)) (lf 108203214782563847118798918) (lf 3260721)) (node (node (lf 15100813465) (lf 15571116136) (lf 15100813465) (lf 15100813465)) (lf 14161584323) (lf 1663147) (lf 3408241)) (node (node (lf 11611234443) (lf 122055320895502) (lf 11611234443) (lf 11611234443)) (lf 1504262754050588742) (lf 2023635) (lf 9150666023434607001652))) (node (node (node (lf 11611021453) (lf 131956428636256) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025196665124454420) (lf 8560027928508030550048) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1126020317460381850) (lf 1720444884832141422)) (node (node (lf 5973155865) (lf 16845668388) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424628740248) (lf 7969840217733447778360) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 66528037642341) (lf 3277117)) (node (node (lf 99517413499043) (lf 90169349013516) (lf 99517413499043) (lf 99517413499043)) (lf 126457260597442) (lf 16980484269) (lf 3375485)) (node (node (lf 97318390292645) (lf 7969714097152671875092) (lf 97318390292645) (lf 97318390292645)) (lf 6107619411) (lf 16980582645) (lf 1523770))) (node (node (node (lf 11879456911) (lf 1022420478901846028) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 999903581618815008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332555735073) (lf 3211529)) (node (node (lf 12550627467) (lf 16845832248) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 8560226102284798001212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136905372803273) (lf 3359063)) (node (node (lf 15503532199) (lf 5682272792713718054926) (lf 15503532199) (lf 15503532199)) (lf 14027399367) (lf 13577312605488510992432) (lf 1409068)) (node (node (lf 12819243175) (lf 114359142055956) (lf 12819243175) (lf 12819243175)) (lf 122610110881991) (lf 7986667575) (lf 1753174))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1966192) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 16040468623) (lf 6936669408524805292054) (lf 16040468623) (lf 16040468623)) (lf 135804250415255) (lf 17114783975)) (node (node (lf 11879587985) (lf 16845471756) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 118757993938976) (lf 34638441930791) (lf 34638441930791)) (lf 123710025113761) (lf 3178765)) (node (node (lf 10805797005) (lf 15235252284) (lf 10805797005) (lf 10805797005)) (node (lf 1548349) (lf 127555966140476) (lf 1548349) (lf 1548349)) (lf 9150634525732254580904) (lf 3277145)) (node (node (lf 1384489) (lf 5903651735997144842254) (lf 1384489) (lf 1384489)) (lf 15638012101) (lf 132507057856689) (lf 131952938975276))) (node (node (node (lf 1646737) (lf 125359358771296) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 103364159832086) (lf 11879686313) (lf 11879686313)) (lf 103972048137830297584074776) (lf 136904835801273)) (node (node (lf 14161240211) (lf 1022420479572934678) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 104464611000356) (lf 100617327796375) (lf 100617327796375)) (lf 107598678076771388835266596) (lf 3178789)) (node (node (lf 2214813711) (lf 15235416144) (lf 2214813711) (lf 2214813711)) (node (lf 8523341883) (lf 127556637229126) (lf 8523341883) (lf 8523341883)) (lf 2056429) (lf 3539301)) (node (node (lf 12416524453) (lf 999895883829346318) (lf 12416524453) (lf 12416524453)) (lf 15906513037) (lf 811091) (lf 136351522422836))) (node (node (node (lf 13624369291) (lf 139654620758136) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 6936804518712649908250) (lf 12282388627) (lf 12282388627)) (lf 12765696388745191374922) (lf 68726792364093)) (node (node (lf 117659959222418) (lf 1022431475360464928) (lf 117659959222418) (lf 117659959222418)) (node (lf 11511308765289750265880) (lf 103365904662576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 131407143297191) (lf 3424567)) (node (node (lf 11208532131) (lf 78074720927756) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 8389501029) (lf 3391859)) (node (node (lf 12550758539) (lf 5903633724897170210836) (lf 12550758539) (lf 12550758539)) (lf 62128917192777) (lf 1859795) (lf 123157516910646))) (node (node (node (lf 2214731791) (lf 138553766936676) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995733) (lf 8560036935707285307424) (lf 103915996995733) (lf 103915996995733)) (lf 140202833862871) (lf 140204310257855)) (node (node (lf 10805780629) (lf 1022418282294476848) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 107764488110136) (lf 33539064422427) (lf 33539064422427)) (lf 66528037642313) (lf 3227973)) (node (node (lf 125906229502117) (lf 6936804511016068513804) (lf 125906229502117) (lf 125906229502117)) (lf 4899528773) (lf 909415) (lf 3506557)) (node (node (lf 103915728511117) (lf 96766955749396) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 16443547829) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (node (lf 12819161231) (lf 6936696430122569564182) (lf 12819161231) (lf 12819161231)) (lf 122609976533143) (lf 16577781943)) (node (node (lf 1543675923) (lf 15234875406) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 14899478560) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709957996704) (lf 3326221)) (node (node (lf 12684845197) (lf 16845881406) (lf 12684845197) (lf 12684845197)) (node (lf 68723570810925) (lf 118760007204926) (lf 68723570810925) (lf 68723570810925)) (lf 893027) (lf 3391835)) (node (node (lf 7046766631) (lf 84671925010446) (lf 7046766631) (lf 7046766631)) (lf 1663051) (lf 1085498367919587504) (lf 119858310889516))) (node (node (node (lf 109962438312080) (lf 138553498501216) (lf 109962438312080) (lf 109962438312080)) (node (lf 16174686353) (lf 114359276273686) (lf 16174686353) (lf 16174686353)) (lf 136903762043081) (lf 9187586568371679461560)) (node (node (lf 151736094490645) (lf 1022405086678351898) (lf 151736094490645) (lf 151736094490645)) (node (lf 9076653869361651925158) (lf 14899511332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128108474179749) (lf 3227943)) (node (node (lf 4228128783) (lf 15235481688) (lf 4228128783) (lf 4228128783)) (node (lf 17114325179) (lf 127557308317776) (lf 17114325179) (lf 17114325179)) (lf 2056431) (lf 3506535)) (node (node (lf 15637881001) (lf 7674692289463813898254) (lf 15637881001) (lf 15637881001)) (lf 1062963874826322060) (lf 2023669) (lf 119858847760436))) (node (node (node (lf 147335631970314) (lf 123159932829786) (lf 147335631970314) (lf 147335631970314)) (node (lf 1482805) (lf 114359544709146) (lf 1482805) (lf 1482805)) (lf 12765696388194831515674) (lf 14020088513050138345532)) (node (node (lf 3825410071) (lf 16845635616) (lf 3825410071) (lf 3825410071)) (node (lf 136901614297269) (lf 114361021104176) (lf 136901614297269) (lf 136901614297269)) (lf 1908841) (lf 3359035)) (node (node (lf 12013854883) (lf 82472767504396) (lf 12013854883) (lf 12013854883)) (lf 15369543875) (lf 16980517101) (lf 3375481)) (node (node (lf 33538393350181) (lf 82473304375316) (lf 33538393350181) (lf 33538393350181)) (lf 16175079633) (lf 2007157) (lf 136351656640566))) (node (node (node (lf 3288473613) (lf 138555109113976) (lf 3288473613) (lf 3288473613)) (node (lf 134702859493557) (lf 96767761055776) (lf 134702859493557) (lf 134702859493557)) (lf 1144037465621479638) (lf 1148555360443547838)) (node (node (lf 14563942553) (lf 11811971120) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 12348784696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136905372803303) (lf 3211591)) (node (node (lf 1026919682631049378) (lf 104463000387596) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5436416069) (lf 1974511) (lf 3408255)) (node (node (lf 8707655931444491223180) (lf 101165002326036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761367) (lf 8121147495) (lf 139650460008506)))) (node (node (node (node (lf 204817) (lf 138552827412566) (lf 204817) (lf 204817)) (node (lf 1071953479747289230) (lf 7969714098252183502870) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 9076798002144061571222) (lf 13872496543863466164312)) (node (node (lf 10134659219) (lf 1022418280415428628) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 96768029491236) (lf 105015777091751) (lf 105015777091751)) (lf 1876195) (lf 3277077)) (node (node (lf 12684796045) (lf 1022431477910601798) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 127556100358206) (lf 16980091067) (lf 16980091067)) (lf 909387) (lf 3539291)) (node (node (lf 3825606697) (lf 6936696425724523053070) (lf 3825606697) (lf 3825606697)) (lf 1663115) (lf 1085497268139327664) (lf 100067638165556))) (node (node (node (lf 2885787659) (lf 136354743648356) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 1044957169407819798) (lf 3959857203) (lf 3959857203)) (lf 1117015867454570696) (lf 1040507)) (node (node (lf 1237015) (lf 1022407286104293408) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 999903582021468198) (lf 1515577) (lf 1515577)) (lf 9003074083391570215076) (lf 3522861)) (node (node (lf 4228046863) (lf 2056284) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 1818716) (lf 4765294659) (lf 4765294659)) (lf 1859755) (lf 3539307)) (node (node (lf 1417387) (lf 107761669537806) (lf 1417387) (lf 1417387)) (lf 5436399631) (lf 2007219) (lf 138550545711156))) (node (node (node (lf 11610988683) (lf 136354072559706) (lf 11610988683) (lf 11610988683)) (node (lf 33538661720085) (lf 6125057710773940551712) (lf 33538661720085) (lf 33538661720085)) (lf 1126021967331868874) (lf 139105000128700)) (node (node (lf 5972893717) (lf 1022431475628900388) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280857) (lf 127555160834096) (lf 136901614280857) (lf 136901614280857)) (lf 66528037642343) (lf 3506491)) (node (node (lf 55528894341157) (lf 7674566187574735667212) (lf 55528894341157) (lf 55528894341157)) (lf 12027736550504451858498) (lf 1941733) (lf 3473785)) (node (node (lf 33538124849165) (lf 6936696429023057936404) (lf 33538124849165) (lf 33538124849165)) (lf 132506252353681) (lf 8389566565) (lf 126456051843126))) (node (node (node (lf 5436219409) (lf 1022407284762116108) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 7969822190140798730272) (lf 103915996881045) (lf 103915996881045)) (lf 1843297) (lf 3514795)) (node (node (lf 6107389979) (lf 1022420481854636088) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 104466221613116) (lf 103916399648923) (lf 103916399648923)) (lf 132506789388457) (lf 3244369)) (node (node (lf 1324114368224616482) (lf 14899314700) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 7047094345) (lf 1974385) (lf 98967589650476)) (node (node (lf 11879669927) (lf 103364025614356) (lf 11879669927) (lf 11879669927)) (lf 122610110882003) (lf 8523800663) (lf 131953878499386)))) (node (node (node (node (lf 598057) (lf 131956025983066) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 96767089967126) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 136905775325369)) (node (node (lf 10403111059) (lf 1044959918052671508) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 7010609514903689986084) (lf 135802102669479) (lf 135802102669479)) (lf 1876069) (lf 3227927)) (node (node (lf 103364831690892) (lf 16845946950) (lf 103364831690892) (lf 103364831690892)) (node (lf 1135011022429913260) (lf 127556503011396) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 614443) (lf 3375461)) (node (node (lf 11879653543) (lf 999887087736193038) (lf 11879653543) (lf 11879653543)) (lf 14027415693) (lf 1007735) (lf 119858847760436))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 7010483408616565243930) (lf 12148170915) (lf 12148170915)) (lf 9150593986187843141784) (lf 2089211)) (node (node (lf 100065759912082) (lf 1022420480244023328) (lf 100065759912082) (lf 100065759912082)) (node (lf 66524279119913) (lf 118758396592166) (lf 66524279119913) (lf 66524279119913)) (lf 108203214782563297027211302) (lf 3309873)) (node (node (lf 15100813457) (lf 5534662810227242549260) (lf 15100813457) (lf 15100813457)) (lf 13624729795) (lf 9224444023323630321834) (lf 3441009)) (node (node (lf 1400995) (lf 9530212366) (lf 1400995) (lf 1400995)) (lf 1504262754050588686) (lf 2023603) (lf 102266795671606))) (node (node (node (lf 1417357) (lf 136354475212896) (lf 1417357) (lf 1417357)) (node (lf 103916265447603) (lf 90170691190816) (lf 103916265447603) (lf 103916265447603)) (lf 9224371956382669815962) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 1022413883576811558) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628641944) (lf 8560136028093227171896) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 62129454227529) (lf 3350935)) (node (node (lf 125905692565667) (lf 91268860657676) (lf 125905692565667) (lf 125905692565667)) (lf 1035945575462789314) (lf 1941677) (lf 3391869)) (node (node (lf 103915460059301) (lf 87970862596116) (lf 103915460059301) (lf 103915460059301)) (lf 6107586627) (lf 16712114405) (lf 117660227125306))) (node (node (node (lf 14026940559) (lf 1022421578413490188) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 104464342564896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287299617) (lf 3227913)) (node (node (lf 14698111115) (lf 1022435875286089788) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 114361826410556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803241) (lf 3490135)) (node (node (lf 12282290339) (lf 5903633721598635327502) (lf 12282290339) (lf 12282290339)) (lf 14564270279) (lf 13577312605488510795824) (lf 117659287601196)) (node (node (lf 11879637135) (lf 9932865556) (lf 11879637135) (lf 11879637135)) (lf 135804653084887) (lf 17114800375) (lf 1785946))))))
set_option maxRecDepth 524288 in
private def p20523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23741a98191122a0dc4340c6810041311e62180ad188b1c0c349c75b0d25310e1b88428988300840268c3f980a19f261ec7050e9a30ee351813a985f0f4c27f8c3b0c8218fc0178431185d2e6607280be8d132e643444c3b886a30e61eb802e986f01fc10c46c78eaa1b1a3a4c7550e9216b261ac74d0e0930ce31f853b0a5e190c1998214985708bc0174c058eb61a2247ec0ef184d08c661885b90a5e16c42c7858d0c5630ac6024059986216e429785b111fa0164279858f0b1a30143154059986214bc02c8231035613fc2c74c318b7214bc2d884fd0b1a306e1c48628846323f460d8c331072190c485802f046230c2619c8fd183614ec29786430b2620e4485802f010a07c4618c7e5061a1e125b7c089005d016647e8c1b0b7216c431584ff09fa242c02c86430fc9016641c853b061a1e14017823100b207c247ecc1b0b8a16e432185b1185613cc4858b6f0c5a23f4075827d1146094c3d14b6f89e620e42798b6e985716e42d8862901e218aa5b7cb6f06161f92613c087005d306e2d885b9184e18ac27e84ff183620e42978c311856164c0178083185130c62d885b9184e18b421a84311861214623088509863190431f8c2f88d624ea354c02102b21aa433e4c27983620e42978c270b2630ae49b8c2f08c230aa617c64110a11a0634080ad0e721a5a616c429174300845d0870698570f3c42c4c27984e189c4988c1b0b1630ac08a8937119e124423d88589857309c2c58c298a720ec2613c5b90a5e16c42c7858d0c5230960458389184703c40d5802e984318fc32183329837170429786430b6213cc60d858f096a078418f4c1f80fe00ba60ec0f1005d306e2e085b90bc213cc315826b096930660d9830d05d9305e115856f0431302e1768c0b089d305604f8c1381c60302608cbf508ba14fc1f583e9037a303e0dc801486030c541804c0d849609245e34bd38c7e15d45e94c0b8db21b8438b4c098c7e181c2b8866c97af18ec1928bd697cf021c0a04bb797ce19b2398c5210af62edc39846f58e3a1bd2603c0f1180b06ac601c08b005d300637086d8975718ec1928baa8ed718ec11c832305d1197e3b586cf0c6e197c2d282e888330f0c20c4bff96ba1d725fec63b01ee112a5fdc02d04652fe62fa85650cb92fde03e806097eb14d42e3845c97e70d5425e4bc18e362f025f8c50317df06ac1704bc9870e00ba5a0c4cf0b192cfe3218b3f06062d04124824b17912d6632186570cb216dc5ac4bed9742008259fc6430a7a07140e38b3e97d71a8c364c74d0d911b3638c86cc97d3190c197867097cf16fc17e4be58ac2197239ac7350a412f8e2b6866a8ebf182433546758cea1d7a33cc6790eba192a5f0c1c10a7d2f7e5e3853e97b7157c5ed4bdd83760c545edc05f03e11c363b6870c978318e422584490a2e2f02331c6370cc52f662b4866297af17e4330471b8c6a1dac3b786790cea1d743878bd68cef19dc38d4ba380422e8c1644bd788961124288859b0c9110ee04f80c6886f10dc015843a8833087c2bf4415883216f420a4bd58c6e17d42b2865e897f125425f4bd3865e19b25e8c3310cd92f3e33c87310a411c5633b8714979b18dc223864916a31d7433c870d0ed62d42223c3910ad218dc2cc859b0cba2d6c2234bcb8ec21c3a5e4c39b073200525e3c397072600525e2c65d16b72d6c3874bc3808e0d0c05380149783168c32e4bbf8936127400a4bbd8bee19725ddc55b0cb12ee65a1873a976f1db439d4bb58c6e197a5d9c4970ab229725d8cba90ed52ebe3aa872c85bb0b742904bad80be07ca5d5c23905d1197631b865c97531db43ae4ba78ae606125d2c09701690b1e163802117471b2c5d0c7390d012e7e12385cd01460ac25cec33906b92e6e0ce814702d90a0e14c82d884f309e42db828297331d6c3504b9787c611625cac09d013617325c9c23d05f92e4605f861101812e3e11d82b0967b183c59e44138b7e172c2094b8d87ee0ffc2e64b8b814e114c1f64b8981d200ba263c499098e14fa5c3c14702d52e1652e853f0c82040a5c1c33f06b50d8e1b1836114cf0dec1be83aa94bb190c0dd853e94af295c533818914b9295e0c7819514ad2e060d0802e96ff15d419949d78216043c4eb4b7d88aa14fa5bdc1b70abe10361ca853e8813103420485cc96f30e040174b77952215e454241e783ce08ca5bac10502120a025b9c26b05b12dc6088811505011aa63ad86a896d706745b54b6f85ae13cc3d14b6d81da05025b5c14703091bb63ac86ec96d30f2c0174b678c6a2d9422582eb0e1a167433c875d0ca12d9631a86cf0dae19e433b875d0e2a1124225859b0a221942332c6370bf20ca43324b63871600ba5b0c7490eaa1b4a5afc02308712d763b686ce96b719d43b74b598a560bf25abc49709652d5630885cc96a719041ca845c96a318dc2b483910cba168c2234b4f870a18a25a6c0f705e12d2e1a78014968b17642a5830f0c951cce31b8b4a8da318dc5a286790eba1ccc36886750ede2d2e33086630b321434325473385d616743994b498ede2d1e3b086d0968b18dc367876b05d61694330473385da144c325430183760c0216ec7610e650b6e16e802905b52d0e3b6876a968311742e58302967f11741f483eb00292cf624c8573030613321b1c33f06c5140e011802904651406280802d0a05) (ReplayFast.packedGroup 6 0x19523a2c60b0aea1d1266dc2cf0c5933660db81f099af06dc29f4cd580da0142669c0f705dd33460ab8258999f0c4c666c23d1925332e1898b9285ff0c4c17f4cc9847a071c5c94cc785ee1732662c6bb0d920b22661c64917621982660c5e716ad32d62ec854b196932fe01d8014997b180426646658ad2199265dc0df017d32e60b384b4996f18342654cb5861e194217fc23d05fd32ce38d8660996306cc186876a995f17444354cad805a00a422045ad8b5a0fca655c53d03e132a607280c48ea715d40e08752994f04041994ca581de11040138140994703b416f4ca1847a09f237ac3150de907a60f4853e993f038405f4c9d8aae0d4a64dc101167d32661ca8c86992f04045a94c95847a1732649c1c1060532462a385d70c91323e0ae81ec991b03b40174c8b872a115a644c6070ae219aa643c55f00be0ec2642cbb10c95320e2b984c88dff0ce41ad45ad8dfe16b2640c5710c0e0dfc1c684c898ff15c430384cd0992068c2854c7d827e124263dc7670c9131e61a486df004115562aa85e30ca51bf637e874e896713e425943518aae0d445ab4c77856e09ea63ac0e3017d31ce2ee8bb68e5f06bc282472b8ba6134c30c46f583760c0a1fac31306050f061c883dd0e561cbc5e586f50dfe113c1e0813107e931c610c821b037e0612637c1c105f931b619386d90e1d31ae34186bf044931a62f0827c98cf02f434e867a987f00fc5fb4c19807e0182608c575181717fc3354bf38aea1d7a338c5750ce12f4611b82f08903049c2404bb78ab6194a5d6c9a1025a26125c5c1a502e12dce0d68504969b027c05f49d788c60f8c22b48a3883e185a3b6cabf09762c8a3b0c33906bd1d6e3208c108eb318ec60544b3892e12ca3aac5fb17e51d4e31f8bb68e9b18ec5a6474b8b7a30fa3a2c63f17a11d0e0d588a28e8318ec60c428381c60a0a39cc55f17591cde08389d68e530fdc5c54721834e2dca0f3c08303cd0bb631d82ec8947124c25144bd892a12f2330c6370cc11c763b087208d0b1db434246fd8eda1ca237cc76d0df91ba639c86e88d1b1ce434646bd8e721af2373c7390df11b863a686e68d5f1d34357469f8e9a1a7a34ac74d0d291ade37086b68dff1c7437f47358e861cd2391c7430e811c663aa87528d871d5436146eb8eaa1c8a36fc6df0dd51c2e36f870a8df71b7c37d46bf8e321afa358c7190d611aae38c86aa8dcb1d6c37240078eb2001a356c7590d5916b63a585ac8d0b1d142d645218e6e1482010c68500411a0e34180208cfb19f4010467b8cf6008262ac155094d1b6636c86e10eea2ed2387c32701ee0bac2d5863705da147c2d28519176a1dbc3b0870f089d2f6631b8bd885d318ec17442f18c760bc2175c63b05d50bbe31d82ee8c9318d432446518c6a1942327c6350c9d112e31c844a889f18e422744498c721122226c6390899129624984a4894f124c2534c318936315260bc63f18611cb631f872c97bb157c5ee40598c7a0162180c64306012fd60db8c1697c718fc5f14be98aea2fa23afc63f0ebd2eee31e8bba972f19045cb4b938c862e4a5c3c19d170d19be31f866e8cdb18fc33646718c7e19c2335c63f0cd5116e320845a88b3190422c43058c860c1222fc64108bd115e320845688bb190422e46578c7a195a0a9c49d02a50d1624d8344899b126426644b5892e12d2265c4990995132624c84c885fb190c17e42ff8c860bfa181c64306052d1631a8b44896f125c25b46598c7a196232ac63d0ca9194e31e86528ff718d43fd495d8c822fd2339c1d3039e2572003c673000d319605d8812838f14dc0e381c50b9a0f9e1f283e70029318e53d8aff08fe2c02623c0d7188d318603f8c5a98bf0cfc1ae4c5d8b6616ec3144c5b808601823fdc6390c761fea62cc5df09e618a25a7c54902ae0762259c5df169e12ca319c603082e16d431646318c6216bc3194c57922a124262ac37f070a0d1248ac4331229314e07280e30c5931462df85b7189f18a431580f105b1313641f8355102d19e631a867898972d0c38f4c4982ae2a9a32fc6350cbd30fe2da83fb0c5930ce2eb85470c9718d43254c318bfe1cb2617c5ff17a51b1636286b58e861ad25d4caa513ee0954570464d8c6a1932379c4ef0ad6163a32fc64b1752197a367c7430de519e633c86ce984f0fe42e64b61849a1732498c2590e4b1c943a186c4925306dc0f746b38e461d54359491f8a66164a486c375112123765b085ac919f055c46a48a983122392448cc3f0041221e0108c3f00a11cb62b6866c8de31cb43aa86f08e0b1d0c392467f91ea23740e888868b730ca43df42d38e9a19fc01042318e461d543b140598b6216e4618823109fe14bc02c8593121a13bc2bb86131252233c03a891f0c5a24c406d847f0e0a0d84448807d005e038c16988a88e0b24a4498837507de109c382874d0dee0f2248fc91f086200bc03e889107fa24ea48fc6410c7e0d84448807d005e24ec21a846a921b23f4451862c8d3b1d6434e48a98c8218fc3218475066622a4096890c922b10d401748a381da309a3a3c7610e8e16b2448c929123e0edc448405980b208c461883d3114522b6456877b06161dda456c30d061e1e62451c5b90b6230bc316858b09de13fc24f88f5126200bc5c480c905ae03b407182d31146233c456808f00e630cc0c28b9b0026)) (q (ReplayFast.packedGroup 6 0x37ea712c38706a536be0b48daf02d9388e0788627071a10f2710c38106b5387e1c284389c3b01c40274e1b80e2386601a804e9c2f06bc0174e1581de384e03d81409c2302040a04e0f83420b62706c07b00c1382e279854d0b1d38266b480c09c0f0a9415585cc9c0b03940604e0386fe0d6a700c6a1027537fe04b80c085370a6c14985cc9bfb182c3374dfb835e0b826fcc389091210fa139c5e1047a2e320a5c14b0499098613982610b9937de0118027088137d66b48de69be70cdc63c4275816a098c13a85cc9be310046f6469f811e1a5434f80ab017a093c142824c9bdf0e2407284010871349e1c38d26849306741244ded81ca33a2377c081005d081e1a486e50ddd07ee0fd82070a7d37ae0488d5c9bd300a401584c50a1134be1c38d2e973712b45cd4de781ca10040604de58d061b341614de38026003c1a9802b01693786013802506a6004c0b64ddf8122311606b80ad188a108a6eec40b014603025b1c09f17312d7e0138b5e91ef15441d946ff86f61bfa469c08b16c5225e1b88bec8fa700fc5df45b98b721fbc19187d28b730c9c2dc4895912a234c47b8257112d2236033888c9bb7224c06b88c89bb3094c06a80aa91a3135c41948a991a222a446d489b81b6034c44d4dd7806a013244acdd71132094444a4dd784a6095446a4d0785b6341c16f48d1832a063c468488380da01d444148e59bae23b40c588e49baf06640c788de9b970dfc6e54dd58122311a6e9c7350daa0bba5dcc02500460b82432c02b005a0b823dec54117711eee43284d110791ee63dd87b909a21ef26e0c497093a3702360cb5d0d81230e25088c291f724f4497861511f537461c685069247248c23f847d1255248e491847b1241373e24b849d035205b26e6c49709360d4a6e5c49909360ff41af4dc98712353c1ec4dc787060d4a6e2cb9b0429370e27e858c983716ec2d9838b183537060d3816c9b7f08ac2c74dbd807a2efa6ddc497093200ac01485049b731c5c60082ea9b6f0e2c2c58db581160f626d9c0ff01f600526d8c5610bda2ed265cc5e719712e865d084229b5f15645ab4dad86720d4a6d5c6e90e0d36a66b480c69b4f06840c24ba581be2e92124c14702d1071612481c505f936962ab834f096d368e2af81f28947174c2514da18106022c1d74d9f8aa20f4c04083b08b1316242c1853e8ecf0e5422d475587ba113a33bc54b0b2f321432e45958b2e148c2ca44958aa20f3c2c64481892a1d52225c0e101810efe1e283910ac6150c23086490eca1d743b386cf0e1a19dc1df84810895137e0ca84de9b3b038c0624b3f88a62cfa61dc2d31875338e3028ce29b37137430b4ce38c86338a6ccc46319151ae60378221009a301435c46fd8c2e1bf425e4d97976a14641744d9584860bf26c9c56d0ebd3646232866a9b1f06a40b84d8d8c7e182c6c5c23b0b9936260d982e8977315842f684dd17722ed26c3c347076531de3b987710e0a1c64252861902aa31da6c2c5bf04f535e66bc87728e3b1c7439e4d0d9a1a1dc2251c4dd0945360e38e87509b0303bc6bfc089028135f65a18bb49af70904058827c89f3155c1d583b316ae021427d84f9005d35e6391857c971f18141678b8e9aef1764185864a98ab0d1c62a4d7581d610e26b9c1011ae30f8c5a94cb98ab232e2664c64319912ee65dc857a8f2b35b407280c117320fec1528d6a8f231e443c784610f2935be27f802e9adb02840518d6b8c4218742e640c3818635a605180a10b9934b60728d2c9acf148c29883ae997b141465e850a876b0ed429483ac9acb08fc12282d89ac709240e283029ac302ac6afc2c30d9a1a626aec367066e02b46a383489ab712ec0bb41758d5a05d2260c4c106b93566295853d0761355e60286e5009a0d340e4849f02e1007600f801d003230f661e84228d7f09c405a46a98a9a141a353c381098a0d72111c6830d7e088a26fc1450d5205dc35686a70cf6137c0ac4d5586921b7c3474d538a123546014843e9a9f008c21f476d8eda2cd26a6c08507b1000e00181749a97351c0564d498a4614c41d847938f26107c3c64cd78abe335a6a3c6df0d353516077843e9a8715e459d46a989b213443544d41805a00941ec4d178476345a307c60f0ae6060c2654d3f873e0e9c29f4d3d8326033c5f64d3b8d3e02f269cc0a50b9934de008835a9a6b023c0564d33829605b2698c4ad02d934be257850a9a5b10140604d2b85420a542e64d2999e602b2693c4af06a5349604880ac9a47103c1ad4d2186721d8427683529a3f12ac1a94079807601e40304d1d976a346e5a482e89a3307c40f981a502d9345e30282ae9a2b11846594d13810e2db2688c8ad0f52343e3c583090fd9214e41f885b08c2214a686c7190c31342e2868bb48b4b16941744d0986ea2492683c0e90501238e48c88e3097624b2682c2990189340e14c80e305bd340605480148ec30dec3b04cff8e321dc267ec1e302d533ee321824316a933c61218cf099f30384062499982622662665c1c1199533de0ca8bec99eb17443264cf38d1a1a5a678c32b19df07041824ceb97da33aa676c5ed0cc11d4e197875299d71c1c2124cdb8c0a336a674c09f018131a61678c6899cf06ec18a82fc99cb0c9c3f44ce38486173266dc5e119b533861c6850a99bf055c2ed84a498d308ec6344cdd8bca) (q (ReplayFast.packedGroup 6 0x972360c2370366055c17786c104b933ee1f18cfa9e2b0c5c78a4f3196ba1c7a797c3e319153cb63b78b471b113cae275858e9e5315bc32085511da13c9e29981f096af15345ab42af82fe0aba723c5690a96391a685cd0b0c913a3e7468e8f08ad3c9607f839b08bd3c8e0bf8e9a8cbb15a432e4f218a662f6a78fc4d319bd3c762a087349e370474091803d0205091e12282469e3301e410b4e95836e3a5278bcb01160e18545704be38c1211a45f145a98a9e194a132c2650b990b765a385a905b93c5632b85b50b6e0404181853d08b935f66be875c9e2719042b78b7a9b2f1b4c3b88d969e230c4c7274f0f8ade2f82786c03300ca0132740c56f1d0110561c084149e1716d420d4f09872a392a518c63f0aea2dea4ddca87137604ac5184f078ab63c0a782c3cd06a53c0e18b86588ebf11a43af4f018c1619b277fc3191df13b461ca8b5312ba0fa41f58ed10a7d3bf611e8efb86263bca77cc22b1cb306dc5ed415d863208f40dd8e590e7205746074ef781de050277ac1b70e713b0e73c838d1d853bce1978c6e9de308ec05982cd04f913262b884c89ddf0fac5a94eed828e07ba775c3cf1dd31544773c3950761071e30881c69d6b0ec475a83b29dcb180c2f0823d038e0fd2771ce610b9916a628e85a905d13b8630285e1059e18ba1fac23d07e93b7e1bb82d29dbb16d422e470786e21c1a76dc60109911abe35781789db314f40f74ed782023a2276ac31319353b4e2ab8b568bdf135c2f786188afb158c2be4b618022004c5b04ed1838606fc00a4ecf8632017c6ac8bda9d9b0f8c2e64247848e0052765c51f05d9361e1c78d869d930d4c1da4ec783060aba66ec55b19b93b160158ec38052142a760c4a30e3b1c742bd4ebf8a361d226d1c05f1d72368a75ec5710c0e132a75dc63b0e221c5c3a48c010a3a0bc21e0c3550782120275cc319027a02cc7554da38a6635246d1816316d107ce294853d03e53ade081809902453ad61e583529d6700440814eb19a72040a206c55108193abe0ae81f29d5b027c7204eab80be048a25ac02500460b7a1d4c5e709690e861d083a90a7d33be1978cee9d53390405f80b304f93a9e2918ea58a620eaa751c1ab05bd3a861c283529697180426544b58aae2d5c5a584b49c9f0cac7274e9f899e055425a4e9d81d602d21a1c34307d93a6e10a8bf70439104e2098b9908353a660068060897f159c1aa83c1097d2f3e00683ec969705845a5473b979e1cea73fc5530b2536162d78d84991f06e46474c138e0a1c8c25281cf0af90ad60c18e7f056a0abc0088c129d2f07045c94bf388ce2fca74ac56f0456154c2c781ed099e0554749c5470bae1292748ce8d1b66116422d83eb1d1f0e6c00a4e8d87d20e6422b4e8b872a017c2af83b29a0f341c13d4e89847a1bd262ac3cf00be35641da8c550e712da61e88b689d0f192c5ff876a9d0b06ec0f64d0d89ba34346d84dd38c76374a6bcc5610a8236c426e8d789d0717fc3364e81836e154c29f451781ee198c33085190a2e168c3ac4e7f967a38843074d998c962ec43324d1987c63662642c55f1a3130e66428bb487ab0f5461c4d89846e0c246c448d189ba234273ec2b90be6186234fc0cb0d3d35be27e8d6e89f3177c27c4e6d8a7239f2715c3711c5537ce1b38df284eb03a413a4d6181aa35820e3c643038d1b662fc86d882cf0c640b34dab86d636aa139c64304e5391e2f68e469aa70e346a94e6786f2399a6adc18f1ab534861c38d208e5717bc3954dff835239b266ec31b19b934c60d48d309bf303bc6fc40df81be37fa6f7c4831bdd34be0d48d2e9c53068c71444a38a82128a35fc0e90d7d13061c084c09a2f0b3c68b44818ace1202691c37d1a45347e1c38d1e99fb069467e4d0581c63412394c33d0e51079e0d581e69b5b0dec6d64c5f86fa317a02cc52700b12e761bd8b9c8db30c9436c8baa9cfb34e402381029cc309047304c0f978e303407c83028eb7017c24b83950eb60ecc29f80fb01fe0d3c6074cd98456336273dc31d0cb136962ff8be282cf179c0b387391b4a06f40dc8015048202c41404d1d8a1a144c68e4e79871a11026d5c0d1066e0fc41a58dab0849397623c8e5c9c6f38dc1a94e77871210f273ac0d105a533060b48cc102d539ce01680270ade08ca738c5df096939be03f8c189cdb12bc0b64e6b8122035c0564e6981ba0b4a733c0dd0c2a10a2344c6890275399663f85009cc703bc0448bc891a706b44694045808e011429f4e61847e005272fc5510a7d2dbe0708b6e9cbb0dbc715ce2b0691396e304872c992b190c64a4e598dea297472bc0fd01f22efa72ac5b50b7a18b26a7c37d06b9167e31f85750cd616ec29f421b804e353a109c21b0a66084a290c5a10b3e1482729c45b08ba0f8c2394e51993a0ec21d6c3ad0762155c6d64e4f848631ba726c07b1831392e1f1846908ad39262a881ad0b162f241d54e478ba2165a69ac0cb1a6939165c88ddd0b99390e20780c09c83038c14c80be8e0f2fb438384269c7f301470c4e3d8a9a12d269cc0a71a7138e60198e389c7700a401281409c7301940274e378aae12d271ac36f17d938ce30f8625172938c62438140912300d403888911c3938be03f806083eb0e3471641eb83d614ac0fa4e2d81de1bba715cdab084538a626281849c4f03c416f4dfb81e2) (ReplayFast.packedGroup 6 0x1cfc38c84a71e121fc23a0c3dd01ee113a388c7110ffe001c2f287dd01ee0e442f085cf0e82119c3fe85f107ba113c75d87450f811d062d780070aea19aa388c711000d1bf62f287dc8d770c343a08bff186519966448f4a858717c41aa85670585179677e8006894f17c44514007800e20321efc55319b10e3e2a883cf072a0eaa194c53d07550b0e26986fc83b7201c77f877c83b3076c03781d885232cb42448a8e84df03d466741cd883a0f0c24841b581b204ec5f582c2800f17842f685e70b9e3d4c0e68007036a09bc40383270bda0a446bc8d0d0f7a03740cb807706ea0b4c35d426f8b9e179c2f083291ea6001c1378705039a151c183877d18aa2002137c5ed02bb1dcc0ae41cd800e17847a985e70bda0c340dacc330eba2d0c0aec3270cc1001e3ee85e5101617842f385470652173c189826f0ee61dbc5e586751866200464d87ff02ba1df433280f5000e201c2b08c12800f070438283130bce151c31b85e10926173c2d985511b060e3c607844f028615a41ef83e10e6a07340da84a7000e3a4a332c5b7192509be2f085ed17f21984332832104dd0ca674a83291ea611842da8cc3992e1ffa194ce951ea617842f685e70b9e151c6488cc30eba0c841948b4317f209be2db8c6f0f8209bc40242918bda3ccc67f82909d2b179c7a887730ede1c1433a8f53192230cc3ee83070bc217b42f38327061a0aec4038e950ef93d4e2f2880a9ea31784331c5ed0cb916965d886628a33198c33085190b49217e230885e9e9f0f3c2484f4d804e00ac0a04f4b8a022cea743c5610cc517f60d9830d1d0d16b631d8239017617f42d643c18bf60f02763c0f5089d17862f088088bcf179c4014eb18ade10320aec55f02b909be1378eb08a170e040d4850a9d6316dc2d78ec68b0f161c29f415d9b460572388c5b50b5e11943888d909c1715446c148d18aea19b2435c3891b6921a641084dd1035218e431886b09a621a23ddc8d10f75345640184dd101131ee2ef856d0bfe12ca603c12f137d0d7e1bf835e896715342798e0b18b212cc2c68c070c552f060228eb08e3733cc69a450d8e362f0468a86630e2a16642868c7a9e9300fc0814f47879e0ed270bc38b1c2d3d0e4e1812b14713cf62a78f0e8bef17dc5f24f2182a2093278fc0c5017e180c6b44f0f8bba194a752c62507f6173273ec083046539ee2388b36996b32d418781571e7a1d8a118ce9304623242355c5510d55392604786808f570c2c3d54517864e145a6c9c5491e3d1c9624b87249b07190c787440d8c82103266fc5f70cc131de2a48cde8ba7174c63b49318a92337c0ab893097b715442c74bd782b22032395c54909a6337c6c1872a96ff034c340474788ca1c5c32987470b5e14c46c8471788ca148c29484579b2216f422b47118a62115a2aec55d1cf5132630384c88e1f0f3c1d883b51a920e4c71284948d570f3c2c9451d8e221c5c3a48c010a3a0bba32cc385087919262a8858d1c92164a147c3cf1e72122c09e828e8c8f0f3c79c848b04b623f22f9c54b0c9115fe3358b7f0cdd145605d8a2a864b119464542bd8c823c820d8c563078a15ea0bbc4671b2505665eb81b102ee17940ac8656836306c43b78b47064a0af2178c54f0cb10af63be8d890f3506c60bb855d02b219620bbc80b0e1e1df440585d10be60c943b9870502b239f40b381b11006151c15e880102ee315440341b18ffe059c35585d10ee61c8c38281590be619041ca8e8b193214541a383c30706191c6e6835307d20bc40d885190e722f6c0aa821f0b12129c2bf88349cfb202c3558dbf86161e6a426c41f109936c65778aeb08fa29e26cdc5530ade36fa6cbc56f0b1d2dee32084990ae62dea28ac325047214541ed82f10a26330a15ec46119850aee6d887710e321ef423c829082ef0c946d887710e321dcc38285f3047218ec24985d31af234343de84a305221d2403b82bd05760dc41ee8ba0800f001c0bb470f861a1aaa36cc53107651b1e2ea8e7c8d3318ec0d985450e690a462e98d9a851f10f412dc551079e0e341c28ea5092905de37184e30691056618381770d561b640ac8f430f5105661838325047217cc6cb87190d8e1b0c15c85d51cfa096c12c8291051e063c0ac86991a6905660a281588a2f1c3c5a485168db30c1c36c4f4386321e2a5aec56f042d1aae2f985d116b905de192865b0c260b8c1428f43049e0ae416d833315c9056635886ab02ee1cac0ac4f4386361e6a36cc1b30ad21b6268ec1b31e852d7611c83251a3a192c5ae8baa9e8b06dc10b4f438ac21b627a0c5290a62163a0f2c48d1cee123a0eec1dd03ca14fa79fc0991d393ce61e7848e8d771aec1104f2b80aa0e5c1d84d7d8a76086261cc557178e00541a783aa9757347461c4b5d8eba14645ae8baa8e8f3ce432946518aa6163a324c30d19622ffc328456b8ad63caa28ac7470a1e14546be86489d8313747604f219e421d6a777c0c708763bba609c4dd18253cf636182589e77150c3244f2d9e5a36c279cc5b508ad0bc6192823908ba03d417886609e6f16bc3964f3580f239bc1d84f2b8a9a3caa685c0f516a5237618b8b5885e32d24178474d8a3e146c46e874c8e8f18d43a387490ede1d8c6854ebb864608e407b8eba9e6717b45f24b5b96b62ef2392c4990a0224f2359c6b3169d09760ab8cdf0e4a)))) (q (q (ReplayFast.packedGroup 6 0x1ace63b83090d6521c630880070476129a419c327046e0c2c5d541b5832e06d20a2c25513e9005e3e980170076044446640178fa600ec4198107021e005c45d806900f2222200bc03b117e224c3e98195068e172424b849d0b6633f400b88b70502051444448338b8e17240548195068e19e45df414584ae01ac3d988c70b16230a00bc49d0fa6125c67e803b002e00642e385c9106602a40838203028920ce24e849b197d1f4e0ca83470b2314d429283b283c30e2421c403b80da019c01d888310e207844398e6f024a21d20f0c06d0076019c43887d3007601b42c8806710e207fc43c88830b1622146a78881097614dc2e4849910ea078443e83030fce0b94101887e83c300ec036859100ce21c40ff88791106162c4428d4f110212ec0ca84970932078443b84a1106500ee033888f00762fdc2c8458b8716162a454c001069116462c880791ebd22966798e18911b02bc3498e00832b244c74a81949117125c24e88e519fa22a243dce3f0cf921761e98ecc8f7314b429b8499093a06840c28b81052e022c61b425d8bb609720cac913092e126c71289131eb206522c8c07300da21ea0cac7b9027212443dc88a5111a244c46288c11a12248c47d8195125a236c47680db032230ea0cac52d0a4a23ec2c88913118a230445287b91a12248c6e6837b10ba2234445892111ae036c0ca488b8af2222c1db88e891f7149448988c511f614b46e680270b1a08ca47cc8ad105d21763dc892310b923160168dcc918314d424b849d190e05aa45cc0d911f106560ca8c3a911b01d444648a5914a244a42cc85b09a62162452c8c51b9905d601d803f0241051646088b703fe22e40a2808d1126171c2e488a501520a340878175117e1a446ad48fb8a6a321a3dcc7b911f52e260d78b8891f723ec489492581ce050247dcdcd111e231603c8e4a8f73244c29685350b92125c2928499093a126c2d98b9d118a37347128e95005a0e0c4928ec11d6a125462e8d01190e04540b5828110ca23ec44a87b89d83244c7a68dcc9cd315047604925924a0edc48d493d81023bda462c499173a23141db893c9a0304446804e49819639226d3c0e10281162e24b84990b152dce1b58e68927b3d64463458b8b162dca493c29d1b4d23c649e88f1124d3dbe0708ce89b7b027c6de4f6d8a6a149408883b29ed7025c5df4f69812e379a6adc257015500166ad84bb000a0d5a7b3c06300c1353e24c849b1a9d3d960c7867c9ec703bc5f34f619036055c3c04f5f80ce01cc4454d0d834634327aec5bb0b66360c3154d978b76125c24c85b31b2e18aa16fc02b005a0b7a7adc02b005a0b627abcf5711893426684837906ee2482684cd0912593d661c18dcc9eaf22e425d88ca9b4f126424e8da69187230c4654f1d8a6e172478e4f3198ee3cc46c44f55835e3432680c5350a4a0ec23d5c7ab0fdd014e2e385370b92149424e849b03de045c029810f1a013d4e1c686ea9ea312246c04f4b8b7616cc31648cf861e233a78ece570605230e46188b68cf314d42928678997b0e3465e4db3893a126c6d941b580e606d277ac5250b66194a771c5350a4a0eaa766c49709323b2e01380250a0936ce6d9895c9d2b0e146e648f18af223c20f0c497093a0784749c1a502d51b1611b85db0366055c5a786c504b1244646c84a11221392e29a852507060ec26cbc62d071a2dca3e9c09f0fa5360e2dd8497093216cc28081a30c5a0e342824d799bee346e1c483d89a1b0e2c3754d0b845e365a67fc52b0a66163a664c007199119be233866e99b30e241ea8440983f0e2460f4aaf955e2b540e88976979b150c5e64cbb94be25640e88a6e99232a2c598847f165531565678aab03a225d2619c6251719304e23e8bf988f62ca25aac24716a92fae5968b25076e270a209c5bf082505e6145817896cf025c65d49b39d962d9a451cc3508511e3e09389b28737001c320853507363b8a3c6c5bd08a619aa22cc95d0c82116422e8399073611cc123860b0b9917f62a585fc8e2336245a48cde8dfb124c78e467980aa0eca330c67905dd148629086608dd7126424b85068cbf197c375859d1a351bae5da85990cbd179e2a1864a867f1334265833f1c4117960d4816a8bc30e4c70545ab800e0a0413e81a71945151e513812b1361142e4d5812b1441129e3208ecc85872e1c266850b09950ad64d68a23025629e20edc5510755001e38888011ea6179c003846119221d7438685e50fba11841c88bfc800f1ffc00383210dfa3d4c25385e70b6a2d4c07a86bb03b5001e00385af0cde11a42f0878d0b56001c2d7866f08d21ff400385af0cde11a42f085e70b9e16dc2a382b5058620122a3c7c10ffe17943ee80071ea6179c2d983230a8e1aec518877c8b57107c3fe45478b6a342a253c5e71ea6151c2f280070bc2173c26e878d094e16ac3f988a3036116ae3c68f530bc2179c26e85470b55129e7a985e10f1a179c26e8547094e16ae23085ab1921129e3c68f530bc2179c26e854717d6129c3c781b10e7e1bac18c8e9302aa3bd2253c78d1ea617842f384dd0a8e16ac2534beb8f1a3d4c2f085e709ba151c1868c330b571d9439181b0889303dc66985ab08911e363888800894f0e547a985e10e22179c2a380070b9e30cc1868e4b100213740d8873f0dd61c6425184a7068e3a2c3c648a389ba) (ReplayFast.packedGroup 6 0x21d643a825304aa296a39bc73713aa09444e84aa388fa1e8254dca9b04a62a8a53ac07b1b4d298e4d48a450262287a50acce91489276e53789a90256287a4ecca6f024a287a45dcbad136a29fc0958a2a89c3387445d868b09c21b841a649d381aa035c576495180e201944dc48a9928222a44e389db13aa27644e980cf05160dbc0c68de4915328340578697164222a45318a1512a229d2590ca1314e629844a8c08f051606346b048a98dd21a341b78e3511522542535c36f1a55283606a80d3019628324c5c9a112b200cc7b948a9915238724bec983131604bc096897c93371d1423a42c585160b124c9c993165e0db4590499386ee0da459349638aee0f624a9cbdf0afd25164a2806d00ea258a4a2c95300e229aa4a1c943132601944a94941928a266c038806b1281266e4ab806513352516036807500ce2512002c36d00093dee52189a1026228624d3c12b134d3de64dc812b145d351e06c80cd13912fe66a38b3717f22a124a1c06d00ce250a7bbc13d027e00ba7bac47d159d3dce4ac89df009a2862614c52718513cce5278a85024a28ba662c0d31e6520f6662822086f70dec01744e789ce136441e4f718322221a7afc60d16d53d660e98050946f01a40378940817b023c05e49c5946e27127a6ca3b0256271251bc12b146d3cee7308015028e0a02799c0d70196285a4e6c0cd01b62732778c49d0a4a1724660827e911b034c4464edf881e031a6afc0d51abe02ba21fc37f080a039421f4e1f81de387a448c36f11213b061b783371a55351e5998479166d1c6e5d280070e35308600382690b992ab66108282947f2acc0c58ac292a325440c68954947b14fc22a8bc0941f351c1a54a0983363b7a0e3c243038d265e4cb8a3d0262283a4c5ca09147e04ac4c54983930604d4094813312fd260e4398127024a260a38dc3fb1559013638d804c9d5303543404d7793520edc5664c8d928e0edc4b948b78326065c54b4673916e19cc6464aab959e2aac5758d7715fd1cfe39f81b0935f019c4d74ea581da022470b4e99836e125c2ac853e837b17240de465f8366197a132c00704c9115e29e853308ca115a257c0d107e2109a100c07b1d320d6a002c6ad0dda00120eec147040212bc5c38bc703b939b66b4844a9cbf03bc21c4e5580fa00ba725c4af1b1d31b62fa8c6c9c7f2d2474341a3834600ba52aca45149e15e452a44158c0610543144e0189a23cc26fec02d005210e26ecc20d18c214fa286c32701ee14326e3c23f02d50cb61968dfc9b47065c61d439b87320e6a16cc02305b1363611d82cf04fd08762b981c10656060c6788e9b007e0872275cb8709d62daa6bdc1a9035e09fa275c4eb16ad35de0e782510eed356e13581689aab0cf41a9409d88ba027405a4d318356069c0f54d2d811e3762174c30b05d12d0e5a18f329a57355470e469983661a6436a82ec9a13125c2ef85cc9a0715647384d01847609ea67ec0eb1c3d33ce0d2827a89db18042768cd18bbe18aa261c31b0f490d462618b6a8117022c6db835107b131f62ff862c87af0f5c63e4cbf972a3a72141c0e3050532d634b80aa994315bc2a88592992b16fc3164c8d92da07445524c79862609ea2d2c5a50bcd300e1c48c02975b2eb409b812f143131463018ea4942303b450844138b96104a625c5d9196909762a4825c92273a5448946b383661aca362c3090d890cfe298833e8783159c1e046c186121b025bac00716e902ae06580aa8cdf182433745e18936178261bc0071de12ff60038ca097cb001c64a4be1800e35ea5efc0071b1909ee003827a8503001c140427d800e09f22f4c0070bd12eae0038d308b6316c42d985b50b5e09d22e9c0070ba52dc60038ea8857717b415d42bd8aae0af2387c5510e1d24c60038b708bb7176c49846c18bb61b025cec3191b452e6e29a8e6c967b0e340d688fc8157023c05548bb85a61a2c027800111752c6e0038b9a946b2a3c58a812f13850ba633a8b47046e35dc28982e8937f28d44df812b1515128e7998c4b09452b7e04780cb1ab912ce1ca81011ca509262b78b6b0c0213bc6cd8249170e001c2594aad854a173213fc00704fd29662008ca894232ee40a049f580f62db205fc0e31bba34ac05f80c5082235a24f6cb9f17bd2666630806107b201042b78e5e86970cdc1b3834a9247019433d492181d602d400386bf070a10f4711861f1c6e0cf413a491381d60e1422084390c4a187c3138e3304ea1afc1f28e3691f703bc24284410872187c71983f704e923b63458e388c5f181431746f1804e009428444bd897a1bc41de48e98b7a18a472a81af1919236e2e885d90f691da61b78377163506f62e28c0d17c1015e2af81bd00ae07ba141c2990506340c0038f1e889b1b5c60087150ed21134288864e91af07ac0f8814902d9231e5b48c86918b00bc61181ad0c5521de04588d3184618aa158c8770561230600683971e56371c1d948bb86de31e245bcac712ca075c54b488f8bb63342444c157155905160a28adf04ae27b2442c29b0b9a097c62848838a9e15b42c746578bba195a440c5dd0ca9051612881448cbf0c3432f487f97ca2ec479d487d8c0a183c59e81830c4e34b415948798ac2150c2cb487783fa0aca12cc2b9046a0962118c157046111265fe851f089121d652c825714e121ce51f89991421)) (q (ReplayFast.packedGroup 6 0xed412b84650d920bd452d8ea08d9306046f8803d117614ce6a284c7870a0ed21b1c03d030237c42ab8437190233a423284850906131c09183b507620d8c1c2843d01e222ec33382f5173626bc2588533019225042bb899304aa0ad46b2823303921b247a6819b110e3232364c95914ae221a299c745030912a67a68a9087d30e347324257807a10da0b7cce91831051650f812d1591014e333897c807b06046f8863f0bfe051423b8465090a120c219843500a600f46178a5b0206043c70180a7014a195c6848ea107d2279402d8eab1d4e35ac7418321007a040c007810f17c205bc0178187099201e41b0810f09521e2c43a8c3b0ed2095c57e44a98e6e1e6a1f4c6270c4a3c9a12acb771e9a276c2bc8d6480a70514219848308ca17fc0c0863f00a6189461789e507d1077e17a88ba80a715d40a28485024606040a284651d060bd452d848300a6177c75083b480a7051424281230bfe18ac0a28e83090a06046f88361086a10cc241846508ee18fc2bb82f514b6380c0ef84a9092e172474a80171d9a365c7ae8053197a09fc60c81870a6609544544533832a30ec4c18367122d12a60a2818108ca3a0c17a8433090617fc31f83e99a720eb6006810283bf2e6c0d4802f1d9a2f040ef84a9170e32f2128c06700da251a0a2c577028a2d7c68d415185ee3de20a7c9b7025628b20a2c14f0302094408785ff028a188431f8577071a10e46dd8d391cbe37f401e86271be2140c1d6866908da114c0808d6b00f21d140a8823f187234aa1d6c0791175094602f814f8bfe051431081810c7e15dc1c684391b7634e43138df11cbe0d845af8dfd08da114c22a8d6b18322504128866905f23b9c1d68a930aae32f4281814f170e093c3098d65056a22dc1648d510d961b245f686a3078e04ea128cc191175052e299852303de2b6c0a541459bfa0fa40c08f33007a2eb42ff863f0aee27942368c7308a622b400385df0c4a351c64c8e7d02e22ddc52f814504a122b66fe862b1a7222b40788015186210e20a2c14515453c9e69c8f2711e13cce5d685ff030218fc1f48f331bfa048c17a83b1076a2a4c4f2855b0e520c7c00388849ef3097c18f4885910a18aa6b2cf79150922b631585cd01e235920c0c18108ca121424188ad1efa199c7c180df01d610f41c28daf07693e0e31f843313ca3e1c03c8f850c423e0c65f4f8593ca39c47c24f8781be3582041c08300be08ca7c2c3b5023e0d4c59580111d393e0e5ca83b5023e099c2e68f81867a0fb2738c5df0aae39c45ca86bf0c553df60c088ad01d6120c2428f7d10e601e47bfc659076921ce06f88729efb15d47414e0181a630ea456c181090a22b403c8d610e8a32a24f1cc090e8a278a64ece9507412c861da855b0aaa0ec41c98352915b0604242811a830315dc5af8d1b030120e640583eb88c21ffa1f4c39508d906065af8dfd0aee3bdc3a28ca91072017c11981811c463b620c0cb5f1bfa15dc41c805f046601542ba84370bfe18fc2368b531da201e42da83e907d614ac2ab862b002a27c41c681810a0920e65af8ef7107120fe5a983b51dce0fa41c28c9c90732c841da478b915a20fc41c87ed0f5238043c54a3780e628da7b9cf73023928ee2af81f0945f28ec50f8579145d3dee2bc8b169ee7046c02f831e8db3148c36c4f339a9219b2527c28d05162b92143ca2b14360a1c511424d8c562e5413a4151829e09340a88216937326e45278131145d3c9e04188c49db32ddc52a81251e6627642bc8a3a9d673acc4f34d45890a3512759ca030af227f272ac1271369394677a8e509657001c136862a94bf297c5954e518bba0c6c65f4a5f95a615e459c425596ee189c6c78a7913be095452f4de596ee295409389b89b8f295409389a89b5f01e46b0cf7b1ac2263c0958a0a989f1734315825f189d35860938125130927664ec8a449aa326841db8a8296ef2ddc53746bb8fba202c3be86bb1005279674a8ee2801b0ed400683971ca1094618f82510f35051618f89e50af205126a3c10108d927ae08b83b480930e5c02449e593d62792695c27d1b8e09e2263c4c9098e1bfc19440a98b92171c0544d0f9cc209f2640c02d190133a60138023087932ae1c68509190300a421e4c71870a0cf471b4bd79d1a296a5d6cb5f1ded2e8e68d83b4964333f408d4b19805a354256dc5230a6614b413281ee958306b472a4aa181b22e8a54dc5250a6e07c254cc529195527562918f26898f32042634361975a27520f4c37f06c1077e0ef81e8898f18fc75e84c91706131a549c55f076128363c4877917ae1dea4f8c575042d27965498ac104aa27924f1c57518e105160a28a9b13c51a6607b869893d722b468749e18a523b6212bc37306da2c62128c25104ae27c412a8aa084a3095c129825113c1095e54c89eb04ae2b6a4d7c00b135d255e6d78d33164125164a2895693ab28344e380cf13a92d867738bc0928b01cc4a24957928a01dc037895694b700347594a0588fa2c440968a3292fb0be42e642a380fe346a0a7c14f054609323b4c3690ed121ce4be8872935f003c08143298a560ca2054c0a9177d261e24d8b608e6f043c0858736930701d452d487580ea26ba439c8731306261c09b8a048e6f21d439b4bad81a6351a597c04500292c8624e85cc94b70dbc61d4785839e1e124e8c0fd0029) (q (ReplayFast.packedGroup 6 0x53c312821b0295053e238893a829731cc02b811b0c4a189c301842f1a72052c2e583fb07f226fc238811b14b626bc2a386250c4e2a3c51a8769099a12b40a78333052e066471b887d1ab6214c0e484d9110e257c25d8972829717346278885052a22ea02bc057021a35c402b81170296279402b814b022604340f280830c0610bc1fb89eb185219fc0f4414b8c06015c2bb814b0b663a543158ecd022e2e8a0a5c057022e015c089810d0aee07941208d410106180c02b863f0296043421783f70cfe18ac59581e91ce216dc74e800f02da1e2c677831e8483079402b8113021a11c404141e58c06015c13b814b8c7a394202bc14b021e052c08a805707f636ba02bc2410296045402b8603086210bc63989e500f2028c3108d6100b600bc0f285cd1e3e104c11d8f7285ef01e40878d608483052c087814b080204546d741e58c8617146bd8f728297015c3018613060e279461483b5029620fc7738f2f1e12156c2af84011ae6042418f824f10e20cf4199824106660d844a281e51b6216e445b883d12de0744553414b80ae0ed461489e50c0610c4639814b08020fec17b83d9063e104c310846e8827338c78f43d9800e1bac78f42f7876a356443a414b80ae052c0848e1513720f14400414b80ae0ed46a486030236052c2ef86211d42296c17a866d03df11c4237414b80ae2794217800d1852052c08d83b50c06184c3158d3902060c4c18a82f505ee20c47258b8d07f60fe40f78241828a29ba0f7c71d03de1e4459b41ef98aa2814400414b80ae180c2ee855b07620c5c5cd811a80af10bc2bb8d4d122e31cc2188d7f085e15dc15183d900ae35cc79784010296001c2ef831f0abe3a2c6f089288297046c7848d730c0618ac253814b063e21c40f7414b823603fc07d814b16f63b2a0a5ce8b0abe129c6b983e30c821d6c1a78b550295015e2bb8d41086235fc08d8c7300ae001c2ef824105ea15dc15184311afe180c5e98471146909064d78a5b063e05b4750878a80af15dc15184311afe046c301821b1736015a10dc9170236180c41882f507f622ea02bc603086235fc08d80f518e6086c02b83b30db213e42af866d06421aea02bc4311afe046c2178577122e180c1518c730746015c1fb8401068622ea10dc4311afe046c4d786030c5610bc2bb82a3122e31cc2388057076613e42af85e5063e09fc6c68b6303df086c45d405794b6180c3158e251a4e0e8c276835d00ae0c7c13f8d8d0482104a02bc05703de040c29d8d3885d738fc175467f8c42250a13bcba507f6001c13b831904ce173449b867f0f21250e6b58267197d245e74a8590915b177c27d862a914b16bc7854875990e157c0f7833b0d9120c63218cc68f17157c4f083b28e3b0d8453c8a85143229fc541819700ee0a241b482c68cd30e3430e843c898f01c4452446f965a350c56a43d1870a2c821d3ca3914a604c44e143638e3a1292113c229044e00ba196c10108dd086e17c833282e306940b8416582ca340a0f2c8310f061f8c68e87c682e334ac0b84083951e294c0928a38807b00f40418669086e03ac0f2808302221e2a0f4cb2b1ce23a740088352830319cc6eb40a396ee29546f28dc70af20602041c08301ca028c73b88ac8147020c07283d1007a18fc2bb85ff181603046f685230a5a004405180a11ad23c3c68480071d423a9c43a8ca9065a3dca041c3d103d2245c01e80830436123a041c66907a207a42bb8b190105086e1cf83a70ce207e42cf41e9928600f41e88669122e086c644857703d201e468d84cd19560e9423b876906c606645478073098d250e01e83d10cd2245c6448577091e354c03c8254829f2a3c0a78b2514722b7c500491787a2020477b8489115b0f4403c803d191222a60f48bea90eb0e242448d4c89cf01ac03b89a88437086c042848e87a300f433483d101ca32a4305866b087a0e1436c43d187a21e2c2bb8669007a32246558437190233a4247823317d21d1433881f90abe15fc101859f0b5e0e747698c890f761da21e8c78b0aee19a401e8c89195621d40f280c9091e0f4408d8c190a8e11dc64484cd0ed22a3c0cc84e7187521d633484368f1719a40778df91efd1da64e28a8c8e6f01bc0388ace8dd70b3c6c6833d84ca0cf4364cea11a4e3342334c03d182113362668a6c8ae335246054547946e250a299c4891a9113364d38a1c898f30ec256c0d3019a273a1b1c37306da2c720c0c127138100f60c0803d021600f40758363087a39dc2634363830200f404c80eb016a0d8c67e843907d30e241da43638bfe11942418433076a00344f2872917ca040a1a1c63f0cd2095a134c54714f5095e2e682f9178105be13481a91a6500f60b780790aee060401e8257071a35140b78df10c7e10dc6408ce91c4632ac23b846509061bac6708c090ae2181c087855700be08cc1a1836307562e0c13c836115560fa415a814f116e260a1f4c9df14322a0c56f8a8086c7327437f820909990d0e2ab8d2f095a0ca41d58d39147a0d0c60685cc84af05bc01e857706c6320473e818104ae120c2428df104a90d8e02f816f83020d8c01e816e86c700f40c0857706c60e346558d451812048c17a83e9090610da1f4ccab0c0e15c424c863f076a12ac37f83e889570ed42ab84ab16c10d8e01e857706c6120c6e44363830200f429983630246) (ReplayFast.packedGroup 6 0x10c4217802e809305fc02483e693d70ae43e342d9804a0b624e5c0d71395235e2af88d68e7f03c421c4511975e144439f487f8bda174443f43638a820d8a3c7c3dd0f1d277e3cd880913bb0ae43e049cf8df60f223dec81f10361ef441049cd8f3e1f1415c882093930f3c2a883b0938b08ac2b786aa938307f40d68ebc9373001c4dc44f1847609fa0bec17d09e22d2a4dec5d10c2d26e6254862c8187038c06149b78cc62ec467a41838306345a4d3c5d90f35147628e844e9343137463b421b86aa086a28ec63b0a39266626781551c7926364c083aa930b15bc1158e7e91ef0e5447b498395c628a41458ab6930314a4298858c92fb001c13e85bf0c5525562da85bd0c5505460a88ac889ef00cc27b4943854633144ee4941831a065c558493784a201944d04069832e01a4754492f800e20f46d44929870237a40d149218f76218a48bca9b184207aa426c84d10dd23c63fc841f0fe11eb63d6841f0f69230640b87df06161e723adc75b101522165fe8a5b1a1d21f669881eb04e20b8235cce99036e371227bc1970d7113d627b84f5005d159e2b38a8e90f702245b640498386012243bc605107921d606880d701ba2722436c23b04f921ae52189a1026a29fa42ec127024a26022e9c4dd0ba505c60f18170909f26540328954907f180419f483d800e362a419c245056520c62eb85d90f650d161c1837d06891fd60ad827a8fc714ac10b47a5926a24bc23d88cc8f1f15845ad844e8ed31da43fe478b94fa2c3423d8b10814708dc0514769883e20223adc77d061a1f7235dc6bb192119ae3358b368e4306fc75846eb8dd62002254c2d709511c766b786288de70f4c1e6802e8dd71bac2398b368dd711cc33546d1961e11ec53f46bb98262a1c23c8a848cff20e4400466d8f3e0c3c3c0466b951e11ec59946618c0a3162235c46b166d12c627e84b08bbb20bc3f1830b0f4105660ac886c8b4b21043e682b90f49159640687e10f8a05644104557832a0d1c02f85908a7b0c9c6c48b4919d914ee03f899889f303c45f744df935e296c04f8b2e888f152c0d9866087d303ac1c2844087b30e341c4859486e70e141f442f7832a0dcc1b3891a80af015c17b842f1b9a10c430185350a4a16cc1ec8da111890f6629685250b1e164c42e8d6e85ef015c2178dcd0a6a149417b83aa863710046b041fb937a049c528405783f6015c218842f04af08b46154057863618fc218860300ae0f64403856d0e5a36942a883f70802163c2c9862109fe360460f82571ac10f66784831b83f63cf418d8d730636203418387dd10160c9c36880f51ae10c7629485310b250c6e18d844710190c6e0fd8307101a0f6418d854f0de60c1c3ee831d10090f661ec87f50a2e213a1ecc7ff0fba0f64405431d8aca31b218dc54f0de61f8440e832717aa1dbc5a3831b063a1e7c6c4878089b30c9c3f64447862e0c1c22344b18aa213cc6b783d300b61012255c55107a6016c6b3859289530b54017444790161ffc4008461088e2d4432641fb900e015e02b853b097d01f603e8c5b03f510162d283b086870d0c097853c86871e3c52540578aee015c1a1831d0bba10bc27c434380ae3d8c29d834307c63c241ca8d731e5e326422e8401063e30fc438833311750d0e02b8f630a760fbc20283f708020ffc1fe847117a618fc2ba866d040607f46b0814b021e136452d8941070a3a842ab84ab0686264c25480070bbe12c40c7831f08820724064867b09be001455444059ec62a3c2028a35162a30fc0948a52880b080c0ef840517d517762818df717f611022d2c3931d91159e0948b148ab32cdc596847d151d14f6094898c8a7715dc43580568a1b07e4102853e89f30c745db850309f114265448a33025626f227cc5dd088113b627684f9026604d44c244f9931e04dc50544ed936a28ac0988a4c897b0cdc1b3835680af015c25e84bf832a0d1c77142f7832a0d1c6a6859083bf3d0c547405780ae077c07282f7194a39e42208385097e136608783b485ef015c0ef80e504ab0e2422041df80ae329402b857704aa0e3425e8df71cf23b0c01480eb0a12183417b8d491852046c2558c1903bd095625e805709b237dc1da8385088203ac08d8c1904a913660878ed887a30f441da44cd81d6110225fced9080211ba25ec0570aee35e2257c5610b49015602a88c0895b3a54490441385322ab21fcc36b095d0f66230850c867b150c0d842f38bf612fa05ec0cb01790bae3138dfa8547034c4e6427781c22f9a0b2c4fb02c909b61c48876848315643ad421b8ace12f20f7c06d10f507a62ec883283cb1904768414f8a7a303a0a5ca69143604ac4d240a3864e0baa02bc0570c4e052c4788c730c4a180c05183e3094e053c0878b5282a33dec585414f872a20fc54981508147015c313814b11e231cc301814f022a01e402f810f03de028c31f8c3317a63de20a7c14b00ae189c47886250c0610c42178d49076a30a40a7866b0cda0fdc619829b0e42097c17989871c6d053e02b862703de052e21785771a9a10c46bf80570c4a189c3018577029619041f18f2f05463504200891703c9052e48b84311afe15dc0a582a31a82015c608863f029e1894313860307ee079644288ba829f18942188c51052a3c7a0a5c4311afe015c31286030aee0a8c6a0814f029609b465f414b80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x32fa05fc017017d0e8600b83a08d53005c4f64679802e382a29dc0170a75197e00b88fa8cab005c438462d802e30ca253c017094d173600b8bc08b93005c67d45c7802e3c4a022c0170089170600b8a30881b005c20645bb802e3a022d9c01717c909ce00b82728b23005c6fa458b802e34e2130c01704c10a6e00b829a84eb005c13a4589802e38ca2b9c0171c89155e00b85888a7f005c6b44537802e335a29ac01717bd14b600b8d6c8a4b005c3ca44e1802e35aa266c017172912fe00b8b9e8813005c20444a1802e2e3224ec01714b9126e00b8b848933005c29f4497802e173221ac6031371014e00b863f00a5105e21d88ba80fb005c03e41598fb205643fb435f85523d121a1c35f0686290409a899e86bf0d0c53e435d802e381c19943558b6e325217bc32110d50b161bb8928848319041204255809624da01dc0cf0075079e2da8c7082fb15cc0be41e186de13820cac5b511d1045e2a5865e8077063416240178076045c07781e1002e095425f41179dea0d5408b89351b66078401d8017032a0d1c29a84970a4a126424d88530b22041c20b835d0d520bdc0f3435d832a24b444f88b51236035c6f54355807606541a38f6c822f3bd449a8db303c200ec00b8195068e172424b849d0aae3b8c2c885e51eaa045449888950f621edc23087ae815303846bf403b83c2005c0ca834700763b8c1c484cd032a0d1c33c855700763b8c1c4859103c2005c292849d0b660d546568441099e330407880e51de202a472b810f0caa2254688811686ab005c0ca8cad08820d54072889f11562b7c49c8dcb12350d5600b8f5285ef134c428886683cf005c437885f1b66215a01dc1e1002e126424b803b0f4a1aa201dc03b03c2232c44588008077078400b8195068e125c24c849b0a023b8c1e6858b1eaa34341ae87a510b2079c42d891d066e37cc1aa803b1c5623220f0c4bf079e005c0f041e78e5e237c0cb88e083c31c9400b849709321eec00b84970932218a08bc497022e1eca00bc1e11e3a0bdc00b81e701de12fc0448389005e149444085bb0a6e17242d9826d0c5606a41af42f7802e079c07784bf01120e2401781e10a4a220429b84a90e86069c78e82f686bf09ec17bc1ed0b81078600b81e701de015c25f848903c1079e62e8017097e16ec2d98ea50c59045e0ca88d50942240a00bc0170b7616cc08b862b0b1612fa08bc5b30b8e005c0788195068e16ec1368ee2802f045c2e4801703ce09f40ca83470cf202c45df41e7822e005c0ca83470b22149444085bb0a6e17242d9862b1b9e07b40f3810b060619e46888f6b117e22c409288a683cf22543cd4017832a0d1c7718591010a171c1c484a90b8e189c0ca83470b22045c29288810a6e37040f684350a5a042c4ae80171b82079a00bc5c701e206541a38ee307121ee429685910a6e149408b8dc103da19e47b580170b92042c181862711ca220424c849b08ee10b41af82f7119a30ec68880cd114d14b62e386270a4a14b42c78195068e3b8c2c883890e7e35320f3c83903cd1cfe2e3862701e206541a38ee307121ee44728499093611dc216835f05ee233444988a08b83344448344358a6e14940f68195068e125c48088eb12662364488878483cf125c3d0882f104e233c3c14117822e171c02b8195068e16ec2d989e50b22162c31583890e7e0f3c0f34117886a171c02b8117097e0e246ba44358b8e12fc1c4811700ae10e40728195068e164408786790151045e2928435032a0d1c29a8117076510d62e38433086a11dc24c849b00ae0d7c0ca83470b76125c2d984bf0fa618ac2e082f70f7223944508861112700ec70047d38a5a171c31386ab093614b429a8537092e14946c18f191d69015e21680568b8f171c7a5472f831a062c47345c78fa61cbc25f808501d216ec2d98e170c5117060ca83470b76171c2e084970b66069c1358956911724cc23d892c8e5f222c44c87a5111612fc3978123092e16ec2d986290b161494787849d1b7a224c44d85570bc9226e29b85c90a4a0a040f68f1d11f122662928195068e14d408783b29127226445c808f114d222e3d2888a90c3230c7ab8860911712fc44d872f0c26224c44e811b1dea02144ae803b032a0d1c24c88530cf202a407189271c2e222c6a788af185a238a449c61311260652397c5bb0b6618b424885bb092e12642d9862918360f3c39748af91ee0652449c8c91126375445748b98c26065447f8c471131216642c88b91191226e44d8dda917b06a413d485981ba036c45e46a990b220b22c3c56d0d5116063b48b30851316042c34287850e0a2450546cb8d961af4112498f8c822df24a0c941147d21ae435812f0252263a50dc4711ae211ca50ccf370b51281e55c8a4f1455142e2858a7093132c0c580847915fd194e76e86529233281c09589888d531654354859291ef0d9c1b8891891673c1447b441794ce0d7220ac6031166105c20a88e88af315e45944a0b851a2aca502c8450f520ae43e8425184a224dc4ac45798af22cd248fcdf717f114ae295891e93d70dac1b88b1c86af05347764207866e0d9c1038356938f20b44f587a0928717b42fc87ce9257037406a89f285470a8c4a148b38b5e16d420b489d832a22744598dd51255100e2018c26928733144a180d1138d24a62bc83c88de324a426286f0885f) (ReplayFast.packedGroup 6 0x2b5c34b88f5159e0dd421183ef089603145f68941116e0aa458d82ad097d00fe05b8965007e2b3c0a2c07909cd02de027801d007e29ba027c69b0e161a5c346841d0002287c23b8acf09220dd407084231c360fbc50a4001806e00fc0af89e700021cdc0bc400188ee00fc0a28ad3038a2b440af89e703c200045658acf06ea039c52280b7159a04444b28035076e013c4d4868b0d1e01ec61a8e750df60fe40c383c909d22f2456b40b788ee00fc0a28ad3038a2b440af89e703c2000456580310dfd0006567837501a202dc72e84230002298c3818079180a259439b804e83c32b3c1ba80d1148a0fbc1f88acd0222259439b8035009e1a3c37d86ff07922b2c53581e1066a388456b4179822225920afc145148a032c04a803f159e11dc05686970d1a07145688375188a0fc45668e1b12ca020403c84e702f2057a0a2c145040b04144f341459c9a26a4065808f028907be56881c5890a2b520a2c039018334a471c403f890e2b5201cc10712c900c656888f5003a29bc0738031143e025c5b38b91174a1ec42058ad4806300745378105148a039c1f780b701a204cc04a8a6315aa2b242338039041a383403c80090062259405a873707ea013c199868b050a34ea01cc487006f29bc00ec139003a27644ed8ad51cde2b3c060803f1ece051406988f311de2b4c7ba8c3b038a04ec0f789650d421a9460286e719aa013c1e48545007200dc2be85630e7507be0c7820f1561071600e813900f2276a060c37506d20dbc5688acd159601fe1fe86fe803b2b540e28ad104aa0714568807f081e2b34060836b01a6007461d40c180da019c4b28079135100760e2807f07de0074568407f8272037c0f78acf0fe2071456881ef159e081c03f80c101c6031c4d48067025e2b241548941040a095623d8ad2840f0dc41b58acb159a0ce4691420581a630ea0f7c07f0182008c0f78ac9025204bc5228c19135107be0e28ad106ea11fc03f80c101c6031c06982a9128201d461d407f813e291409389a90272025c4f38009038a2b44030802300fe2b3c23f837503de0fbc6ef41ef818a1d142488472838b034c0e2820515aa2b246f88de708022964522801100120aa40938941135201e40308e0312ca01fc5668acf06d207ba102c1c5159234142008ad4838b04a45228df115a9034e47a80db01b203340698ad11586287c4f38b67012e037c15082950b620fec24b4179805200ac7bb415f8196023c72480ad030e1a5c34d8b7906f61ba43858ad715960d342728c42829701e44b2414388f22cca045c4710cd5006618a8c9b011606ec39c815f0abe2f7400c814302962f7402f83151b6e048c6898f510aba19fc31889ff15de2ce45988b0304a618543da414b80be048c202802b17cd050e18a8bdd03761ce40af805f049602d46f1802b076a3be46da40198116002c0dd83151ac6092c2af820509362f745fb81c50e72051c0af81430026069464d805f039211dc1808eab174a02d40748de31d3a00ac06483b5079e052c76285050c2620fc25c83ef040e0064036868900a1006600c8a73132a213c53b8371188600cc6ab8702803300640bc899d142e299471c828b031a1abc3454179884e007c00d837100a22984509868b05161aba00cc7090e061ac460280511e1a00644c8817912fd081e30980c908ee25644af8969031a081c0958946840f25344a5893f00ce1c1a0a5c02b02960d6c65b8c5e8297032419781c9091a11d41f7814b12e225e44af89730976081a0a5c25500a21a1c0a58abf1646001459a414b84aa27ac443834f02950c0618a81bb0e72022c6b1800b17ba2fdc0a38013034a017c09e81051eee2da41da8d27027e04f418a81bb0e722f740d2805f076a0dec1b983650392393c7ad8301069e2aec4d283b715790d3e0c6818f15e50c0618089fb12f60edc4fe430193a60c046468974860325444434205862a022c0e2820517b9022e045824b849603e437a408b862a053c5ee855f0c86022c28683008117017c18a81bb190a17ec0a78bdd0abe190c07e80151df214341a78c6f075e16dc04545fb862a053c5d981bb0e722f740d2805f118e04f436c811f069e17ea0e6c7730ee21c8c38c857b039a185a3f8c0791cde046a182c3050212365227ec4fd10c213cc38744fd89fa218427f83cf00b6315a27ec86109fa13fc7bb43c18fce1fc41e087f290c30f3c2a8856f0b19217e14d862501e210f242dcb6b028e2e9c76d48598a7e2e6242bc42d00790d5e2328a5b08ce0d6a0c2c22b036e18fc60b856d0b261cfc4f8818500be0d5a3d2cc530f491d9e50d876690a70c5c32b47d9818e02843ec444988c211223f7c4d707811cc624984dd0e61192e2a5864a89471f943f584a30fdd21463f0830d0f01159e2b38a528b0f0f642c3484186161e7a41ec0071a0d20e628685928fb32d9c6ce827c893b154c24e44f58a9a13d42c645fb81f227420acc1591081086e2fd821a8423084439f4017802e263a144c0170511100e00b84028187005c06147d3802e381a3dcc01718411ede00b88768f67005c4974721802e1c823d8c0171079137e00b84de8a1b005c28647af802e34fa3d2c0171c11093600b824c8e37005c38d4795802e254a3c2c0171479099600b82648827005c209473f802e3762397c0171cd9077600b81dc8507005c1414725802e)) (q (ReplayFast.packedGroup 6 0x2b84000890912162414025812f15ee049c1348b051492027c6f38b0103ba2ad427b81c90ce607fc14282ab000a2bec721840f005201cc015835a80e7004c1a087b302d1001627b81d50396065c06c807306d6126c4918c6b058e107c00281b107760a0a0ffc09f1bce2c040cb8a7b01b201cc5a68edf0056008c57d836b093631ac23b896318c5077604f8de7160229ec000812f15ee065c03982a91dbe2bec5b988ec804303441f88af9160e0db417c8ac703ba0d2c6d586e30dbe1bb425e84bb09b62ad40ff802083bb2c1c57c83f101a20be4563841d066e0db41d286ed0e02109478b84e50cf601b40ee8a7a874b0be4563836d097a12ec26984d5156a33ac0ffc1ff00ca26c217cc36d00de066433e867b19d61b94376834b09a612f20eec0d115f2344c23b8e2a830301e44d84163841e2ad204acae1121606340cb819b156a2b1c0ee8b068063033c0c98155090a04140888a4912da02540f380310cfa2ad460281630301079e485807100ca2bfc29d89b0816b0e1419c8a7b074a242c0f380eb087a184c0928a49013212b405a8ae1049e064c55041e793ee0e1419c8a7b019a05541d2890b076e03c4711843d160e079c30f862519ee38dc24b8697025a04940558af71492093c42f82f9130d0ede4fb815515c22ea469e8cb4874b01d40368aff074a25b219cc4851cbd0a7e1db81a59c9a26c20b6c36b06e22bec19c8af8812f2c6c485809702da2b840fe8af7034a162c29f8a490266289a0d2c29f06a1025e04b809903fe07f4276416d967a2c0406e82b706e202340048011028e06944fb8d0f02da127c6a5834c893b131c6924349866e0d9c1a4449b86d6062223fc1a511f90776693801103b911e6243853a83db1804306843c835310e43018440833f2d9c091414d867213041d18e29098a053462f849882c7067c47e4149870a2cf46ff8e4b035205247168a3a80bb089c0db855f147607b402e8163005d109e2d987b1066504ae4a78947025625621b1c4dd02ae0d8a20cc5410ba5045e1938116872f19e42f081c119e215bc195839701f23c8c00a440b8a9e1632203c3e31e4a08a21fdcf1b0b1604721fcc9b900561c721dec54f04061cfc2c943b9864e1faa0dcc1b91d5d0ebe14b8d0086f73adc08f434f8596058c68043358c221ec2198c4cd01690c0607b8237061636e43aa41858aa6366c27f84ef03090bf62b7823d000e393c0e086430aa6127411583df1d0a323c5e18079092e3d7c10b42bf9cd2361c39842bd899e0ea215ccbc70a6d0ab611e8ef2854f19ac40042a58ada1262150c109177500c60678030852b2c2c1db8b0885070ee439d414b8532367463a814b0665099e1f186410c06342212ac11f1e7e048a114c0071cc2125a102c00b1cc212a43fa41e18f3a1f0c15c8814813b08a40f085dd1a220c1c2e0820701390786688830708ee08140f042538ada1032114c2290f56170468842298f360c2c68882290b8e1fa2114cd11072a15a418385770a8607844eb88c10bee1dcc3918c990832396204ecd110fda0c1c42484d9013a3464460409d8ad20fbc66f87730ede1b3c5a382290f520e5402f8c9916f602741e18c4d01ea0ef428f8bd0840f19041ca855f0a1a396204ec207024204f404e42298c8201e4069822917ee30fc62d8175023e039c04e420790e60472102c5c71a2107be5b3812083c33264745838300be35046da82bd11ad0716155871b01bd062606c80731b45060e649833282f329fc72a8a4c82bf047470881208297182429f414590b2101c65440e388d200f2064c331030502be04f8c9e8073124424784a11c4500de50780ac806306341458c66803b37dc02b8b5e800300dc000801d14de00e40188a6300f701ec4924039803a29bc018803714c6052c4f3801d14de00c401b8a4514c601ec00088f51dee05045688e6b00561a5c29d868d1c362b3a01bc01d14de00dc00e8a6f007200745378e4d135204144f3801d14de00c450f80cb0181013e07580df16ce025c5d28b9107f61ec201fc267092d00de0188a1f012a023c1028a44806300c44f380e1000223d453a89a9007e369c71d8d7f00c602041418acf12ca2b0c06a804f148a2d341548e3912821a2c01b8a0915a22b5c2928df6809f000453a8da7135202044b288ed0062279c47a803f000238ec1418ac301aa1a54692403f800229d44d4804f159203845a6803e809f038400088f5009e3dbc6bf810702122b1c05780c90caa2eec68880d383d6275454c86b881932b4c0008bbb0cfd02be1218d5905f9013e564803f826a2912018c001006229d401f804f054e084a027c097193d00fe1528b66806f01944868e38806323d404b80e1016a001c2b98ad48003000450f8031006e2b4406b89e7012e037456180c911ea02d400380bf15a900de01881c501a629ba018c03703de000450f803f13ce107401880de807f00dc56a8001143e00fc071847711ea121c05f8acf06ea057c5228e6b0122377c349804f07de259422580c5001e0a7455881450d023d940c48ad717562a5a01fcac3007e39ac5228037015e094c0848ac682bf000450f80e1013e121c7218acf1c9a35da05bc6a3057e228a01fc037158602dc4b284770d361c2c7338ad70d2e000450f803f02be0e2c5b78187112e0e94565415f807e000450f80e1158611dc34d870b1cce) (q (ReplayFast.packedGroup 6 0x27dc0658269024a04b45248af7001a080c57f8001009601cc6d182d317da2b8437b86970156093c17582c5160d01ce0088a7b0006289c0928a49001a2bfc582836906de2bec03f8af88097062c0b14011802200c201dc10712d900d64d880c112d900c60188aff0006289c00289f7011e032c01d80ef00962924098813313622bdc5f389f5041e00045708ab5128201dc1458681015a357c1b280350d2d012e01d810712da000c513800513ee023c06580c1034900ee0188aff000609a40018a27000a27dc53d8075011e032c05686970d2604b435e86a115ee04ec101820f00022ad40c58b7f078e089201ac24f0006289c00289f701962b845d4847f000201dc0cb8bed1c6a0ddc57c8149160d00c601880051ea20472018cf51001b39bc0018268800b00140068aff0112039c7188b04801b00c41e1800d000a2c14242811119fa0ed2018c04b16020dd44b680710122292470c8003144e034434582d31492000c51381311362000c5138a49001204cc57b40098406083c0048000801b00140828b051492003457c803116020dc40018a2701a20fbc002803b08ee108c025870312da301401a403b80f62922018c0310856009c4928004806300140828a49001a2be41f78003144e242c088896d160a121432f803b03ce2b840188e19019e2a9434582d308fe065c000400d800a01cc0068011890a2c12006c90b000a01cc1c28b03020a039c1f489130352195c582811107ee0034008833b1d3a117400387b9049a2cf40f586730f21003608883851d421b242ef88ad1c6e1c94731800d045101ce0398b0481230414002407b800a039c0018a270262384c4d84073800a0414524804b12da000c5138b0101a204c409989b115ee01cc03d8487006a2bfc101868b00e2083c000800905a501ee03d800480e7242c1b2837508f22bfa01ac035090e387457f406d820e2922025c111000900ee1b8836716020ff457d40398dfe2be2002c003144e29ec02580051602000c5138a7b019a0264581847b021625b4036812d04d22bdc737820315fe00041ba818915c21afc55286731ee1001653d8003144e012c01c8af9070a2c14002848315fe29ec03380eb0006289c066890b021602643948255049e01cc256843d15c2025430987b7012219a40f68d85160e2dac1bb8ab50d061b3401d4091870a03ac21e80070006289c485824d0f7234845528afb06d202d2039cb050132000c1ff84630b663d24134403994f6000c5138073160a00142418aff06de29ec03384770006289c066890b12da047c12a8099000e04b41348af7040600040c48ae104c600e435f8b070ce606644434005900203ac5828a7b12162c0c23e8aff071210e40d4844107ee00142c48274800b03ac53d8b0308fa2bfc1c481a9088202444b6811f04aa39bc003826d000902460018a2714f601ce085804b824a292201bc42f0c06229420d872507ca08141f3401b80ce29ea001c003160900260c58ab4800702840018ae10012292400d848508023da46f389f701aa37bc57f804b006e24f44b6404b95c206340cb819b0326025455a8ac7160e2a9404b8af8806f224470f8af88037028401b801b12da01c4039401b806e012c00d8afa8097028407080791c8626c4008806b0095006e00d8af90142000c5708009022229244fb8b0101ba37aa039c07315fd006e050800315c2002401b8111149227dc0488b0100362b1c735869b0e1603840398aff131201ac73389b1160e0e1c5604073890e02a200dc9f7003601a44d881751c1900de58080a1016e25b40888009149227dc048800315c203740398afb06d61a040cb8193012a2b1c5528af902e2127c01b40738012292404880a10102000c57080dd01c201cc340818703362de458340b780062b8458080dd0012292405080e1016e2bec2078e4301be00444fb8d23093a2bfa05bc0091492000c5708b0101ba02840708ddd12160dac05b8bed0d2e02fc73589f6817f037c0978b66816f0024524803500062b8405080e1032e066c04a8ac7160e02dc4698afe8013000c0508f6f1be204141f7840f15f6041c4b68e4d136200cc032800901520a7c57f400996020dac570892b08ee121c5d08aff012a02da001c0a1121602fc2db800900062bda004c4131a0a0a647568e3b08ce060a001c0091362000c09a8a48800700244d880a1121602fc00380e11ede02bc6f88105020e103c142829d160227dc4b68afb156a035c1b58003030e063c1708623160d000e03289230d021ab400140b79d822be2004c0a11c9a242c05f85af01c2377403c8e0d0242002413a40a194f6028405b80d9160102de0e58df10239028653d81690302028457d80db160201cc53d816900ce037c05b40db81422bec1bf81691a6e379a050ca7b121606c40728df11492072c06d8ae1024e04a46f38a591bba26c457b800f01420a141558497040600040c481b506da2ea45d58b0681b706c46f88a4914f605a406d41cb82d2037a0d8c16901be2c041b58a7b02d2019c05b8181982a292406dc1291a0a2bda05bc9f7016e2c0204acae10326025205bca7b01b630ec5708a7b01b604ec05b888c812b0254552416988022c042078afb14f6019c06c8b0106d629ec06d83ef1879019e0368067030225b2097c3351749036623d8b0280e70dd40b6804b9a462bfa002c9b114f6) (ReplayFast.packedGroup 6 0x6240ae83d100b62eec08785550ab6015424780a3088611d4030831a831305745dd811507a10576783855d101a05740c483cf0fd106260ae8bb70b9e0f0c6398cdd0aaa15843f287eb0f320d8c3bd415d8efa06240ae8cdd0aaa1e8a0aecc7319ba06243d385ed036615a405183910c72124c2a4873502b906260518c730aaa0c9c18485691b12062460085490eea2ed42f68836831315a40c4419f8ade20e2051c0a318e620842ae819f0aaa06841908cdd0f3e209440d878101da207c2a78f030fc23cc42b78b4083432374639855d033e028c2aa882510421f841938cdd0f02206c3cf8f2d1e62312440f84cf171616520cfc19f079e0f0c0518555104a1f841938c730f79067e1e783c301461554429831716b20c843de882481b7123c245831d130203bc00840a3901a036c78a855d0ab60e5432980f5177634646398cdd0aaa043c1d98ee7068e0f0c183819f01461e1c3f4881319ca1c42051c0a30945067e2ad86370f32130c3d387a30ad21ddc0d98541057d06762d1870d089d05c60b8816883370c5c3f541958c1e20720c9c21d1009063e38c86c30d8e3a7c025414b8c0a052c3d2874b0fa506360d78e26816b0c74295854f0169062e06c84bf0d52070c00a418983660e4431b8d8905ba30043b78520830704cc177418183661a642d3875882f317c41ee8ebf0e8105d62de832482e3172c12280a51d1d033606681ee82db1934327859b0b3a144c22682ee82d318442534163846e17543a4415b8e1a0f743a0851b0d09054e11c832307ba1d343a083dd1d7505361ab8c7e828f0c4c082813b847a16aa01fc007007d04be003825f092d04b66c78b8b0b1d03b64d08b430e3d03562978d7c816f321c02f89e0816709ec0d7883c805b00b40128d7b011700bc5c488bc80a700dc65080138116004c05984b1006e260433c401381da00dc11e80070c86004c02984a10ab22002029c013086e03b2009cccd01fa08f40768643000e00dc24784a10116333404c80b70026014c59f83ec80a703b411e8643000e00dc24784a1199a07045c9805301a902de11e81c11726190c00384a10132005405b83991786014c23a40b7847a00dc3218007094200240758ce9016d03b601b80ce81170ab411e8c931d2e00dc04580cf89221aec400408b847a09f40458643000e080c2508ead03bd02f624b829b0c3e389a045c23d04fa022c0788037017a095a045c23d04fa00dc248832d1d5a080c0ef403781da3bf40458037019e0f3c0448d7f16da04ea076c08b1dfa035664d847481173bf4045823d03820bf4181408b81da04b411e812f01aa022c13d883d1d4606bc7a0408b825e035411e81c1060603b4737856f047a0c0c01b8007073a13ac10b81290202022a097c23d03820c0c0768037000e190c19a85c9028e022c0ad812e81170f546bf808b1001051e3218335047a0c0c5c983af02a604be07e83e681ab190c0e08557047a0c0c096856f093239bc06a812f028e20f2076c1c1047a0c0c014812d0c86393c41e8147016615bc13e80ed1cde085c2ab839f0245051e727823d06062e4c0fe814716d615ac17e816a825b04b40a4c2d7027702cc5fe412d8de613fc01b82d50c6100de11e803704fa0a040788c25034e307c0968c690c4e33fc1248b5c825b08f401b827d01e20a040d38cd8806f03ac01b8cd9047a04bc075812d0ade070410b8e6f192504be0d0819d04f504b60948c02806f190c11e804f000e3a5c0758389025a0fd407e812f04e6100c1e98036825f0e2427e8438825b0e2417d83cf01d611047728438825306ac679412585960b34017411d9ade1652074c2f702f103760b3880281b7156c1ca82f11dd6043c32940d9848a0aba06bc55f0809035629187e281a701e410940c1836e07c429380d2811f023c06040cf891a1baa066c0af033d02fe13c82810476389a05ec551070a0e344c640b79d4e192205ac63f0549005e07d81011e42005a056c2951369028603b806f12e9025e07b8cf5012b2d943ae870d08910246082845c80ff0c7c688800280f702247a8819480eb001c14d886c80e7001c1fc406d8c82101a033c36f0791012e2ea82588077067442d403991663ba201ac0e910f900862d98794803f34ac279897c80370a1c5034011967a234c245400981d61962002c38d0345000e004801b0012000c513800513620194098806d12d900167268079000a0482004c009000609a400489b10006289c00289f7011e032c05681310d2e29243468e3900750026004800d00222bec4c4800d1602000c5138477121601e429d896d07060e2c0104011801211dc485801106fa14ea008c009001a2622004c009001a2c040018a27000a27dc04780cb12163114056837506e20de41b5816d0d222bfc57c8b0715f60e8c34e84c1017a0a140a68ab5051a0a2c57b8ae10e7e3a941344009801a2c040018a27000a27dc04780cb07de0fc457d80ad0d2e002444b80388013000c513800513ee023c06580ad0d361c2c34b86e7001a2c041f88afb160a0fbc485801f0852184c0048a7b00222b8478b8197031a0e045638ab517061bc40fb82888023007c0c38011160e06642748ac71a26121c1e48afe802303b40018a27000a27dc04780cb070208043778034801304e40018a2704d204b40048af6801b00c40088a7b00ce11dc0018a27000a)))) (q (q (ReplayFast.packedGroup 6 0x10dc2c0401b8c1618242df801b087633ba00dc04b005a199c010860b0c0e17fc2df801b16d631e40d980bb1445012e30585ff0b7e3bec16d402d804217fc304802d083e04ea016c4371665008630586070bfe18242f585bf0b5e00843e18811102a1744016877f1de60c1c32587630d861c6418981e10f3a1cac2f786190096203c4cc8812805b16fc1978ce6804318240ae40098bbe13cc3174005800a04fc5af400582223bdc00489150866039c08980050b6a170c2e585bd066212a40168954800b3bdc06f811300122454219848501ce01c42db85c50b7e026c462824d066209d400284fb02de00843db84270b66245c2dc815713061de2038cef70012041408980e7090a122423b81bd165a25dc49d8a5300e2138470c8b3b0d1e0ddc4e741bd890a122448a8433037a04a41138c9300cd06f6237893b09c100260888ef7091200241da41558ac61c1439184a50af615f40aa83c3043e02da0dbc38d183906d61da83a91aa90276228839a805300a404e41b3805228120d8c0290cfd06b6014884c835300a468841a580521fea0d1c0290fa106860148842833700a418f41958052202a0c4c0290bd1060e0378c4082ff091474840d181a2289406589f281a303444e54179805220ba0b8c029104504ee0148844815b017c033407f9cde3934248406b80521d6a009c56f1ade095c2c7400d8ade15444e283cf0d563d1c1d58f2b045a191c29c8393001a004c1cb82470052019c00384a1092204543ad800280cf00a403f40138ade1aac1178551079e0eac1168647001a316c29c83291e8e13f423b8577015a06f4009802905b6277c4d68ae715d601ac1b780670dee1b841a4834d15d2127c2f4840880270c4c1fa8013021604ea056c56f0d5608bc2a883cf0756003462d8177072612541948f2b0b720ccc74d86a7015900363fe8029071e15441e783ab02f20e4c2b784951c421aac1168f2b1e8e13f44e28171001a124408a8cf90222328c3a98d0f1a22277c56e8ad907e22882006c56f0d5608bc2a883cf075605c462d838f02f208b432383291e5612547a384fd138a07d40bf8667065e32a401483ab0a720ca40c18007063e00320c1c7851ac105fe2b7872d18123a6c2d78351096e37420b8c38f0ade05c2006cd11001905e62b786ab045a266c32341718d5608b423a864682bb00a440b415b82fe20ca0abc15702b625840e7895a82b7075c0e98a9482af2a7c56281d112d5050e59b81431659053629f8e04825b180c02b8072805300a466e879a81db097c1aa40c5820216e205ac6cb0591024e310859080d3181432080070caa1e945c7402998e620240148069100102360a281711c0901a604680931e1201a42ae85d50ffe3c1c3be87dd0a8a08dc07b83090366158c1c88dd30b4e168428e408d8ffa184c0148769016a01a42ea85f10c361d5c3a8874f0e0a2d1c37c808d1e2a1f742ae82370efa268406283090366200c1f982ef0ed6178c1ed80f508b21f02046c5f10baa02343ff40c5846e0c240d981831b1102360468f070fb9023631c808c816b27743a28092811b08dc0ad406980d2201c0498613049e02d406285550119031604980290c262f8c21b856d0a9e093c2ae877d0aaa200c0968888816b184c3b48be30ffd01a631c80930baa093c31e855d100e153c2b68f070efa1f7411b80f703660c2466986d50da61b5c35a86c30e2a05e43fe8e5b06420ef42aa8391100604b43ac81571e62223c5a786c107c2268c271806881272034783855d0fba14f43be408d811a3c1c3f0408d805202340e4881910363d8404980b50e8a273205ac81b061208dc36285db043e133c4348883103d024e2a484931042175418481b3046e18ec1718565104a17b405a8c770d66176c12e871f0e4e1c140cb82c10d0a1adc3ab809303b2185c2108680816b133c2698194811b15743c040618c72054a014c0610052201a030c3cf016a02340308c730aaa18f42a782f102ee15b42d48a19081616bc0d680c503fa0cfc41c40c58a0e37441c38491022a0ed205ac08d005201846398cdd0aba2fc4281874517e61f342d280c518ca288a046c02900c202d44034029805202340898bba811b00a409f8bb70b5e018463985770aaa33742ae808d04661d1446889c103350236030855d19ba155463980ed02ba2edc014808d0312121c2d7800103420a840a641a18aee15d43a282db0336277c1618aed14462b9c4f78aeb153a21d469a80770322225c34b414d80c231cc000855501da0574014808d0312121c2bb84771b5a053452a8eb30af228bc26489931bbe0fc44908b26829b0e1c732408d8e8a33e2014c06102ba15dc2ae808d0052140c0a6402980c203b40ae8491011a2edc66e8ba50b5e31cc2bb85550e8e18f42ad8f0700aa38bc0a680291d8a068408d809f020506862ba874513c61ebc0cd8209099505363a280c4811b03b40308491031231cc2bb85550e8e156c5dd8f0700aa0f2c0d0810d14b60d5c0a6810305460d4c7328921011a2c7c5938d5d1405068607684910aaa156c02a8e2f1ac1066e16d85770a02277c3dd8af2831301846448c730aee15543dd866482bb2fcc03040ed80c22fcc01e40a399d21242030c15d0aaa018424880a305e2045438740a38aba20346398cdd014615545dd8f07060e145c0cd87990ef61f9407687e880c3) (ReplayFast.packedGroup 6 0x260440341d78e42201a0eac31d100d074e328880683a3095c40341cf8962201a0e5c4ab100d071e1ec8806838b0f5c40341c38cf2201a0e0cd0b100d06f66b78806836f0f7c40341b597b6201a0d9c6ab100d06be63d880683573d3c403417782ee201a060c0c1100d069e3878806834b3ce440341a39e52201a0d0cef9100d066677f880683231034403418f8b76201a0c6c495100d061e6d288068307367c403417d9b86201a0bccc17100d016602c880682eb2fd4403417389e6201a0b2c22f100d057e2c2880682b3160c40341538ade201a0a8c56d100d053e2a88806828b08ac403413987a6201a09bc3cf100d04ce1168806823b0f3440341138b26201a074c58d100d038e2ca880681a703dc06940938c3a024a04bc461012d035e2b686aa81ab06bc0db40d396ca0bb428989b2819709444c540c386be0cca060c4fd051d02fe193804a80d30c641038068817b119438b8457072a167a05dc079029d02e6190801a816f2bd408480570f15028630185b31dca0f6c7634089879e124412d8c2281031da440040778da202ea037c1c516cd018e1e2821b0a22120201dc8bb1be203a2018ca53026628e2010c06f1eb1007658a89c3026e28e2002c01d027e00c4010848901de00ec61181ab085610cc1c2800517de02fc0f183b4807700ec00e8031004203bc03b80630866219203bc01d09123b3c0104063827e3ddc5c080d31a6100ee01080311cb2007409f84850912308c101837f17d500c600e8489006210cc0108f77022a059406b4031804203bc018831917dd00c601080ef0062069c00e8489016e0082018c31905c1008600e8021034e00ec01081a701de0b84651826b1c9e00840d380ef05c209ac012c06b0005008600e80310856008409f8125017a0cac0334021803a10ac3a1842d091203bc25a818d05b600940108bf302260cca010c01b004216e40a88158806300c403b80ef00c501de018801d08663ddc24486270e8612140be807700f222a203bcf77030e33e42448595090a04e400080a11676054c51c846f155e0ddc05c403180ee00c414980ef010232041704081803a24c409f8080806300c404482cb017b019c12181c1060902260188077000a03bc17080bf011204541b940899eee007203bc01d05a200ee2198f76806300740778031010e06ac48a8ea280630074002848901de00c455389f90076018e16f843c807700040c88b0b00ee243c312861f0c4e030c0a88b1714560ddc0658c6a8063007400d80ef0b72332c0e08e0f01a614cc10a40258b2a04740c6401d9b022eb401d80ef17ce16540128e11028238ec70a80630112001c0008ccb01aa278c00e803102ea16e40a28b0b162e25bc51583770332074c0a880b98f9a02e4111408981de05047088be7004a284416c862500ae02240e38d9481130304033403b81de189c73c4025804a00ec018805716be2db201dc03b1dee05d45dc408186e6049201dc0ef096a0502012c0ef028202040438089004e05cc0038175096a187c3138595007618fc0bc857f004a162c05e81a101c60eb205ec57f0c7e165405e8a5f01c606c205ec307083a1f343f4818f197207ac41a82610926175c1ed83f70b5a204a012c17302ea009c0448081004a12d430f8627007605e42bf863f000e0c1c0778183017a098c0af418f861a1e1a0c1c0ef07ee00140af41798ae209cc19c403b8112021c25a8081000e0c1c4fa83330c8616cc667823d038204142c580fd16ea352410b803b06823cea0bac2cf194905ce0b98ef7010e00020b9c21f05d627d40778ef7004e02045dc82d90c4a187c149829702ea190c5d6862d066205ca0bac307035227547a241738e8627d40008a011676270c0a08199004a02240408413165a25dc51c83770066074c065818282df2514737854682bb0c34223415782ea36420a9c29109061214542414f932e217448c41498626000a089c147199d00de2a880370292190c3db82cf18d22f840898d631dca053c7c083aa8227190c3db80fd021612c40da83731dc1039e088811510d901fe0fd8a8880e333c43e1402b8056008c218843480970ba43b7830b0a322ffc399401b80361d1446885750c7e012c355855100f9006e468801b0e8a19c423285751d063024337804b00e200f403f87ff01ce1fe43f384d70781039e07b8a4d06461f5c3ed87ef0fa901c60d285eb0f9a068465788550fee054c425404b8cde012c21d80530b7e17fc08481050b56277c16d807081772a2c6038b1281372f4c197801a80a7105c0744021828e0bfa00dc0530036008430385ff0c1215d40e08be908ca026c10a821902e639bc60c807f004a00f42c3883b05e6207a04dc6090c1610ec2df8ef3187e042445d407195ca26b409b8a2280a716fc677404b81d233e4276401b865e181c00d88290c161f1c2ff882d009617442df85af19ce1e0c02983070626192c4e387a10ec61cac38c88270bde063c2a6882a80a716fc779404b82f2006e00d860b00e2012c01085ff00a6182c3bc85bf01360c1c779409b8c16181c2ff86090bd616bc00183130f9e068c3e58797168a1d943b187050e32364c4de87c9099e135c3e68e3d16ae2dac3b0876c80e3012c00d85bf19ce199c59980210c1617fc029c41f0f9d012e2ff8609086d00b618980528037006c2ff86090b7a00b42308cc2805b)) (q (ReplayFast.packedGroup 6 0x6c00b8ed50ffd006e01a803f0036017419987dd007a0c9c0ca80330052269c257403380be25bc64c8e8b0706157c0e483950632059c0668d5500aa28ac71788bb136a02440198065009a27e202ec1950fba00d401e803f072a0c9c02e879b02ce028403488011006202415d887e80bb06543ee80bf007900fe3be8195007a158408b87dc807b203400dc01b006b005c3ff401b8fba006c01a81950b821df401e88090e8a17442fe87c0807b0654784803d0b821df400387fd0bfe18a4267833d00c61cf44028b47019232c43e040358b82019a00dc0bd1001005e00b87dd003600660ca8019007e15842a189a70f361df418785971b3217d40c987c0803700fc01a83130036180c66483211d0e1dbc5e5809480370c4c11e8195007e158400d85431002000c78889431996324c19080f501f203f40a38e871966202420c864510060af40e6403f8136203201ac09b101a00d43fe839104de1e3a01ac0350f3606542b18bbd0ede19d400c8b450ef900d600c81950ac61dfc3ce83910bb20c3c02e887901ea17e4038401b832a005c047809b0fb9005e052819500ea005c01a82e3032a20043cd8bf300360c840fb4017807e1df401a80a500c20e442b188010172005a030c0a500ea065201fc035032a110c01f80a500c201d440040618632157c02f85ff000e18fc1718857173a01842e68c7d03e609c409040a585c606546df806b060e157c02f81b9006a110c01f85ff000e18fc2ba82b90162162c0904035901a00d428b405d80ba166c2cc8bc5089d01762f38879033a1d7201ac195101a02ec5e68543072202940e48563088618d41838dbf0c8a059c0d880351d721bf40aa82e7099e3454268878f100a01743fe8601015502ee1c887130eca1dcc32e8bd90b46166422782e50bcd029640681950a2e0c343be40a1863230dc1a788c6812b0e44050409394ea04d2047c47703e902060d48153088620343a2818702f20c8406987bf0f321f943bd82350462312c0a784cf056e11b40da81c10c6204cc217407581ee118404a816c80e7053c1d840618c7e15d429b4053800e03b424b404782a605140618174807f1ffc404803f0ba21d143fe87c10be2018201fcbf30ffe202440081950ba20efa00bc0f70301004604d8017027e0044088813d02a2008e09b804680231d1400b813d02a204fc008848703c6006c06b820303ce05dc7518cf903c204cc011803f022a0544023c1e3034d00fe69581fb035204c2011c0170022121c00d81e102ee33e409f848503ce04f406b8ea302a2078c1018001020e26bc0848e9304f207ec0d4896713d22884068808f1355004606b8017027a0544008818c803f01d40d44017802e007c00d81510c7e008c0d94025892205346b04023823607e41d0800c803f005c0bb80df1ac2007c00d81770c7e080c0af849101d6071c0f3843c803f005c00d81a50cce05dc00081510c7e007c03c8203023e038c0e9819b007e38bc0588bce803f05dc06f8d61002f06ac000801b034a199c0a8863f003e005c52d8d1f029e173200bc01703d5007e0a8818c802f079c00b81a50036199c000863f021e3c6c1fd80a5000e01e400d810f090605dc6f6866701ae13e415881fb0a1607840d440178002042c086837b008e0772000c15102ae000400f810901260094000801f020e04240db40018126005c00f8455000218fc03980530bfe008c0c7819a80a7005c00f8469000205440678e6f01023c040294081802e007c039846908a6024c0a8863f0cce020421d87b30fa6066c12081888103005c333801f0002033c737880108d2114c0498073021e043407f845501ea033c4df89bb035a23c423d80810f5a236c065823702b9020631f831904ca04bc11480f3068a074465d879280e7000400b8469003e114c03980bb0a6a1f640678e6f010226ea05dc09303f901ce04980010bfe07f4011c00700e618a401181ce8127040400fc151029e079200bce9102a206fc0c8400182a21d7c21b817903de00040fc81b4800305443af84371bfa2d7c77b81870c7e024c06a8621037a03ac2ff81af02f2054431f832f0b82075c2f28001092e09fc3c680ba800305e40f781f90e8a1704106814f0b962d4c0a881870c26005c127801f021e05bc00040bb8052066c05d8118816b14a403e80a280030d8415a8001032e02d2055c359190500c60188b14814731840ea4051810e028a01ac0dd0ef9008602f81bb062a00645c9824b0256390412781c905c6000c18886dd0d1a1b6c34a8e890042080c0288e4f028d00860018035000200844a480ab129d04ae00c824f03920b8c18a800306221b7434686bd1d1203f411e8ed703762e4c1258885020a042c7278b7100a2080c1078941000205bc110405184a2014409541fd8052000a0afc15f0421023604f85b5011a0a9a09acb15026a270a098ca21148e04c44d541fb97e6006c4ef8c1108ca1ffc0ca809b06421e6c0fbc7fd0fba0e4418041f58886118473d40898112201a004c009100d076e0ed8806805b00b44034037806e201a006c00d100d07c61cb88068027004c403412d825a201a06dc0db100d07be129880683db198440340d781ae201a0f5cf47100d007e00f880680e701cc4034185830a201a0f3c4fd100d067e0cf880683c713d440341e1930a201a0eec9c9100d00e601c880683b3) (q (ReplayFast.packedGroup 6 0x3bbc00780270a2a1f7a003c017000a000c0a781371e56079c0008307001207741da839303b2398469380b28007001400b813703ce00041838009000e08ec61b800303ba3524614802301b6075402884a10389000e0028017001200041838c37047604dc02f805b00060044017808b0252038a001c005002e000c1c3800c8007001400b8137029e00640714001832a0004001400f800a005c09b814f033d000600b8005001e04dc0f3814f00120c64009810f1dce00044108e470f01004e00b81a30ffd0046092886c801f003c00480030632002e016800a801f0524004c79b001600243fe8195000a346400785ed002615a400881e90fc100460028569049e346430980110bda175401086770f01004e00785ed0c6e175430985690cc61dc43b78b470cea004c00a89b70b2e144c28787dd046e058c22282ee802b0c2c3ee4013968a00843be400f802e003c009813b0bb215a400a80210f12152c187859703e2250a00ac13b0fd60ee40254013802e079c002400f802e00140f3801a80130fbc127800900ce003c00b80050c8604dc0a78ee71936040464b8079022a16d42de8024801f005c0028013018100260028017026e0fbc6438c990026036a002c017000a003c3208015020211540048030802b003c0028d710039003e007800480130054002801d00560022016c7dd00d6145a014c017047a00b418981471925002600b8153029e002408e817c800300044124027800216e200fc001141900760008472803700044234013800211d2007c00108e1002e000880c8013053c0a981d1002604e40894005802a005c02c8801000a156433583890a7600240ef838901ca10e2004c015002e016440080050ab219ac1c4853b00ae10c40ef804f024602140a78012800b0054004800510f602a47a88632800b005400280171002038c0a180ef039d00260028015002e016440080090152112c071852d0285002600a801b00123a440058e0d003900260028015002e009c5d68cdb0012047403d8c8a8013005c0ea801f08b5001600a80050036005c4008015001215640ac866b00ae00140078059029e01f40d8807f0a12027c0228e4f0205002604382771ec61052002c00f0002005400b817f000a3a342598039001202b2007c0151002009c748800b001e2fdc01480c7003b000400e8ca7074d00a60008b97018a00047468603172e01b40808029066602da013c1b1166d006673980e8802b000400a801908e60fbc0198ed50caa0ccc2dc80271c76328c01a89b5006e03ec0848105020e02bc13e89f912de28ac11f869f11d900de00084731ca613b4208809c806b000432080171c9a02d47294027800200543208017004e02d40a78f350ecd009e000801908e600540198ed50caa16e41998027100100ce00080150ece006400a8641002e040422a8031831e019a013c03b00ed007e080810903f9006600a8019003e2e5c00c8ca5004e200200fc017020204240838bd700063a44014823f16ea058401c4019800200543208017003228d40ef801f02020234023835d000e019a00fc0010ece005200cc0150c82005c400801f0406028c00c808308be16d42de83e3029a009e3b48b3280330064400401f9002159c00ccc191cde247a00ac001100211c400c8015003e00c4013401f8002005400c84711002007c018ce6f0ab10056000801908e224ec51a801f00620bd400a4031800211c400c8a8f1e8620040188bf9087e2faa018c001003211c451a801f151e3d0c04f88011276005c335806f02463c6c1cf81c2803300042388017006600c400e80a901c209dc00c4031800211c4019803112ee270c71d893b002e053c71c868b0d2a00d42988037074e28e400a8109020a07c40018a01194634b45784037802e02a413b8112806b005c0a7893b0386067c00a80a9074d00ce00084711276005c706804102a6010c0a784988063384408380e1074d007e000847114a624ec00b8a8f024e270c03c82030146053c1088072802b0004199801702a6053c4008a5b135e011426f8015014e026400f810903be08442ac401f802e000c0d0801e804f00c42b3809314a500660a081d50305002600b800906263b5401b40098012000411d8017000e05a423981d71d210026000801708e2002449d80188013005c02c8001002e06640a98471059e181411d814f000e1edc2e6802702b60acc0418209041e05ec073849900922f1c5d680b117c2002401e4027800e052a00cc7b7171e345c1678605029e001c0a980d90316137c35483e504161cbc1a140058c0a05cc2ef81ed04ce0014315401182e2006442080210fc100060ca80170022200400b8033000200fc3a2818500d6005c01a85ff035e18fc001812d00ae009c0b280531aaa072a000c017006606bc418803f00020fac00b81af0022000432d8745030a020402687810be61f1201fc01700660cbc0bc40338136005c0008809007e00cc3ff404d802e00043f0403380661f7201fc03f002e066403580970fb900fe00b80010ffd00f6199819b02b605ac2784005802e03c4002803d071200fa01ec005007a005c0788385007f079c21c403d802e388c0ec81da800b005c07880051c4610dc6748e770112038a01ac017030e0044000846c806736fc04b401b802e079c0c381b108d500663368170802f005c00c801a802f) (ReplayFast.packedGroup 1 0x17000a000400481e7000600a40ca800700be007c186800b0f7e21443208d19072a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20523 : (runProg 6 (evenMask 217) (s20523,get4 s20523 0) p20523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h79 h87 h96 h102 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u39 := (R (R (R (R (R Z5598 u32 32) u42 42) u96 96) u103 103) u106 106)
  have good : Claims4 f s20523 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1162 87),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u87 Z1162 87),(R u87 Z1162 87)⟩,Z2222,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z371 68),Z6002,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,(R (R Z7467 u64 64) u128 128),Z1339,Z1339⟩,(R (R Z2478 u47 47) u64 64),Z3355⟩,⟨⟨(R u78 Z635 78),(R Z6554 u110 110),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,(R (R Z7762 u64 64) u128 128),Z1497,Z1497⟩,Z2713,Z3725⟩,⟨⟨(R u87 Z956 87),Z6907,(R u87 Z956 87),(R u87 Z956 87)⟩,(R u68 Z1854 68),Z2892,(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5629 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z7238,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,Z2259,Z3092⟩,⟨⟨(R u65 Z427 65),(R (R Z6166 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z7525,Z1377,Z1377⟩,Z2576,Z3470⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6654,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1553,(R (R Z7822 u64 64) u128 128),Z1553,Z1553⟩,(R u53 Z2736 53),Z3776⟩,⟨⟨(R u68 Z1004 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u102 Z1957 102),(R u57 Z2920 57),(R (R Z5345 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5647 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z7304 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2294 u106 106),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6314,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1410,Z7633,Z1410,Z1410⟩,Z2645,Z3563⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6716,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u65 Z1700 65),(R u53 Z2754 53),Z3829⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R Z7034 u47 47),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R (R u39 Z2003 39) u47 47),(R u121 Z2939 121),(R (R (R (R Z5433 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z5774 u42 42) u106 106),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1316,Z7415,Z1316,Z1316⟩,Z2351,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),Z6406,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1446 u96 96),(R (R Z7696 u64 64) u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2679,Z3620⟩,⟨⟨Z899,Z6820,Z899,Z899⟩,(R (R Z1816 u67 67) u103 103),(R u53 Z2808 53),Z3875⟩,⟨⟨Z1113,Z7089,Z1113,Z1113⟩,(R u57 Z2102 57),(R u121 Z2976 121),(R (R Z5513 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1166 87),Z7179,(R u87 Z1166 87),(R u87 Z1166 87)⟩,Z2226,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z378 68),Z6042,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R (R Z7483 u47 47) u110 110),Z1347,Z1347⟩,Z2498,Z3373⟩,⟨⟨(R u78 Z681 78),(R (R Z6567 u64 64) u128 128),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1505,(R (R Z7781 u64 64) u128 128),Z1505,Z1505⟩,Z2717,Z3730⟩,⟨⟨(R u4 Z973 4),Z6922,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u68 Z1862 68),Z2901,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5633 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1211 87),(R Z7262 u47 47),(R u87 Z1211 87),(R u87 Z1211 87)⟩,(R Z2268 u42 42),(R Z3099 u128 128)⟩,⟨⟨Z436,(R Z6224 u47 47),Z436,Z436⟩,⟨Z1384,(R (R Z7551 u64 64) u128 128),Z1384,Z1384⟩,Z2599,Z3489⟩,⟨⟨(R u15 Z708 15),(R (R Z6672 u64 64) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1572 15),(R (R Z7836 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u117 Z2740 117),Z3784⟩,⟨⟨(R u68 Z1012 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u102 Z1969 102),(R u57 Z2927 57),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5652 u32 32) u96 96),Z225,Z225⟩,⟨(R u121 Z1279 121),(R (R Z7361 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2318 u47 47),(R Z3179 u64 64)⟩,⟨⟨Z546,Z6330,Z546,Z546⟩,⟨(R Z1420 u32 32),(R (R Z7659 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2660,Z3583⟩,⟨⟨(R u65 Z843 65),(R (R Z6747 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1734 u2 2) u38 38) u42 42),(R u53 Z2760 53),Z3837⟩,⟨⟨Z1076,Z7042,Z1076,Z1076⟩,(R Z2056 u38 38),(R u121 Z2943 121),(R (R Z5437 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5779 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,(R (R Z7422 u64 64) u128 128),Z1322,Z1322⟩,Z2439,Z3257⟩,⟨⟨(R u68 Z586 68),Z6466,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,(R (R Z7717 u64 64) u128 128),Z1469,Z1469⟩,Z2684,Z3637⟩,⟨⟨(R Z911 u66 66),(R (R Z6838 u64 64) u128 128),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u4 Z1825 4),(R u53 (R u39 Z2820 39) 53),Z3879⟩,⟨⟨Z1120,Z7118,Z1120,Z1120⟩,(R u121 Z2126 121),(R Z2998 u106 106),(R (R Z5517 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5620 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1175 87),Z7193,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2234,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z6100 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R (R Z7488 u64 64) u128 128),Z1364,Z1364⟩,(R (R Z2506 u110 110) u128 128),Z3412⟩,⟨⟨(R u78 Z689 78),(R Z6614 u110 110),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z7791 u47 47) u110 110),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2724 53),Z3737⟩,⟨⟨(R u4 Z982 4),Z6933,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u53 (R u39 Z1885 39) 53),Z2908,(R (R Z5150 u42 42) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z5637 u32 32) u96 96),Z175,Z175⟩,⟨Z1224,(R (R Z7286 u64 64) u128 128),Z1224,Z1224⟩,Z2278,(R Z3103 u128 128)⟩,⟨⟨(R u78 Z472 78),Z6254,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1390,(R (R Z7577 u64 64) u128 128),Z1390,Z1390⟩,Z2606,Z3505⟩,⟨⟨(R u15 Z716 15),(R (R Z6688 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u87 Z1597 87),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u117 Z2744 117),Z3801⟩,⟨⟨Z1023,(R (R Z7000 u64 64) u128 128),Z1023,Z1023⟩,(R (R u102 Z1974 102) u110 110),(R u121 Z2931 121),(R (R Z5375 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u38 38),(R (R Z5762 u42 42) u106 106),(R (R (R Z254 u2 2) u14 14) u38 38),(R (R (R Z254 u2 2) u14 14) u38 38)⟩,⟨Z1299,(R (R Z7392 u47 47) u110 110),Z1299,Z1299⟩,Z2332,Z3183⟩,⟨⟨(R u4 Z555 4),Z6350,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1429,(R (R Z7681 u64 64) u128 128),Z1429,Z1429⟩,Z2667,Z3591⟩,⟨⟨(R u65 Z854 65),Z6780,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z1750 102),(R u117 (R u102 Z2782 102) 117),Z3859⟩,⟨⟨Z1088,Z7068,Z1088,Z1088⟩,(R u102 Z2071 102),(R u57 Z2947 57),(R (R Z5441 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5954,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z7434,Z1328,Z1328⟩,(R (R Z2451 u79 79) u103 103),(R Z3261 u128 128)⟩,⟨⟨(R u68 Z592 68),(R (R Z6490 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1473,Z1473⟩,Z2701,Z3683⟩,⟨⟨(R Z916 u66 66),(R (R Z6862 u64 64) u128 128),(R Z916 u66 66),(R Z916 u66 66)⟩,(R u4 Z1833 4),(R u117 Z2843 117),Z3883⟩,⟨⟨Z1126,Z7131,Z1126,Z1126⟩,Z2198,(R u57 Z3002 57),(R (R Z5542 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5625 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1179 87),(R (R Z7201 u64 64) u128 128),(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2240,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z418 65),Z6130,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z7516,Z1373,Z1373⟩,(R u121 (R u117 Z2544 117) 121),Z3418⟩,⟨⟨(R u78 Z699 78),Z6634,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1543 78),Z7797,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2729 53),Z3756⟩,⟨⟨(R u4 Z989 4),Z6937,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u117 Z1914 117),(R u57 Z2914 57),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5641 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2290 u106 106),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z499 15),Z6298,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1398,(R (R Z7604 u64 64) u128 128),Z1398,Z1398⟩,Z2613,Z3546⟩,⟨⟨Z758,(R Z6702 u47 47),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2749 117),Z3823⟩,⟨⟨(R u117 Z1056 117),(R (R Z7026 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u39 Z1990 39),(R u121 Z2935 121),Z5405⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5768 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1310,Z7400,Z1310,Z1310⟩,(R Z2344 u110 110),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z6386 u110 110),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),Z7690,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2672,Z3596⟩,⟨⟨(R Z887 u2 2),(R (R Z6792 u64 64) u128 128),(R Z887 u2 2),(R Z887 u2 2)⟩,Z1799,(R u117 Z2786 117),Z3866⟩,⟨⟨Z1098,Z7074,Z1098,Z1098⟩,(R Z2081 u103 103),(R u57 Z2953 57),(R (R Z5469 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z361 68),Z5978,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R (R Z7443 u64 64) u128 128),Z1335,Z1335⟩,Z2465,Z3341⟩,⟨⟨(R u78 Z631 78),Z6514,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,(R (R Z7747 u64 64) u128 128),Z1485,Z1485⟩,Z2706,Z3692⟩,⟨⟨(R Z941 u3 3),(R (R Z6883 u64 64) u128 128),(R Z941 u3 3),(R Z941 u3 3)⟩,(R u4 Z1838 4),Z2878,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R u87 Z1157 87),(R (R Z7144 u64 64) u128 128),(R u87 Z1157 87),(R u87 Z1157 87)⟩,Z2217,(R u57 Z3012 57),(R (R Z5548 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1163 87),(R (R Z7172 u64 64) u128 128),(R u87 Z1163 87),(R u87 Z1163 87)⟩,Z2223,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z372 68),Z6006,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,(R (R Z7473 u64 64) u128 128),Z1340,Z1340⟩,Z2485,Z3357⟩,⟨⟨(R Z651 u79 79),Z6562,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1498,(R (R (R Z7765 u64 64) u110 110) u128 128),Z1498,Z1498⟩,Z2714,Z3726⟩,⟨⟨(R u87 Z961 87),Z6908,(R u87 Z961 87),(R u87 Z961 87)⟩,(R u68 Z1857 68),Z2895,(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5630 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1205 u23 23),(R (R Z7247 u64 64) u128 128),(R Z1205 u23 23),(R Z1205 u23 23)⟩,(R Z2264 u42 42),Z3093⟩,⟨⟨(R u65 Z428 65),(R (R Z6168 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z7529,Z1378,Z1378⟩,Z2581,Z3471⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z6658 u110 110),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u15 Z1565 15),(R (R Z7826 u64 64) u128 128),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2737 117),Z3778⟩,⟨⟨(R u68 Z1006 68),(R (R Z6958 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u102 Z1962 102),(R u57 Z2921 57),(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5648 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),(R (R Z7306 u64 64) u128 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z543 u67 67),Z6318,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1415 u32 32),(R (R Z7642 u64 64) u128 128),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2648,Z3566⟩,⟨⟨Z811,Z6719,Z811,Z811⟩,(R u65 Z1703 65),(R u53 Z2755 53),Z3830⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,Z2030,(R u121 Z2940 121),(R (R Z5434 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R (R Z5775 u42 42) u106 106),Z334,Z334⟩,⟨Z1317,Z7417,Z1317,Z1317⟩,Z2428,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z580 68),Z6430,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z7702 u47 47),Z1447,Z1447⟩,Z2680,Z3632⟩,⟨⟨Z901,Z6823,Z901,Z901⟩,(R (R Z1817 u67 67) u103 103),(R u53 (R u39 Z2809 39) 53),Z3876⟩,⟨⟨Z1114,Z7093,Z1114,Z1114⟩,(R u121 Z2121 121),(R u121 Z2977 121),(R (R Z5514 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1167 87),(R (R Z7187 u64 64) u128 128),(R u87 Z1167 87),(R u87 Z1167 87)⟩,Z2228,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z379 68),Z6054,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,(R (R (R Z7485 u64 64) u110 110) u128 128),Z1349,Z1349⟩,(R (R Z2501 u110 110) u128 128),Z3375⟩,⟨⟨(R u78 Z683 78),(R (R Z6568 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1507,(R (R Z7786 u64 64) u128 128),Z1507,Z1507⟩,Z2718,Z3732⟩,⟨⟨(R u4 Z976 4),Z6923,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1863 68),Z2904,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5634 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1212 87),(R (R Z7264 u64 64) u128 128),(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2273,(R Z3100 u128 128)⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6226,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1386,(R (R Z7556 u64 64) u128 128),Z1386,Z1386⟩,Z2600,Z3495⟩,⟨⟨(R u15 Z710 15),(R Z6674 u110 110),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u87 Z1590 87),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u117 Z2741 117),Z3786⟩,⟨⟨(R u68 Z1013 68),Z6982,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R u102 Z1971 102) u110 110),(R u57 Z2928 57),(R (R Z5351 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z5757 u42 42) u106 106),Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z7367 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2319 u47 47),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z548 4),Z6342,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1422,(R (R Z7666 u64 64) u128 128),Z1422,Z1422⟩,Z2661,Z3585⟩,⟨⟨(R u65 Z845 65),Z6756,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1736 u2 2) u42 42),(R u53 Z2762 53),Z3840⟩,⟨⟨Z1079,Z7043,Z1079,Z1079⟩,(R u102 Z2067 102),(R u121 Z2944 121),(R (R Z5438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5783 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z7428,Z1325,Z1325⟩,(R Z2448 u103 103),(R Z3258 u128 128)⟩,⟨⟨(R u68 Z587 68),(R Z6478 u110 110),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,(R (R Z7722 u64 64) u128 128),Z1470,Z1470⟩,Z2693,Z3641⟩,⟨⟨(R Z913 u66 66),Z6839,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u4 Z1827 4),(R u117 Z2833 117),Z3880⟩,⟨⟨Z1123,Z7122,Z1123,Z1123⟩,(R u121 Z2128 121),Z2999,(R (R Z5518 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5621 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1176 87),Z7194,(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2236,Z3052⟩,⟨⟨(R u1 Z396 1),Z6110,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,Z7502,Z1368,Z1368⟩,(R u57 (R u53 Z2512 53) 57),Z3413⟩,⟨⟨(R u78 Z690 78),(R (R Z6626 u64 64) u128 128),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2725 53),Z3738⟩,⟨⟨(R u4 Z984 4),Z6934,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u117 (R u102 Z1903 102) 117),(R Z2909 u128 128),(R (R Z5154 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5638 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1234 u96 96),(R (R Z7287 u47 47) u110 110),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2285,(R Z3104 u128 128)⟩,⟨⟨(R u78 Z478 78),(R Z6278 u110 110),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1391,(R (R Z7587 u64 64) u128 128),Z1391,Z1391⟩,Z2607,Z3530⟩,⟨⟨(R u15 Z717 15),(R Z6694 u110 110),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2745 117),Z3803⟩,⟨⟨(R u53 Z1032 53),(R Z7006 u47 47),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R u102 Z1975 102) u110 110),(R u121 Z2932 121),(R (R Z5376 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5763 u42 42) u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1300,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1300,Z1300⟩,Z2334,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u4 Z557 4),Z6358,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1430,(R (R (R Z7684 u64 64) u110 110) u128 128),Z1430,Z1430⟩,Z2668,Z3593⟩,⟨⟨Z859,Z6781,Z859,Z859⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2783 117),Z3860⟩,⟨⟨Z1090,Z7069,Z1090,Z1090⟩,(R u102 Z2072 102),(R u57 Z2948 57),(R (R Z5442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5962,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,Z7436,Z1329,Z1329⟩,(R (R Z2452 u79 79) u103 103),Z3317⟩,⟨⟨Z595,(R (R Z6491 u64 64) u128 128),Z595,Z595⟩,⟨Z1474,(R (R Z7732 u64 64) u128 128),Z1474,Z1474⟩,Z2703,Z3684⟩,⟨⟨Z917,(R (R Z6868 u64 64) u128 128),Z917,Z917⟩,(R u4 Z1834 4),(R u117 (R u87 Z2845 87) 117),Z3884⟩,⟨⟨Z1127,Z7132,Z1127,Z1127⟩,(R Z2212 u47 47),(R u57 Z3003 57),(R (R Z5543 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5626 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1180 87),(R (R Z7226 u64 64) u128 128),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2241,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z421 65),Z6150,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,Z7520,Z1374,Z1374⟩,(R u121 (R u117 Z2550 117) 121),Z3420⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6646,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1545 78),Z7801,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2731 53),Z3762⟩,⟨⟨(R u4 Z990 4),Z6940,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u117 Z1917 117),(R u57 Z2917 57),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5643 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1265 121),(R (R Z7292 u64 64) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2291 u106 106),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z512 15),Z6302,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1403,(R (R Z7617 u64 64) u128 128),Z1403,Z1403⟩,Z2623,Z3547⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2750 117),Z3826⟩,⟨⟨(R u117 Z1058 117),(R (R Z7030 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u39 Z1996 39),(R u121 Z2936 121),Z5409⟩⟩,⟨⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5769 u42 42) u106 106),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1311,Z7401,Z1311,Z1311⟩,(R Z2345 u110 110),Z3211⟩,⟨⟨(R u4 Z564 4),Z6394,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1442 u96 96),Z7691,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2675,Z3601⟩,⟨⟨Z892,Z6797,Z892,Z892⟩,(R (R Z1813 u67 67) u103 103),(R u117 (R u102 Z2787 102) 117),Z3868⟩,⟨⟨Z1101,Z7076,Z1101,Z1101⟩,Z2083,(R u57 Z2955 57),(R (R Z5470 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z365 68),Z5982,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R (R Z7452 u64 64) u128 128),Z1336,Z1336⟩,Z2467,Z3351⟩,⟨⟨(R u78 Z632 78),(R (R Z6530 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,(R (R Z7753 u64 64) u128 128),Z1487,Z1487⟩,Z2707,Z3696⟩,⟨⟨(R u87 Z948 87),(R (R Z6900 u64 64) u128 128),(R u87 Z948 87),(R u87 Z948 87)⟩,(R u68 Z1848 68),(R Z2880 u64 64),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u87 Z1158 87),(R (R Z7157 u64 64) u128 128),(R u87 Z1158 87),(R u87 Z1158 87)⟩,Z2219,(R u57 Z3013 57),Z5564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5612 u32 32) u42 42) u96 96) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1164 87),Z7173,(R u87 Z1164 87),(R u87 Z1164 87)⟩,Z2224,(R u121 Z3029 121)⟩,⟨⟨(R u68 Z373 68),Z6022,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,(R (R Z7478 u64 64) u128 128),Z1341,Z1341⟩,Z2487,Z3359⟩,⟨⟨(R u78 Z679 78),(R (R Z6565 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1499,(R (R (R Z7767 u47 47) u64 64) u128 128),Z1499,Z1499⟩,Z2715,Z3727⟩,⟨⟨(R Z967 u67 67),(R (R Z6916 u64 64) u128 128),(R Z967 u67 67),(R Z967 u67 67)⟩,(R u68 Z1859 68),Z2897,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5631 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1207 u23 23) u32 32),Z7252,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,(R Z2266 u42 42),Z3094⟩,⟨⟨(R u65 Z430 65),Z6174,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z7530 u64 64) u128 128),Z1379,Z1379⟩,Z2582,Z3472⟩,⟨⟨(R u15 Z706 15),Z6666,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1566,(R (R (R Z7831 u47 47) u64 64) u128 128),Z1566,Z1566⟩,(R u117 Z2738 117),Z3780⟩,⟨⟨(R u68 Z1008 68),(R (R Z6970 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u102 Z1963 102),(R u57 Z2922 57),(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5650 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),(R (R Z7342 u64 64) u128 128),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2302,Z3177⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z6322,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1418,Z7643,Z1418,Z1418⟩,Z2649,Z3568⟩,⟨⟨(R u1 Z814 1),Z6725,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1706,(R u53 Z2757 53),Z3833⟩,⟨⟨(R u117 Z1067 117),(R (R Z7036 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u39 Z2038 39),(R u121 Z2941 121),(R (R Z5435 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5776 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,Z7418,Z1319,Z1319⟩,Z2430,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z581 68),Z6442,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,(R (R Z7704 u64 64) u128 128),Z1450,Z1450⟩,Z2681,Z3633⟩,⟨⟨Z903,(R (R Z6828 u64 64) u128 128),Z903,Z903⟩,Z1818,(R u53 Z2817 53),Z3877⟩,⟨⟨Z1115,Z7108,Z1115,Z1115⟩,(R u121 Z2123 121),(R u121 Z2979 121),(R (R Z5515 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1169 87),Z7191,(R u87 Z1169 87),(R u87 Z1169 87)⟩,Z2232,(R u121 Z3039 121)⟩,⟨⟨Z387,Z6078,Z387,Z387⟩,⟨Z1358,(R Z7486 u47 47),Z1358,Z1358⟩,(R (R Z2503 u110 110) u128 128),Z3376⟩,⟨⟨(R u78 Z684 78),(R Z6592 u47 47),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1509,(R Z7788 u47 47),Z1509,Z1509⟩,(R u53 Z2721 53),Z3733⟩,⟨⟨(R u4 Z978 4),(R Z6929 u47 47),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1864 68),(R Z2906 u128 128),(R (R Z5148 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5635 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1215 87),(R (R Z7271 u64 64) u128 128),(R u87 Z1215 87),(R u87 Z1215 87)⟩,Z2274,(R Z3101 u128 128)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z6232 u64 64) u128 128),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1387,(R (R Z7560 u64 64) u128 128),Z1387,Z1387⟩,Z2601,Z3498⟩,⟨⟨(R u15 Z711 15),Z6682,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1592,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1592,Z1592⟩,(R u117 Z2742 117),Z3787⟩,⟨⟨(R u68 Z1015 68),(R (R Z6991 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R u102 Z1972 102) u110 110),(R u57 Z2929 57),(R (R Z5373 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5759 u42 42) u106 106),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1282,(R (R Z7369 u64 64) u128 128),Z1282,Z1282⟩,Z2320,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z6346 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1423,(R (R Z7672 u64 64) u128 128),Z1423,Z1423⟩,Z2665,Z3586⟩,⟨⟨(R u65 Z849 65),Z6759,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z1738 u2 2) u38 38) u42 42),(R u117 Z2780 117),Z3854⟩,⟨⟨Z1081,Z7048,Z1081,Z1081⟩,(R u102 Z2068 102),(R u121 Z2945 121),(R (R Z5439 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5785 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R Z7431 u47 47),Z1326,Z1326⟩,(R (R Z2449 u79 79) u103 103),(R Z3259 u128 128)⟩,⟨⟨(R u68 Z589 68),Z6486,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,(R (R Z7726 u64 64) u128 128),Z1471,Z1471⟩,Z2694,Z3642⟩,⟨⟨(R Z914 u66 66),(R (R Z6847 u64 64) u128 128),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u4 Z1828 4),(R u117 Z2834 117),Z3881⟩,⟨⟨Z1124,Z7126,Z1124,Z1124⟩,(R Z2131 u106 106),(R u57 Z3000 57),(R (R Z5519 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5622 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u87 Z1177 87),Z7196,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2237,Z3072⟩,⟨⟨(R u1 Z398 1),Z6114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z7503,Z1370,Z1370⟩,(R u57 (R u53 Z2518 53) 57),Z3415⟩,⟨⟨(R u78 Z692 78),(R (R Z6628 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2726 53),Z3739⟩,⟨⟨(R u4 Z986 4),Z6935,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u117 (R u102 Z1905 102) 117),(R Z2910 u128 128),(R (R Z5155 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5639 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2287,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6286,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1393,(R (R Z7596 u64 64) u128 128),Z1393,Z1393⟩,Z2608,Z3531⟩,⟨⟨(R u15 Z719 15),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1659,(R (R Z7848 u64 64) u128 128),Z1659,Z1659⟩,(R u117 Z2747 117),Z3806⟩,⟨⟨(R u53 Z1033 53),(R (R Z7008 u64 64) u128 128),(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R (R u102 Z1976 102) u110 110),(R u121 Z2933 121),(R (R Z5379 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 (R u78 Z263 78) 102),(R (R Z5764 u42 42) u106 106),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1302,(R (R Z7397 u64 64) u128 128),Z1302,Z1302⟩,Z2336,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z560 4),Z6362,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1435,(R (R (R Z7686 u47 47) u64 64) u128 128),Z1435,Z1435⟩,Z2670,Z3594⟩,⟨⟨Z864,Z6782,Z864,Z864⟩,(R u39 Z1782 39),(R u117 Z2784 117),Z3861⟩,⟨⟨Z1092,Z7071,Z1092,Z1092⟩,Z2073,(R u57 Z2950 57),(R (R Z5464 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5966,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,Z7438,Z1330,Z1330⟩,(R (R Z2453 u79 79) u103 103),Z3331⟩,⟨⟨Z599,(R (R Z6492 u64 64) u128 128),Z599,Z599⟩,⟨Z1476,(R Z7738 u47 47),Z1476,Z1476⟩,Z2704,Z3686⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z6873 u64 64) u128 128),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,(R u4 Z1836 4),(R u117 (R u87 Z2847 87) 117),Z3886⟩,⟨⟨Z1128,Z7135,Z1128,Z1128⟩,(R Z2215 u47 47),(R u57 Z3010 57),(R (R Z5544 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R Z5627 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1181 87),(R Z7235 u47 47),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2242,Z3086⟩,⟨⟨(R u65 Z422 65),(R Z6154 u110 110),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R (R Z7521 u64 64) u128 128),Z1375,Z1375⟩,(R u121 (R u117 Z2551 117) 121),Z3422⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z6650 u64 64) u128 128),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1546 78),(R (R Z7802 u64 64) u128 128),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2732 53),Z3763⟩,⟨⟨(R u68 Z999 68),Z6941,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u102 Z1951 102),(R u57 Z2918 57),(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5644 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),Z7297,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2292 u106 106),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z517 u3 3),Z6306,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1404,(R (R Z7622 u64 64) u128 128),Z1404,Z1404⟩,Z2634,Z3548⟩,⟨⟨(R u78 Z797 78),(R (R Z6710 u64 64) u128 128),(R u78 Z797 78),(R u78 Z797 78)⟩,(R u65 Z1694 65),(R u117 Z2751 117),Z3827⟩,⟨⟨(R u117 Z1059 117),(R (R Z7031 u47 47) u110 110),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R u39 Z1998 39) u47 47),(R u121 Z2937 121),Z5412⟩⟩,⟨⟨⟨(R u102 Z270 102),(R (R Z5770 u42 42) u106 106),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1313,Z7409,Z1313,Z1313⟩,(R Z2346 u110 110),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z6400 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1443 u96 96),Z7692,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2677,Z3602⟩,⟨⟨Z895,(R (R Z6805 u64 64) u128 128),Z895,Z895⟩,(R (R Z1814 u67 67) u103 103),(R u117 Z2788 117),Z3873⟩,⟨⟨Z1103,Z7077,Z1103,Z1103⟩,(R u57 Z2095 57),(R u121 Z2973 121),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z5990,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z7458 u47 47),Z1337,Z1337⟩,Z2469,Z3352⟩,⟨⟨(R u78 Z633 78),(R (R Z6532 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,Z7757,Z1495,Z1495⟩,Z2709,Z3716⟩,⟨⟨(R u87 Z950 87),Z6901,(R u87 Z950 87),(R u87 Z950 87)⟩,(R u68 Z1851 68),(R Z2881 u64 64),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106)⟩,⟨⟨(R u87 Z1160 87),(R (R Z7162 u64 64) u128 128),(R u87 Z1160 87),(R u87 Z1160 87)⟩,Z2220,(R u57 Z3015 57),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u87 Z1165 87),Z7178,(R u87 Z1165 87),(R u87 Z1165 87)⟩,Z2225,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z6028 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z7482 u64 64) u128 128),Z1346,Z1346⟩,Z2489,Z3372⟩,⟨⟨(R u78 Z680 78),(R (R Z6566 u64 64) u128 128),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1500,(R (R Z7768 u64 64) u128 128),Z1500,Z1500⟩,Z2716,Z3729⟩,⟨⟨Z970,Z6917,Z970,Z970⟩,(R u68 Z1860 68),Z2898,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5632 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1209 87),(R (R Z7256 u64 64) u128 128),(R u87 Z1209 87),(R u87 Z1209 87)⟩,Z2267,Z3098⟩,⟨⟨(R u65 Z431 65),Z6194,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R (R Z7538 u64 64) u128 128),Z1381,Z1381⟩,Z2585,Z3488⟩,⟨⟨(R u15 Z707 15),(R (R Z6670 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1569 15),(R (R Z7832 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2739 117),Z3783⟩,⟨⟨(R u68 Z1010 68),(R Z6979 u47 47),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u102 Z1966 102),(R u57 Z2926 57),(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5651 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),Z7343,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2316 u47 47),Z3178⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6326,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1419 u32 32),(R (R Z7651 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2658,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z6730 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1712,(R u53 Z2758 53),Z3835⟩,⟨⟨(R u117 Z1069 117),Z7038,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2047,(R u121 Z2942 121),(R (R Z5436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5777 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1320,Z7421,Z1320,Z1320⟩,Z2433,Z3256⟩,⟨⟨(R u68 Z583 68),Z6450,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1455,(R (R Z7711 u64 64) u128 128),Z1455,Z1455⟩,Z2683,Z3635⟩,⟨⟨Z908,Z6829,Z908,Z908⟩,(R u4 Z1822 4),(R u53 (R u39 Z2818 39) 53),Z3878⟩,⟨⟨Z1116,(R (R Z7117 u64 64) u128 128),Z1116,Z1116⟩,(R u121 Z2125 121),(R u121 Z2981 121),(R (R Z5516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5619 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1172 87),Z7192,(R u87 Z1172 87),(R u87 Z1172 87)⟩,Z2233,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z6098 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R (R (R Z7487 u47 47) u64 64) u128 128),Z1363,Z1363⟩,(R (R Z2504 u110 110) u128 128),Z3380⟩,⟨⟨(R u78 Z686 78),(R (R Z6600 u64 64) u128 128),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1518,(R (R Z7790 u64 64) u128 128),Z1518,Z1518⟩,(R u53 Z2722 53),Z3735⟩,⟨⟨(R u4 Z980 4),(R (R Z6931 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1871,(R Z2907 u128 128),(R (R Z5149 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5636 u32 32) u96 96),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u87 Z1218 87),(R (R Z7282 u64 64) u128 128),(R u87 Z1218 87),(R u87 Z1218 87)⟩,Z2276,Z3102⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z6234,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1389,(R (R (R Z7565 u47 47) u64 64) u128 128),Z1389,Z1389⟩,Z2602,Z3501⟩,⟨⟨(R u15 Z713 15),(R (R Z6686 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u87 Z1594 87),(R (R Z7842 u64 64) u128 128),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u117 Z2743 117),Z3791⟩,⟨⟨(R u68 Z1016 68),Z6995,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u102 Z1973 102),(R u121 Z2930 121),(R (R Z5374 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u14 14) u38 38),(R (R Z5761 u42 42) u106 106),(R (R (R Z250 u2 2) u14 14) u38 38),(R (R (R Z250 u2 2) u14 14) u38 38)⟩,⟨Z1288,(R (R Z7387 u64 64) u128 128),Z1288,Z1288⟩,(R Z2321 u47 47),(R Z3182 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z6348 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1424,(R (R Z7677 u64 64) u128 128),Z1424,Z1424⟩,Z2666,Z3589⟩,⟨⟨(R u65 Z851 65),(R (R Z6763 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u102 Z1744 102),(R u117 Z2781 117),Z3858⟩,⟨⟨Z1087,(R (R Z7052 u64 64) u128 128),Z1087,Z1087⟩,(R u102 Z2070 102),Z2946,(R (R Z5440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5786 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1327,(R (R Z7433 u64 64) u128 128),Z1327,Z1327⟩,(R Z2450 u79 79),(R Z3260 u128 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z6489 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,(R (R (R Z7729 u64 64) u110 110) u128 128),Z1472,Z1472⟩,Z2697,Z3644⟩,⟨⟨(R Z915 u66 66),(R (R Z6855 u64 64) u128 128),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u4 Z1831 4),(R u117 (R u87 Z2836 87) 117),Z3882⟩,⟨⟨Z1125,(R (R Z7127 u64 64) u128 128),Z1125,Z1125⟩,Z2189,(R u57 Z3001 57),(R (R Z5520 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5623 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1178 87),Z7197,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2238,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z415 65),Z6126,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z7511 u64 64) u128 128),Z1372,Z1372⟩,(R u121 (R u117 Z2538 117) 121),Z3417⟩,⟨⟨(R u78 Z695 78),Z6630,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),(R (R Z7796 u64 64) u128 128),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2728 53),Z3741⟩,⟨⟨(R u4 Z987 4),Z6936,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u117 (R u102 Z1907 102) 117),(R Z2911 u128 128),(R (R Z5314 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5640 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),(R Z7290 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2289 u106 106),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z493,Z6294,Z493,Z493⟩,⟨Z1394,(R Z7602 u47 47),Z1394,Z1394⟩,Z2611,Z3534⟩,⟨⟨(R u15 Z722 15),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2748 117),Z3809⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z7015 u64 64) u128 128),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,(R u39 Z1984 39),(R u121 Z2934 121),(R (R Z5380 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z264 102),(R (R Z5765 u42 42) u106 106),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1305,Z7398,Z1305,Z1305⟩,(R Z2342 u110 110),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u4 Z561 4),Z6378,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1436,(R (R Z7687 u64 64) u128 128),Z1436,Z1436⟩,Z2671,Z3595⟩,⟨⟨Z882,Z6787,Z882,Z882⟩,(R Z1789 u3 3),(R u117 (R u102 Z2785 102) 117),Z3862⟩,⟨⟨Z1093,Z7072,Z1093,Z1093⟩,Z2076,(R u57 Z2951 57),(R (R Z5468 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5974,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,Z7439,Z1331,Z1331⟩,Z2454,Z3337⟩,⟨⟨(R u15 Z615 15),Z6494,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1479,(R (R Z7740 u64 64) u128 128),Z1479,Z1479⟩,Z2705,Z3691⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R u4 Z1837 4),Z2859,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u87 Z1156 87),(R (R Z7136 u64 64) u128 128),(R u87 Z1156 87),(R u87 Z1156 87)⟩,Z2216,(R u57 Z3011 57),(R (R Z5547 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R (R Z5628 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R (R Z7237 u64 64) u128 128),Z1182,Z1182⟩,Z2248,Z3088⟩,⟨⟨(R u65 Z424 65),Z6162,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z7522,Z1376,Z1376⟩,Z2560,Z3425⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z6652 u64 64) u128 128),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1548 u96 96),(R (R Z7817 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2735 53),Z3775⟩,⟨⟨(R u68 Z1002 68),(R Z6943 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u102 Z1954 102),(R u57 Z2919 57),(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5645 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z7298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2293,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6310,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1409,(R (R Z7626 u64 64) u128 128),Z1409,Z1409⟩,Z2639,Z3550⟩,⟨⟨(R u78 Z799 78),Z6714,(R u78 Z799 78),(R u78 Z799 78)⟩,(R u65 Z1698 65),(R u117 Z2752 117),Z3828⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R (R u39 Z2001 39) u47 47),(R u121 Z2938 121),(R (R Z5418 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u102 (R u78 Z274 78) 102),(R (R Z5771 u42 42) u106 106),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1315,(R (R Z7410 u64 64) u128 128),Z1315,Z1315⟩,Z2347,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z574 68),Z6402,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1445 u96 96),Z7695,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2678,Z3613⟩,⟨⟨Z897,(R (R Z6817 u64 64) u128 128),Z897,Z897⟩,(R Z1815 u67 67),(R u117 (R u102 Z2789 102) 117),Z3874⟩,⟨⟨Z1107,(R (R Z7081 u64 64) u128 128),Z1107,Z1107⟩,(R u57 Z2100 57),(R u121 Z2974 121),(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z367 68),Z5994,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R (R Z7460 u64 64) u128 128),Z1338,Z1338⟩,Z2472,Z3353⟩,⟨⟨(R u78 Z634 78),Z6550,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1496,(R (R Z7758 u64 64) u128 128),Z1496,Z1496⟩,Z2710,Z3722⟩,⟨⟨(R u87 Z954 87),Z6902,(R u87 Z954 87),(R u87 Z954 87)⟩,(R u68 Z1853 68),(R Z2883 u64 64),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u87 Z1161 87),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u87 Z1161 87),(R u87 Z1161 87)⟩,Z2221,(R u121 Z3026 121),(R (R (R (R Z5609 u32 32) u42 42) u96 96) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20523 ok20523)
