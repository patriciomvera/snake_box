import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30340 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 1153030368069730352) (lf 286725)) (node (lf 2617548835) (lf 981902372551442460) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 1026938369496318038) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016101) (lf 846766893925957644) (lf 16712016101) (lf 16712016101))) (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 119858310889516) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 124806381305876) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8117423154432903200782) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 119855827861558) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 16643981364) (lf 11879686289) (lf 11879686289)) (node (lf 135804116066455) (lf 1044959919126413348) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 6936696430122569564182) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 33537051025421) (lf 125353386082400) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 117661435084876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523538511) (lf 1022438074980466758) (lf 8523538511) (lf 8523538511)) (node (lf 3260687) (lf 8560118000500578123808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3277145) (lf 8117504242315940200504) (lf 1597573)) (node (lf 125905692565667) (lf 94568603549726) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 1144050653250650208) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 936852081955274764) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 113258757996572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 95663954493486) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412365) (lf 1022424877619511318) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 936833390257324052) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 14362386518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1116994970222805046) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 140752723427366) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 7010591492808599076886) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454287) (lf 837756396002066460) (lf 18144022454287) (lf 18144022454287)) (node (lf 16912982202) (lf 14362083414) (lf 16912982202) (lf 16912982202)) (node (lf 12986944727638820388896) (lf 1130531064583618652) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277083) (lf 8560226086891635212320) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3359079) (lf 1153040264479834172) (lf 1351813)) (node (lf 127005338427555) (lf 112160789856286) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 124807723646988) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 990869989521260558) (lf 2072813) (lf 2072813))) (node (node (lf 113810124955787) (lf 927836090164428844) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062952877965025444) (lf 119858445107246) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794259) (lf 1130517866014703642) (lf 1794259) (lf 1794259)) (node (lf 2072821) (lf 140748494503956) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 17046741118) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 125351037239350) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1022424879901212728) (lf 1810525) (lf 1810525)) (node (lf 141304358953151) (lf 7010483408616565243930) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4228112407) (lf 426012) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 17046683744) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 103358119706636) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375405) (lf 1153022670682914852) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335897) (lf 3252619) (lf 335897) (lf 335897)) (node (lf 7046897705) (lf 9371909846634584522782) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 1022420479036063758) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906709713) (lf 7010483402019495477262) (lf 15906709713) (lf 15906709713))) (node (node (lf 5436088337) (lf 1089588) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 1035923578652721198) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915823812) (lf 1022435873407041568) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114783959) (lf 1044938474622779412) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194820747) (lf 981902375437156438) (lf 120407194820747) (lf 120407194820747)) (node (lf 94905178124558541550600218) (lf 139650460008506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305367) (lf 140752723607612) (lf 6510305367) (lf 6510305367)) (node (lf 3547567) (lf 1153024869035114522) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802154638) (lf 14630469660) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 1144026463994642508) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 855768595756695564) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 8117414160427787976742) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286727) (lf 3227975) (lf 1153049059767681072) (lf 286727)) (node (lf 12013838499) (lf 119853210615836) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016073) (lf 846767993437601804) (lf 16712016073) (lf 16712016073))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 124807723646996) (lf 43435743043599) (lf 43435743043599)) (node (lf 111830139851395718072385586) (lf 8117504219226196017166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182728842672787832836) (lf 126452763508790) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 117654187327540) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 1022418281623388198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812360920) (lf 7969714098252183502870) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537319477269) (lf 138547525812320) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 126457528238156) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913153246644708950046) (lf 1022435876628267088) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3195157) (lf 7969840204539308245024) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1153042463234687032) (lf 1204363)) (node (lf 1026915284114751620) (lf 9297942726354516951070) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 17181925475) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 140750105313292) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017453136398098436) (lf 138547391594524) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238057828838834188) (lf 95663954509870) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632502292496) (lf 1022438071759241238) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 792721498568917012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 786437) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 14362001462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 1022424879364341808) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 7010609507207108591638) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 34636831121431) (lf 86867861291036) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 78066667864076) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 1153042461624074272) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3309929) (lf 8117504250012521594950) (lf 188423)) (node (lf 1035923583082487942) (lf 10603986974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698520779) (lf 124809334456332) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 6789077437138304417806) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842263877932630150) (lf 1026915281966759980) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 139649654702126) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 828759092217905172) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 1135032458745249846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718605901) (lf 1022438074040942648) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204511772862) (lf 1153009475872096282) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 105014166282395) (lf 138546787024924) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044462) (lf 136354877866086) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 114354578161676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 6789194543922755797030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 9372062969021915398174) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301387) (lf 1022431474152505358) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248886993) (lf 6936723447322287325198) (lf 17248886993) (lf 17248886993))) (node (node (lf 14026940559) (lf 117656670355508) (lf 14026940559) (lf 14026940559)) (node (lf 855780697969049742) (lf 442420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48934106587207) (lf 1044959918857977888) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164312) (lf 140750642249748) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837756402512576650) (lf 1035945570965700694) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 927843784262795322) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510272591) (lf 1130517868430622782) (lf 6510272591) (lf 6510272591)) (node (lf 3227913) (lf 6789194540624220913696) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793625) (lf 16643981340) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931139) (lf 9371909873022863589454) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 140747823333388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 1153042462026727462) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 8117414170323392626744) (lf 548875)) (node (lf 8338730055520019054755) (lf 136347495694364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1135026961187078234) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 936845484885409804) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 95666437472284) (lf 10403045515) (lf 10403045515)) (node (lf 12550758563) (lf 8043744281021662281772) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 124809334456340) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 828744798566531092) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 12483338298) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 1135026961187029044) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 1130507971215212582) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 6789140491931134230550) (lf 2056315) (lf 2056315))) (node (node (lf 51131384602653) (lf 1144039658604183652) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 1044959922079203408) (lf 6510321697) (lf 6510321697)) (node (lf 3162391) (lf 7674701306558673305632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8560145037491505184828) (lf 1597587)) (node (lf 56628003266595) (lf 1144001175226843166) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564270277) (lf 124804904730636) (lf 14564270277) (lf 14564270277)) (node (lf 1126029664382959786) (lf 990900775847247884) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 81604190059559036492267526) (lf 963857190602063902) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 102266258800686) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858316945) (lf 1130491477735243802) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 936836688792256532) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 15301910628) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 16912449590) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 1130524464560963632) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 8117423158830949711894) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4228128799) (lf 11543085084) (lf 4228128799) (lf 4228128799)) (node (lf 34638576082975) (lf 126458467762266) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 828740400519954444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3506539) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 138549069316126) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 124804099375118) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 1153003977508569102) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 95666437521454) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 7896134300734210031662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 855785088431357972) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029859676187) (lf 981897977390645326) (lf 50029859676187) (lf 50029859676187)) (node (lf 16644513944) (lf 112162668904506) (lf 16644513944) (lf 16644513944)) (node (lf 53332555702301) (lf 140749837393976) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050873) (lf 6936804518712649908250) (lf 17249050873) (lf 17249050873))) (node (node (lf 87421577519247) (lf 138546787041308) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 17180033036) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 1153018272770555942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 1026915279751774252) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 1044959917650018318) (lf 130306960662733) (lf 130306960662733)) (node (lf 140753327947984) (lf 1153018271159943182) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 936845490254913678) (lf 126452763508788) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 11215841098488869093392) (lf 102261024309300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 5903651740395191353366) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 981886983751221386) (lf 1144031962157006934) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399583387) (lf 981886979791339578) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510207007) (lf 1022431477776384068) (lf 6510207007) (lf 6510207007)) (node (lf 3178765) (lf 8117360113933724549152) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164750401552) (lf 1144026463994478620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8412634141899923931268) (lf 1026933971449806926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757233557544) (lf 855771894291628044) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309881) (lf 8560118009296671146032) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 8117423177522647384120) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1135032458745249820) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 9372081016405773746266) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 972878680487821324) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 8925921308) (lf 13624369291) (lf 13624369291)) (node (lf 26941055131685) (lf 9371927868729675431980) (lf 26941055131685) (lf 26941055131685)) (node (lf 114363102478478) (lf 1022401787874983958) (lf 114363102478478) (lf 114363102478478)) (node (lf 2023635) (lf 720660604922314772) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 13691297868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102266595197074) (lf 139646433230900) (lf 102266595197074) (lf 102266595197074)) (node (lf 12691900407449987383320) (lf 1130517866820010022) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007675) (lf 8117315072439892623382) (lf 1007675) (lf 1007675))) (node (node (lf 51131384569869) (lf 1144040758250029158) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 136353267253326) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555800657) (lf 1044959922616074328) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293463) (lf 8117450185926272122912) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3391845) (lf 1153030368875036732) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1144001175226859550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 124806381305868) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 720654007852498958) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723245044522893318) (lf 94561490010119) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8707709976289488486564) (lf 9150422825756193669166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 941365585509941392) (lf 1022420479841370138) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980582645) (lf 140748226035732) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 16644104312) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 117654187327542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241050) (lf 140749300523056) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345000124) (lf 1153030366324899862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080595983) (lf 1135001672419213340) (lf 2080595983) (lf 2080595983)) (node (lf 69823216672815) (lf 15301640288) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 87963077869580) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227943) (lf 1153018272636338212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 927828391100006430) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 1022407284896333838) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735119) (lf 8117261024846317568014) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731789) (lf 963865986829303854) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155303) (lf 9371873826633658515502) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482309) (lf 1022424878290599968) (lf 16443482309) (lf 16443482309)) (node (lf 17114800375) (lf 855787287454646292) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590831888008332066826) (lf 1117005966212005966) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1022425979681292348) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 7010609509406131847194) (lf 3260675) (lf 3260675))) (node (node (lf 7010483411371519295630) (lf 102261024309276) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 9298140910026889052236) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185963206) (lf 990874387567788044) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3391797) (lf 7674674288259443916838) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 124804904730644) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140753059315888) (lf 1153022669206519822) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1812127763) (lf 113258623778870) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 14630469684) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283625) (lf 1153006177068728342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521691) (lf 1035947770123173978) (lf 51129505521691) (lf 51129505521691)) (node (lf 102816351084699) (lf 1135009369001033786) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107619359) (lf 140752723673156) (lf 6107619359) (lf 6107619359)) (node (lf 3293453) (lf 7010591498306157215776) (lf 3293453) (lf 3293453))) (node (node (lf 10805821584) (lf 1026933971449659420) (lf 10805821584) (lf 10805821584)) (node (lf 98531217785703672605851654) (lf 981902372954128470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 1044923081459761164) (lf 16712016103) (lf 16712016103)) (node (lf 3473723) (lf 1153024870511509552) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 1153035865627951152) (lf 548869)) (node (lf 87650737709102135901454371) (lf 117654187327516) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 1035945568885276758) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 972867685371379724) (lf 15638241481) (lf 15638241481))) (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 11745468587) (lf 11543511084) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 124806918242324) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1153025967741452302) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 8926265398) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 16912449588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068102) (lf 140752723410980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303956185273) (lf 7010483406417541988374) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069837) (lf 126452763508832) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 119860458373196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5839118367) (lf 1044959921408114758) (lf 5839118367) (lf 5839118367)) (node (lf 3293455) (lf 1153022670414479392) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3293529) (lf 1153035866164822072) (lf 1138823)) (node (lf 774711505958748292) (lf 783713200071098398) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047094345) (lf 1144052852273938528) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 972880879511109644) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 117656804573212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 11677384750) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12396644407632502292552) (lf 1022425977131155478) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 972862187813158932) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 1144016568389681206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885001) (lf 140754334040102) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 7674674279463350894614) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 10603446300) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198956) (lf 125358687682646) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 140754334482524) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 8117540257918819696672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1613957) (lf 3408231) (lf 1153042463503122492) (lf 1613957)) (node (lf 783718705347707014) (lf 113260301500446) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996939) (lf 124807857881100) (lf 5167996939) (lf 5167996939)) (node (lf 1941709) (lf 5682272792713718054926) (lf 1941709) (lf 1941709))) (node (node (lf 113811198828687) (lf 963864887183458348) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 11677728814) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1022435873004388378) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 828753594659684372) (lf 2007269) (lf 2007269))) (node (node (lf 14563877015) (lf 17046683655) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 138546787385398) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817037) (lf 1022431476971077688) (lf 53332555817037) (lf 53332555817037)) (node (lf 140754603163894) (lf 7674566195271317061658) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 4228112399) (lf 125351036878876) (lf 4228112399) (lf 4228112399)) (node (lf 140200551866527) (lf 126459138850916) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229124) (lf 104457765552140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 7010609514903689986084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598041) (lf 3375481) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 981871586628550686) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 1022421578547707918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248919761) (lf 7969714093854136991758) (lf 17248919761) (lf 17248919761))) (node (node (lf 5436219409) (lf 1105972) (lf 5436219409) (lf 5436219409)) (node (lf 855780697969082534) (lf 1135002771931267118) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 134155184259268) (lf 1130522264463933472) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577781975) (lf 140750105313300) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073901723) (lf 117656670437462) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178115550791936065562) (lf 918836585008037946) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510305359) (lf 140754334220348) (lf 6510305359) (lf 6510305359)) (node (lf 3383707) (lf 8117504225823265783834) (lf 3383707) (lf 3383707))) (node (node (lf 855771350710796430) (lf 786460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953832472922519257092) (lf 8043744299713359953998) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 936833390257324044) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359031) (lf 1153024869840420902) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7010609525898806263864) (lf 548871)) (node (lf 11476983971) (lf 1144034160575987740) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 9372081014206750490710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016041) (lf 855775192826560524) (lf 16712016041) (lf 16712016041))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 139649520484396) (lf 11745452195) (lf 11745452195)) (node (lf 5302181903) (lf 124807857881108) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 1153035863346249742) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 136348368306230) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 1144031961552699444) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270018969750) (lf 1022420480646676518) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445854497302812360888) (lf 8117288050842128351254) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 139646433230853) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860085) (lf 136353133035596) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932064948254) (lf 1130522267685158992) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3227925) (lf 8117414157129253093408) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3539291) (lf 7231979464182001549372) (lf 1335435)) (node (lf 1026915284316102788) (lf 837756396002246686) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14564270279) (lf 124804099325964) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 990896377800671244) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 10604290078) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 1026916379263418414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632502259728) (lf 1044959918186889238) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 828750296124751892) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1089632) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 14630469686) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241869851) (lf 1022425978875985968) (lf 6241869851) (lf 6241869851)) (node (lf 14020088513050138345532) (lf 8117414151631694954518) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214846487) (lf 1144001175226662940) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 139652339056726) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 720654007852449804) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 6789149506826970382372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3359083) (lf 1153035867104346182) (lf 319495)) (node (lf 1035923583015338118) (lf 125354929586206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 127558583386124) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 7010438366023221690382) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581174406) (lf 1035922481221517356) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 8043699246124900122670) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 140754333941786) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 846773490995822612) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454294) (lf 1035940073407561804) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11511308765289616048152) (lf 1144039658134208566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398229021) (lf 1044959920468590648) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304359002361) (lf 6936714446720102334490) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88521357582479) (lf 442396) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044446) (lf 138553901154406) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892455) (lf 118753161543692) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 6936768496512700645414) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3473785) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 95669054717996) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 1130517865209397262) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248886961) (lf 8117315068041846112270) (lf 17248886961) (lf 17248886961))) (node (node (lf 11879587985) (lf 119855693643828) (lf 11879587985) (lf 11879587985)) (node (lf 855780147877691534) (lf 6442893364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 140752723378208) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164280) (lf 990900775847247892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 981871590588432522) (lf 1035945571099918422) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105016045559963) (lf 9371873833230728282170) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523620439) (lf 1130524465500487742) (lf 8523620439) (lf 8523620439)) (node (lf 3260681) (lf 6936768493214165762080) (lf 3260681) (lf 3260681))) (node (node (lf 10625473221738958618640) (lf 16912449564) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13758963909) (lf 981897974907617358) (lf 13758963909) (lf 13758963909)) (node (lf 66527500754985) (lf 792721498568917004) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178809) (lf 6936804530807277813808) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 8560136028093227171896) (lf 286739)) (node (lf 1351717) (lf 138546787385372) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1144034160576036954) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 140749299908620) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 8925904924) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 963864884700430380) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 127558583386132) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007219) (lf 846759197344448532) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 12483354682) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 1144034160575987764) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438467608) (lf 1022424878693253158) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 6936714444521079078934) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 1144039658738401380) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 119860592590926) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 140752723771472) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 7969849211738563002400) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1153025970828460092) (lf 1597603)) (node (lf 56628540203047) (lf 10603642910) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 124805307432972) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 990906273405468684) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370651179753903570950) (lf 86870344859678) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 7600896323561772761134) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 1022407285701640218) (lf 14027448465) (lf 14027448465)) (node (lf 8389566565) (lf 972865486348091412) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 15436128358) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 17046683702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1044959919931719728) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 1153025968278323222) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 17044242358287) (lf 94564442800156) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 136354072559706) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 855761998686830604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 139648580960286) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1022399588314824718) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 5903651735997144842254) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731791) (lf 95666571755566) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510375) (lf 8043708253324154880046) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836805) (lf 1022418281220735008) (lf 14832836805) (lf 14832836805)) (node (lf 8523800631) (lf 936849882931986452) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 113258623926350) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858360472) (lf 117660227125306) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725987057693) (lf 140754334187576) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304291885304) (lf 7010591495007622332442) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 105014032031895) (lf 139646432886812) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 139654889193596) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 720658405899026444) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 6936804525309719674918) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 1135001672419278892) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629957) (lf 140752723230734) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753327947952) (lf 6936804512115580141582) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 1204243) (lf 138547391594548) (lf 1204243) (lf 1204243)) (node (lf 1369121227842846736) (lf 13690830900) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5839151127) (lf 1022418281489170468) (lf 5839151127) (lf 5839151127)) (node (lf 141303956299961) (lf 6789095455934860443670) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236565) (lf 119855693693018) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 9298140900131284402234) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523620383) (lf 1022435875822960708) (lf 8523620383) (lf 8523620383)) (node (lf 3195149) (lf 8560081971703559094304) (lf 3195149) (lf 3195149))) (node (node (lf 88521290481808) (lf 963883575726948380) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 1135020364117311566) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 936836688792256524) (lf 15638257893) (lf 15638257893)) (node (lf 3359035) (lf 1153022671488221232) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 1153025970560024632) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1144039658134208540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1144039658134208608) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 990893079265738764) (lf 811051) (lf 811051))) (node (node (lf 909820593553129611) (lf 102263507337244) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 33538393350181) (lf 1144008871808598060) (lf 33538393350181) (lf 33538393350181)) (node (lf 114363102445710) (lf 1022405086409916438) (lf 114363102445710) (lf 114363102445710)) (node (lf 2023603) (lf 828746997589819412) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 13691314252) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286629) (lf 12482723894) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384969) (lf 1022435873809694758) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663781805736280076) (lf 1135043454465704056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021037) (lf 138552290541646) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 140752723837016) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326231) (lf 8117459193125526880288) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3424613) (lf 7969930291925018607676) (lf 172037)) (node (lf 88859811120685952419553286) (lf 102265185058846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 124806918242316) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 747675606019375118) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938927759) (lf 94566925910060) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062946280693907620) (lf 112161863598126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 792723697592205332) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959257) (lf 16912523388) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1035945568885194806) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 140754334122032) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9335178535360133824700) (lf 1153042460952985622) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4228112411) (lf 11677319196) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 15435874400) (lf 69823216672799) (lf 69823216672799)) (node (lf 130307766132901) (lf 90162369560588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260711) (lf 6936804524210208047140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 9371873817837565493278) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 1022408384407977998) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 963865984212058158) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269854691524) (lf 1022425977802244128) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712130791) (lf 936852081955274772) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 1117005966346223694) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766861) (lf 1130512370738184252) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326211) (lf 7674692296060883664922) (lf 3326211) (lf 3326211))) (node (node (lf 720663361889681550) (lf 13690830876) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13624729795) (lf 9371927886321861476428) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963174) (lf 720660604922314764) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424565) (lf 8117396146029278461990) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 3154485291) (lf 837764095133827116) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815690) (lf 124805307432980) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 974965) (lf 7010609502809062080526) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 113258757996598) (lf 10403111059) (lf 10403111059)) (node (lf 11879702697) (lf 786484) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283577) (lf 6051252714582900473878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 1117012563281772634) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1144016568389992506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523571279) (lf 140754334285892) (lf 8523571279) (lf 8523571279)) (node (lf 3162383) (lf 7674674284960909033504) (lf 3162383) (lf 3162383))) (node (node (lf 88521290481808) (lf 1035941170838618140) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 8412697199984778100822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 140748226035724) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 8117423173124600873008) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 1153040263674527792) (lf 90119)) (node (lf 11208532131) (lf 1135024762163740700) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1135024762163822678) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 140748494503948) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 124807186710548) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 8117459183229922230286) (lf 811059) (lf 811059))) (node (node (lf 945853788618670227) (lf 9060483126) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466419) (lf 17046683700) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 140754334023716) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956054201) (lf 7231844335302459260950) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51131384569883) (lf 126452897726560) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 13690994764) (lf 1548349) (lf 1548349)) (node (lf 8523538463) (lf 140752723689542) (lf 8523538463) (lf 8523538463)) (node (lf 3326223) (lf 7010609512704666730528) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3342681) (lf 1153040264211398712) (lf 1204359)) (node (lf 8412490009117514285188) (lf 7600842271570151194654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 9372081021903331885156) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 990895278289027084) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 119855693643804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 927837185984872494) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553310987325458780586000) (lf 1130517865746268182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 990876586591076372) (lf 1859763) (lf 1859763))) (node (node (lf 963857191877664902) (lf 14630821978) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93091568025198314593337364) (lf 13690830902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711884953) (lf 1022418282294476848) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347548) (lf 8117396137233185439766) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214846491) (lf 927828389891653660) (lf 2214846491) (lf 2214846491)) (node (lf 138551150198956) (lf 126458199326806) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 140753059471464) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 8560262115688654241824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1153049060572987452) (lf 1105927)) (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 124808529051660) (lf 6107553867) (lf 6107553867)) (node (lf 1941677) (lf 5903633721598635327502) (lf 1941677) (lf 1941677))) (node (node (lf 6420178585566483398790) (lf 981879285692973100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994343) (lf 136351119769646) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1130522264061280282) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 846767993437601812) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 17046757502) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 139646433230902) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725987057755) (lf 1130517868027969592) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153061709118619838) (lf 7969714100451206758426) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88521357615255) (lf 126450682724380) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 138553766936676) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229092) (lf 107756703088652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522861) (lf 1153024869706203172) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3408249) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 9371927861033094037534) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 1022424877082640398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248919729) (lf 8117288046444081840142) (lf 17248919729) (lf 17248919729))) (node (node (lf 10805715087) (lf 112159112134708) (lf 10805715087) (lf 10805715087)) (node (lf 792729753094504590) (lf 1144009971320225838) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134155184308420) (lf 1022438072430329888) (lf 134155184308420) (lf 134155184308420)) (node (lf 2039929) (lf 990896377800671252) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 117656804655190) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 9371864826031473524794) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523620443) (lf 1022424880303865918) (lf 8523620443) (lf 8523620443)) (node (lf 3178761) (lf 6936714450018637217824) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 15301640220) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 963883576398102606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273498697) (lf 972862187813158924) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 7674701309857208188966) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 7674692312553558081592) (lf 155659)) (node (lf 12013854883) (lf 125351037239324) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1026940568519573594) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 828759092217905164) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812045835) (lf 8925904903) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 918828888426643500) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 124808529051668) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 1153042460416114702) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931263069331460) (lf 138547391594550) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3557187603) (lf 119853210615860) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 1130506871703568422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812229816) (lf 8560009908611962896406) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537319477261) (lf 139647037456480) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 138552156323916) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321753) (lf 1022438075651555408) (lf 6510321753) (lf 6510321753)) (node (lf 3277077) (lf 8560136014899087638560) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3162463) (lf 7674701321951836094524) (lf 1597579)) (node (lf 1368103) (lf 10603626526) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 15233875980) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 140750239547404) (lf 2056363) (lf 2056363))) (node (node (lf 25840603766799) (lf 10604306462) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292645) (lf 1116988373153005614) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 140754333909014) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389599349) (lf 846764694902669332) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 786439) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 786486) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586635) (lf 1022431476434206768) (lf 6107586635) (lf 6107586635)) (node (lf 114852565098911132447113276) (lf 1153024868766679062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121423) (lf 94561490010140) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 14630518874) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 747675606019325964) (lf 1859747) (lf 1859747)) (node (lf 3522851) (lf 6936723459416915230756) (lf 3522851) (lf 3522851)))) (node (node (node (lf 581639) (lf 3391851) (lf 8117540284307098763344) (lf 581639)) (node (lf 1384489) (lf 126454441230366) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 17181728780) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 7969669057857863204878) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574514024582) (lf 1135001673023848492) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169894) (lf 918829987938271278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1022407286104293408) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 140749299908628) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 963883578881130574) (lf 1269787) (lf 1269787)) (node (lf 12416516248) (lf 1144040757645852726) (lf 12416516248) (lf 12416516248)) (node (lf 68725718605853) (lf 140749837197368) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249067261) (lf 6936768489915630878746) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282391) (lf 113254932594716) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 120952453234700) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 8117360117232259432486) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3539321) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 783720899605282860) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 1022438071222370318) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638077617) (lf 6936768483318561112078) (lf 15638077617) (lf 15638077617))) (node (node (lf 14027071633) (lf 8926265396) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 126450682740788) (lf 1450033) (lf 1450033)) (node (lf 5973401671) (lf 140754333990944) (lf 5973401671) (lf 5973401671)) (node (lf 13872496543863466033208) (lf 990906273405468692) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 981886983952621714) (lf 1117010364392734806) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399648939) (lf 963872581281824826) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510272543) (lf 140754334236734) (lf 6510272543) (lf 6510272543)) (node (lf 3293449) (lf 7010555469509138186272) (lf 3293449) (lf 3293449))) (node (node (lf 87046200935750735069642768) (lf 17046683676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369576645) (lf 9298140911126400680014) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 828750296124751884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227961) (lf 7010591507102250238000) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 1153024871048380472) (lf 548883)) (node (lf 55528894275619) (lf 139646433230876) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 9298185953719744233562) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 846777889042399244) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3489890311) (lf 13624270987) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 9371909854331165917228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114363102478534) (lf 17181728788) (lf 114363102478534) (lf 114363102478534)) (node (lf 2056439) (lf 972859988789870612) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 927843786880041018) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 125351037239348) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1022425978204897318) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 7010510428015306260502) (lf 1040507) (lf 1040507))) (node (node (lf 51129237020685) (lf 1135033558861054054) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 13825212494) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 140754334384208) (lf 6510288929) (lf 6510288929)) (node (lf 3227927) (lf 8117423164328507850784) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 1153029269363392572) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 927828389891850270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 124805575901196) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 140751984590860) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 8043618181331607306286) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432137) (lf 1022408385213284378) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 990879885126008852) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 15436144742) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1144026463994478646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 140749300326448) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131228) (lf 7674737329858134196246) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696870935) (lf 1035922479140667420) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705567) (lf 138553095848026) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 990869989521211404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 6936768495413189017636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 7896134291938117009438) (lf 7046766631) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 1022401787338113038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 6789095451536813932558) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 11678031918) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155307) (lf 927837187193028654) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443482329) (lf 1022420480244023328) (lf 16443482329) (lf 16443482329)) (node (lf 7986798679) (lf 990893079265738772) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 113258758144078) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858360472) (lf 119859250413626) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725718491165) (lf 1022421581634715708) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 8117396139432208695322) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031887) (lf 12482723868) (lf 105014032031887) (lf 105014032031887)) (node (lf 5570617411) (lf 963882476886474828) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288167) (lf 846759197344448524) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309873) (lf 7010591501604692099110) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 11543167020) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 140754333843470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129757943038128) (lf 7010591488410552565774) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1543675923) (lf 1089590) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227708629008) (lf 13825065012) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 47834326425623) (lf 1022420480512458788) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 6936669408524805292054) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 1026940570734198874) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107619407) (lf 1022438074846249028) (lf 6107619407) (lf 6107619407)) (node (lf 3244301) (lf 1153018272367902752) (lf 3244301) (lf 3244301))) (node (node (lf 88521290481808) (lf 981897974504865820) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 1144027563506270286) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 972865486348091404) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391803) (lf 7010609521500759752752) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1153030368606601272) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1144052852273938460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 1135033558256894048) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 140749836845068) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217707533) (lf 1089564) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 95661135921198) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813011087502) (lf 1022407285433204758) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056419) (lf 846761396367736852) (lf 2056419) (lf 2056419))) (node (node (lf 118208171532435) (lf 13825515598) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 981886979388424246) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885015) (lf 1022438072832983078) (lf 16711885015) (lf 16711885015)) (node (lf 2089211) (lf 1153018271696814102) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 1144052852877934716) (lf 1302559) (lf 1302559)) (node (lf 12685099180) (lf 139651802185806) (lf 12685099180) (lf 12685099180)) (node (lf 53332555735073) (lf 140754334449752) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162395) (lf 7969930276531855818784) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3457381) (lf 1153035866433257532) (lf 303109)) (node (lf 127004935774371) (lf 7600896314765679738910) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302231115) (lf 124807186710540) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 846754799297921038) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 11543814188) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877965025450) (lf 113261375242286) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 6107619411) (lf 1022425977399590938) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 828752495148040212) (lf 2040053) (lf 2040053))) (node (node (lf 5973155865) (lf 16912539772) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 119853210615862) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 1022420481854636088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 6789122479731647971354) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 927837185984806940) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 16643981408) (lf 69823216607263) (lf 69823216607263)) (node (lf 134705812644005) (lf 96760244633612) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 7674674287159932289060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 3825606697) (lf 8043744273325080887326) (lf 3825606697) (lf 3825606697)) (node (lf 51132458688525) (lf 1022413881966198798) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 1035923580867362862) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 981880382721572910) (lf 105015240155279) (lf 105015240155279)) (node (lf 120960776290500) (lf 1022431475360464928) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712130775) (lf 972880879511109652) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407194820755) (lf 1135020364721520718) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 136351925076026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353229) (lf 1044959920737026108) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 7969840201240773361690) (lf 3416479) (lf 3416479))) (node (node (lf 855771900802187414) (lf 13825064988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161600707) (lf 1026932871938179148) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 828746997589819404) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 8560118003799113007142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 3959791659) (lf 112161729380396) (lf 3959791659) (lf 3959791659)) (node (lf 1062970472097464516) (lf 124805575901204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958547) (lf 8117414147233648443406) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 117656670355510) (lf 12013723795) (lf 12013723795)) (node (lf 11879702673) (lf 15301640244) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1022431475628900388) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 6493974572352735019030) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 1135026961925505114) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 9298185936127558189114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107553823) (lf 1022431477910601798) (lf 6107553823) (lf 6107553823)) (node (lf 3211535) (lf 7969822190140798730272) (lf 3211535) (lf 3211535))) (node (node (lf 10805772432) (lf 1135020364117164060) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821735768226848774) (lf 9298140915524447191126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 792723697592205324) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 1153025970023153712) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 1153042462697816112) (lf 155655)) (node (lf 11476967587) (lf 1144031961552699420) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1144031961552781398) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 828753594659684364) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 136350985551916) (lf 12550774955) (lf 12550774955)) (node (lf 5436465167) (lf 124807320944660) (lf 5436465167) (lf 5436465167)) (node (lf 679987) (lf 1153030365788028942) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 125353251864630) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 981902372551442484) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 1022413883576811558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136904835801273) (lf 7305631311597431685142) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 138547391594592) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 125358016593996) (lf 33539064504365) (lf 33539064504365)) (node (lf 8523472927) (lf 140754334302278) (lf 8523472927) (lf 8523472927)) (node (lf 3178773) (lf 7674692299359418548256) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3359067) (lf 8560280143281303289912) (lf 1335431)) (node (lf 1026913085091496068) (lf 8412499010814847860766) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 124805710831654) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1044938474622779404) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017453136196747268) (lf 6442680327) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90673421238059478307651596) (lf 981880382318624814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396576851988690042896) (lf 1022435872735952918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 140747823333396) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 14630838362) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93091568007182266614972436) (lf 13825065014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1117012018962432152) (lf 1022420481317765168) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675347516) (lf 1153022669743390742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022421519) (lf 981871586225405980) (lf 18144022421519) (lf 18144022421519)) (node (lf 16912982188) (lf 136353804124246) (lf 16912982188) (lf 16912982188)) (node (lf 1876195) (lf 140754334580840) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 1153040262600785952) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3457383) (lf 7969930293024530235454) (lf 122887)) (node (lf 1035920284480454790) (lf 119857371365406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 124809065988108) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 6124994650483552600078) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600770206283894702214) (lf 94566926254124) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1022438072027676698) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 855775192826560532) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 112159246516300) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 1035953265466703926) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555816989) (lf 1022435875017654328) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754603163838) (lf 8117288053041151606810) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 88521357615247) (lf 136347495333916) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015844126878) (lf 139653278580836) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003056068993060733092) (lf 108856348934156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408175) (lf 1153025969217847332) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 1144001175227203614) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939107644646129676) (lf 1022425976594284558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906513073) (lf 1153009475066789902) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456911) (lf 113258623778868) (lf 11879456911) (lf 11879456911)) (node (lf 855780697969082510) (lf 9372062977818008420398) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1761367) (lf 1130524463487221792) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 140750239547412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120409073868939) (lf 1026938371845161046) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 8043708259921224646714) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305311) (lf 1022431477373730878) (lf 6510305311) (lf 6510305311)) (node (lf 3211529) (lf 1153011675298037792) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793629) (lf 15435874332) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953940561512800755716) (lf 9298122896727891165262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498665) (lf 990876586591076364) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 8117423167627042734118) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 7969840217733447778360) (lf 286731)) (node (lf 12013887651) (lf 126450683084828) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 1035947767908532314) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 846773490995822604) (lf 909421) (lf 909421))) (node (node (lf 1812062219) (lf 94566925828124) (lf 1812062219) (lf 1812062219)) (node (lf 11745452171) (lf 9150503889449974857772) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 124809065988116) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007267) (lf 720658405899026452) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 139647037456438) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1117012562409111604) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 1022421580158320678) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 1153009475603660822) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129505521677) (lf 1035953267547095140) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 139651667968076) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 1130524466708447312) (lf 6510321745) (lf 6510321745)) (node (lf 3293461) (lf 1153024869437767712) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7969849227131725791292) (lf 1335443)) (node (lf 56628003282983) (lf 1026907583170379806) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 124804636262412) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 972885277557686284) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 927828393717252126) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511147) (lf 1135002771930923054) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448525) (lf 1022405086678351898) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 855771894291628052) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 1106016) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 16643981366) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584816600607743361050) (lf 1022435874480783408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224719069) (lf 7674701301061115166742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214846479) (lf 94561624227868) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705591) (lf 125358956118106) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 792711602964119564) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171591) (lf 3457387) (lf 1153042465382170712) (lf 1171591)) (node (lf 2751782949) (lf 136350046027806) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 17181925388) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8117243010447808053262) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 1144008872278605868) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 9371864819434403758126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 1022408385615937568) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 846777889042399252) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437673631771) (lf 963883579015348302) (lf 32437673631771) (lf 32437673631771)) (node (lf 16644513960) (lf 1144050653250650166) (lf 16644513960) (lf 16644513960)) (node (lf 68725987057741) (lf 140752723574840) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249067257) (lf 1153018271965249562) (lf 17249067257) (lf 17249067257))) (node (node (lf 105014166282383) (lf 126450682740764) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650795946142) (lf 138555109113976) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798918) (lf 127550328307724) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 8560081975002093977638) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 11543150636) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 1130524462279262222) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248690353) (lf 8117360104038119899150) (lf 17248690353) (lf 17248690353))) (node (node (lf 14027202705) (lf 125353251864628) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 12482723892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401623) (lf 1022408385884373028) (lf 5973401623) (lf 5973401623)) (node (lf 141303956300009) (lf 140752253059092) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 981886983952621706) (lf 1135024762902249558) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399648923) (lf 9371909862027747311674) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523620431) (lf 1022425980218163268) (lf 8523620431) (lf 8523620431)) (node (lf 3326217) (lf 7674638256163890004000) (lf 3326217) (lf 3326217))) (node (node (lf 10625756950164884619280) (lf 112156629106716) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369609413) (lf 9371927887421373104206) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 846764694902669324) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277113) (lf 8117396151526836600880) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 7674701319752812838968) (lf 548899)) (node (lf 55528894308389) (lf 1035953265466703900) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 9372063002007264231514) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 855785088431357964) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 9060122652) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 981879283209945132) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 17181925396) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023651) (lf 990874387567788052) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 102263641866298) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 126450683084852) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 1022431475763118118) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 7674593214670058078230) (lf 1007707) (lf 1007707))) (node (node (lf 51131384569877) (lf 1135033558995271782) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 125358150811726) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 1022438076188426328) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 1153025968949411872) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3375461) (lf 8117459208518689669180) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 86867861487646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 124805710135308) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 140752253059084) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590043142) (lf 94566925893676) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 846773498580123812) (lf 837765194645454894) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432081) (lf 1022418280818081818) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1044923081459761172) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 16644087928) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 981897974504865846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126020867820241098) (lf 140752723509296) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345131196) (lf 7969885235038023893014) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080595991) (lf 1116987273641295900) (lf 2080595991) (lf 2080595991)) (node (lf 34638307647519) (lf 139652607492186) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 84664140333068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 7231916400593078714404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 3288670245) (lf 8043708244528061857822) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1022405085873045518) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7010456380421731205134) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 11678048302) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510351) (lf 8486430111093989425198) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 1022421579755667488) (lf 16443449541) (lf 16443449541)) (node (lf 7986798647) (lf 140749836845076) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 1026933973798649934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136351858360472) (lf 12483035194) (lf 136351858360472) (lf 136351858360472)) (node (lf 14832853197) (lf 1022424880169648188) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1153022670011826202) (lf 3227907) (lf 3227907))) (node (node (lf 105014031999119) (lf 981886979388424220) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 981896875395989580) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 855766396733407244) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375413) (lf 7231952430489609371686) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 8560118009301034123428) (lf 94564442882092) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989769924) (lf 124804636262420) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753327751344) (lf 8117396132835138928654) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1812111379) (lf 1105974) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 14362001460) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839052823) (lf 1022421580024102948) (lf 5839052823) (lf 5839052823)) (node (lf 136905775325369) (lf 7010456384819777716246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477275) (lf 1026940570868416602) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911211163) (lf 1026922976333529146) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523571287) (lf 1044959921273897028) (lf 8523571287) (lf 8523571287)) (node (lf 3260685) (lf 6936804522011184791584) (lf 3260685) (lf 3260685))) (node (node (lf 10805821592) (lf 113256140750876) (lf 10805821592) (lf 10805821592)) (node (lf 98530627489893313900199942) (lf 9372081009808703979598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659625) (lf 990879885126008844) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440955) (lf 8117414165925346115632) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 7969930289725995352120) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 6420241643651337650206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 1144040757645852768) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 855787287454646284) (lf 1941731) (lf 1941731))) (node (node (lf 42334217805837) (lf 1105948) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 11677368366) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 1022420479572934678) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 855768595756695572) (lf 2056403) (lf 2056403))) (node (node (lf 711652314142883974) (lf 13825531982) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638464533) (lf 102261024309302) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 1044959919260631078) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056411) (lf 6936804516513626652694) (lf 2056411) (lf 2056411))) (node (node (lf 18144022454295) (lf 86864908501020) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150198956) (lf 119861129461846) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332287299617) (lf 1044959922884509788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 8117504229121800667168) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3539301) (lf 8117540273311982485564) (lf 565253)) (node (lf 127005338443943) (lf 837756398552432670) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996995) (lf 124807320944652) (lf 5167996995) (lf 5167996995)) (node (lf 1941733) (lf 855761998686879758) (lf 1941733) (lf 1941733))) (node (node (lf 113811198713999) (lf 11543830572) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062952877763674276) (lf 117659421818926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761491) (lf 1022431474957811738) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 846766893925957652) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 17046683653) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813337) (lf 1144034160575987766) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 1022421581366280248) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 6936696432321592819738) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080563215) (lf 3624304668) (lf 2080563215) (lf 2080563215)) (node (lf 105015911243935) (lf 16912449632) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 101158828015628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 8117396144929766834212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598033) (lf 3539315) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 963857188119035934) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1022418280012775438) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919785) (lf 6936696425724523053070) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288604689) (lf 8925921332) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904783) (lf 9371927869829187059758) (lf 105015105904783) (lf 105015105904783)) (node (lf 134155184308434) (lf 1130517866417356832) (lf 134155184308434) (lf 134155184308434)) (node (lf 17114783975) (lf 990895278289027092) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776331) (lf 1144027564110495822) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944780) (lf 1130531062436134972) (lf 138553297944780) (lf 138553297944780)) (node (lf 3514795) (lf 8117414153830718210074) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187406) (lf 14362001436) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8338874188302428700867) (lf 1135019264605683788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 846761396367736844) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506485) (lf 7010609516003201613862) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 3154468899) (lf 117659287601196) (lf 3154468899) (lf 3154468899)) (node (lf 1062970472298815684) (lf 124805710135316) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 958515) (lf 1153024868229808142) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 119855693643830) (lf 14161207443) (lf 14161207443)) (node (lf 11879686313) (lf 15435874356) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 1022435873675477028) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 6789122477532624715798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237069845) (lf 125353251864672) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 9372062984415078187066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571231) (lf 1022435875957178438) (lf 8523571231) (lf 8523571231)) (node (lf 3244303) (lf 8117396142730743578656) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 1144027563506122780) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 9371927891819419615318) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 828752495148040204) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 1153029268558086192) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180433986710b861c2c13880ef0086021c85180550bb624f4489893518020e2c4714c019abe34342e68d5a94331a5434686090ce225fe21a870892ef03b404349758ed6358c4ba872116b125d65e2839113c925263b5872112ae358c3008bc50c0225224abc6950d1a1c240a4870a929342541c58b588ed71a54346876b0e1a25dc4a4814719d925264bb868d0d2a1dac38586090c16302438f871d19da2524076899112ea15944bf49498c5619dc6ca894901d6021c84b804f1b0e125c63a848512ad25de34686950ed61c2c3868c0912ee423450c8bfb0d2a1a34386871f0a3a30342bb8c0097f7165c6ca4a198c12182c4bf871f0a3a15ac2b28bfa92ff28644bf508d8d1a1a543b589818a4a1c324bbcc090e3a2f1a4bac97712ea021a4bfc97f1302021a5f8c2330e3a1c841e48bf0984b1ec43b34bf1849234423f2c7f50fc91dae61285f918121c843b58bf11a760e7c17c82b11a0a093c8468d2297e3094412b8d232172341250cc71f0e3a12cc5f88c1b0af630323b5cc250e0e1dac50c50bd828a30a607681fc943319dc50c871f0d3e1a34270846d0abd2f0e28c8b8780ce42f44104a198d3e1a3426f476b9812309433689490e0e36746ca8c290c1228641c2862b0dca313c5c3876b08f615045e14c97992e1da2892c4210276167c28c84ad1997207c64bc861102d2f0e38385f90bc21c445e18c97110621cc39486b52129325e38e8bc70d9e194c38f8baf0d3e1a5442085cf07e615dc2818ba28ed7037401c84210e3e0fc41eb8d87009a325c09b80670ed6214c41085190a2a15845d74b87989e365431584791af6117c5c349499b2a18ac02184791af6313c22f8948984b1a5434686730e1209c460ac1490699264e02782ea932326444c9808698131a74390868d0c0219cc2e282b1073d2df60748086969305240434a198e3e30543908b7d1432054c665871f182a1c8438e8c250d3e1a540b68b4903a615dc604816f8a3a141a0b6c16f005205b25a4cd6d0e422df438e8c25075e2d22891c57b17cd139617c82e689bb137434884e4a2430f741eb84daa1e31c7487850c78e3e1564863511f81d607ea828c4c120a143360a4827101de021a343c71902a6152c34347fd90021ff2423c855108d432e30e90cd0ff1220638c83af21951cfe44087f30d071c5439f868306b944768438872a19f169486750838aa218f404f9082a23712bc24b50e98866021a82bc4490982155c29e50538e42414c1c09057062a0c5c874479d90de1e7288cc7ab222f42f403350538e4218bc148829320a51fb643087ec8fe320c43f847638ec61f0288ac84f0c39444e3229111889a18c2887c6e10e85439e39086a7062a0c5c873853e90eb133401a475d8eba21d2886c76310e61c9a885c28d0c614426223910781861262882c4bf0a0d440e34986a709bd209e4418826906701fc04181f48ebf1d7c419510181f6049a262c6c109bd130e26184c5006943fe39083c30e913c5608883b704663c52285c72102c6418a282c50b0d32141287ec65b0e2a1b4c1dc873ea1f7113c2258034a1f31c5439287cb21ef1c5436786530e7d174e2d285d2a1eb16a420386e30bbd43ce22390daa1e30f043a250ef84d2098c2e250d78c4e09a413190d6909b16a42d6824490971d8c425861c8f8f1874166884d10ee1f1a876c72d21d718744398883109520a63af8828a1d3114c873c45100694396018816aa1c70e6c32782b8a1c3211444350df8b5616b401a50dd90f6204642a8810a1b7194485250d98e2a1cfa86bc6230d86171286ac5a70d7e191c2e250d381860a341df82e68f97430c44047618ec21f2a422c8691089434614082cc86a30d4430e50cf87ea174a866c855109d432e187835ca1930a041878364a18f1b0439a50c5904e430e4418872a18321543e450bf8f92215444450bd90a61daa85dc3d7081542e60208263040a089a85bc0eb03f942d6029826505b2090a859c789216321c43d34fa5898e14e27c0c0d903d53dce34d86a70a053da67c08f6904c23dca7c0c25d04be3e027d0cfa11f4a108c7ce4fa1884a10847d050af8b5218c2856c205044942ae2d385ab07e142a613282630571429e1058294a14b1c841438630a133014c84c50a380a6099c04350a184ba0d1284fc2830ca242762248630a13701fc03e806b2133091c019840ca12f015421680868f6321c43d8508f80a6423a848c263212142563008afca12705140fd509180a60814123508f848e007c043508d80a60994124480590de2012343c3630d0e14ba83ac437010d214638f90749027204c30e875f10a1422e0ae816100694226263871f20ca14fc228840aa10f220c3f950858e2a0c3c369836520da1cfa841c4a1087a11920fcc1f90a7d42062008034a0d718f483545b78b461adc31b85b6a0ff077416e81daa0fb169c2e1507b8f2a21843bf507988621c2283bc71f098e41d62268536a0e71c7c83250718b4e0fbc2e4506f8d6a18ec1ca8726a0db22143fac8770fe941ae04f82a8a0d30c241ae45b7843216da833c3410dd920563bd886f102941962269063898e14fa1a8c87710990d3e1a88081069d418635686390e4d417e1878362a0bb0c54123505b9106220282cc6c10e75415e29e86a70701415604f819aa0a714f40fcc4cd099e00d20fbc1f700f607e2828c5590a6d) (ReplayFast.packedGroup 6 0x10414382bb057e0bb41c2836b113a450c396887b10f2215443487c90fce0b3c19c80ab021e076a8a1c55312551ca63898728a0d30a04834514187ea250436c8742a27f17e436d85daa27b0abc318513ba0ca08b417682cca1873ae46fd817b1e9141962fc8672923b15fc2c38585124a247483289208e7f1c9c861873ea26f40c42d8902aa21b377c6f7817b1e7d377e0b981871bbd213e88687f28c3b11f448c44598c6a1adc2d1871905020c241ae87f30ff2220c42a8837109e16cc30e845b08b2311289ac3190d51448e38c828107560d7241ec323107a21543ee439f873e3f1284bc3a706f53f5e02082f905060aea7d5d0c10ff1216e43484bb10b5365610c8cf49adb093c68f4d53a246019a691c067224602a2676c2f9074d233e02080431f563f742d88fd68a5b169c35d86010b850fd61fa80410a5a18b4676866d057619b44674c4f8a3a140a467c71f0e3a313c46788c50aca231a627c041189d341642a883c989f34ec682829d189d33b61fa80430c5611e40218919226a365264bc71d0e420b741e64a1994760eec58d490f8ca6173a3bdc71d0e420b741e447699032214c3d5471190c21da403344ad992e019a1fac4ad0d1a1a5450c852d0c160fd433b8711126a33b448787070ef631d62928086984b019c612821a97f720ec43488788ef7354c09c8d9501c2039c17e8c4f18ea022c0238d2301661dec43787a517f607ba691c71d0e4206740d683cd1ad9243e6ca868d0d2a24d467680e10dca3674210813b0b3e12ac40b881f90c2207c28c44ad8d1a1a5450c852d0c160fd433b8711126a17e437284811b2a33b407090970e1a367409d859f1a4636546ce842109021a7c34a84e70a2e207c4308817095a44dc487850901ce44e60a08086a26f42ec89acd7b08be313a84bcd95212e148404380e7090e31d284bcd950902348e20784831b0d32b616c8244926b25243b5870c9203206c3c8c86f0f211dae0a289348e2318ac0278055092e1c44383876b121e240242cc87710b21a22487cd951b0e121463a49018d3e014402a86950a12253c6ce84f11b0d1dae0288cac8e2318ac0278055092e014438f871d0e2232b43b5832f1aa51dae0298d228e23240447d857b121d0fd63b583f50a5a178450c90970d1a1acc31985a30e221a7c27084df07c215042d9883b10d221e43925131a26229e4899c38b14dd44c61c7839515dd44be535838f156144b6033876910c21f441794bf797ee1e52893d127021244ae40e878990e21e22894c54917c1449e20e8518a2472f9c3b350b18f5207c284bd097096614745f650998faa20c43c150978e0e19b43058525010e013c316805305ca01446a98d3b195a31d4691832f058e234a84ac0f502292fb638e8bed1b4f369c2b085630aca2fa26d3cda717ea15d46034da78aee15ec5f24bed8e3e1c745f68c131ab72fac2c08bf897db1c7c38e897d17c72ffc2b48bee92fb15ac2b78be292af2f0445fcbad0aee2e821fac52d0bf2182c50c871f0e3a255c33b83f512fa1a54346870d117e1c743908525010e03a41e486950d1a1c34316862b05ca356c28e8bec9ab712cc24e80870a4242625f9c143023d2676608857718091dce858877292fb25f44ce8565131122fe45f8d6c87eb0fd445fc71d0e4222fc5e94bf190d21f9a1fac52d0e0e255c33b85f90c161dac50c8da7212e4254036814117e22fcc123803307ea16bc34f868d095e0fc427043f597e22fcc123803317961a7c34a840b0a122ea4390839f16be2a245cd8b0307ea0e1c6ad509792ae19dc25980e900d614b438385f90c16286434f86950c5a2fc417282470066102c2818bec9b4f14b438389570bf2182c6d3834ca12b24f4043508d90d2216e42d86888fb30c8c43b87d89b4f18b4390806d02822fc45f98247040a0e8415c4d5f90c2207a688c7a5181321bc3bd4c01903e2fde43087a897e71c7434f86950c5a1c8417282e30796030c2838bed8e3e1c745f68c1917ee15d46054bed97da448c5fe4bed8aee16045f64bf18e3a1c845f949578a5a182c50c871d0d2a1c84346866d18021c34604895700f6050445f8bf105f22fce1e48d6c97e31c8445f8bf1060522fe45f8b5e97e335b416e869f0d2a18ac283849912df2ea42b5858117e5255e3058695181219b438f869f0c56255c17e8087212e0144284896e92af182c2fc8c090e422d7c49e895717962cc41d98bf09a1b211c3fc4c098e3a2f4a600c52d0cda182c38e8c0118461c7438f8c190c56158c2b08bf71816125424c852101ce425a5f3c8710ee525be60485770af625bc5f3808701ce1262604c97d17fa021c2c080e709322fb2600c52d0cda182c50c871f0c5625d4608897d0ade15ac5f68bfd09321484073808692eb15945df4957810e0bf45634949828e24d60758086917f0ebc598452d8ed6286434e86950d1a19cc338870b12ae09c4077852d126a021c85180550bb622fc4cb452d8a5a24d602080431b4e34142d88d7a8a5b1acc31980ef0d1a1a5438589570b4614b245fcda71a4617346c3452d8d3a1a5485185db04e2021c38f871d0e221c844a28913124e24d432986cf12920be445f827d071e23dc18788810ff21fdc42a8869109e216c30e852d0d11252638e89450e42244c46b83b3079223dc1198d108ed7286434e86950e421a343b5894912ea)) (q (ReplayFast.packedGroup 6 0xebc84248698b4a4572433c71f1f8d21860c58de690bf06246ef485d8e3241a242bc049212921562d2890e90a7014c656476b84e21daa290c6dd0a4121260a0834c90830eac86443618e320d822d9c5a30b65041e01d81068b9f16942e7421d807a087210fc03d043d086e01e821a87c700fc1f143e5807e0f92052c0390149029e01c80a6814300e405040a38072028a054c0390151045e0248116822b012408a411980920462089c0490225042e01d810a8163011c05840b5808e02d2059c047016502e602380b8816f011c05b4237809608da11cc04b047108d60258234821b00ec08643e7807e0f9a11dc04b0475042601d810890731c6482f43f9809a0fe21fdc04d07f50fde02683f687fb01341fe45d18b4a174241ac87710711db6441876c9033220c42047e391061f8a3acc8530eb11eee42987ba8f67214c3d9477790a61dda3e9c8530fa51e0642987809017214c40c480990a6202a3abc8610ead1ee643087b88f2b21843ca478b90c21e2a400c8611011080e40082028fd320043f447e190021f823e2c8010f891e8e41a87a29077215488a483190d2219a3edc8690fb52096434883a8fff1ffc412480d8ffe2032416c83110911f5641887d48f7b20c43de47b590621ed2401c87110051d5643787548f6f21bc41647ad90de1eda344c85f0d111dbe42e86888edb215c34442038f5a080a033c76f00cd1d9e3b680668ecb1d9c033475b8eca019a00cc75b00311d663ac80188eaf1d5c00c435d8e320d721b2c71906c90d7e38c835e86c71c641b147258e261c92396c7130e591cae389872aa0c31c4c830452f8e2e14ba2dac5a30b69455e02a9156a2b301548ac50798c8a41e25f9c05117e50e7e38e839ea2df12bc8474fad8c863eb21fac71b07e9139614184e4a21f1c7488750598e364162877c5a721dd42ee02a90baa1c70a1c871510180a24402831c71f20c53e9638f8fa4a15b098c856424380a6090a122c0530489091e02982468497014c125440d80aa1032205c0550815102602a8408881f015420747458e3a1d123a3c71d0e8d1d0e38e87428e931c743a4424980a60922112c04104494176029905c8a771c7c29d45398e3e14e21c1c721070514fe38f853e8a6f1c7c29b453d8e3e14f2828c71f20a11ce638d8738842316b410843df8b560f7a064c04f0191033602780cc8bbf16a42ef412180a20482091c0510245049e0288126824b014409240cb809e032a062c04f0189031e02780c6823f014408f45c58b4e17122e3c5a70b8d17762d485dc8bb716a42ed45d98b521762111c041044508ae020822a844f01041134229808208a21f8c04307e10dee390837a86fb1c841be437f8e420dfa1c0c721070141be389906e8b93169c2e4473b8e361cea39bc71b0e6d1cd638d8734a2a7013c8a94b738e262dca82bc71f20ad009e02080268a5b18fc2964fd78c8a3f5a426c053109942ae02190aaa2db0a7c14d8e048eab1d5400c516b818a024c8b4c0950c61459e20685ab07ba1aa28b2c6a9020a026a8b1c62905260a4435491618992132c01a409b8c52026a893c137007e449a04dc6270136437a8afc0310052115281bd0370b9a3f828aec6530ba1454e074848f22a5456e14180e905ca424415d5159891a455e1ed840aa2ab1a3c34b8708a2a702540635151809e014c1724b738e2e1c645b950bfa17e0b428a7c6bb0c021c228a6c63704320a927cacf952297015428251498b5a18a411382ba93031af44c0507986023c4a2e1c6bb20f2170a8a3cf4f02ea384a89fc6dd0d7a14743864f958dba141428383dd08153b9625f84e09c5738ac77281871f29113e22780c1013543c60a381fc9bcf05cc0c38de6a12f050c0a0870c8a4314842844c158e123054385508f888e12627e3c6bd09821aa2013c06f004e089a7ddcdf11d5e06547ca4fb1804600940b54fad895e19da789c4b30ced213e389884e8fe7169432b86d70466174239fc7130e7d1d8e3b187f2993b1acc31987278e261c9a490c5a9227d247614382ba80d301a4470439f8db21d12167d10d1d3901a61678fd71276010c2968041126222f41ca8219073e0b3c03489410db243c2034c2cf051a3f5c1fa8069229201a403a807707ea0b3c021852d12623f5c45e8219069a23d41468073008201e47e38fc106563ec484b908f0d2617e4385406980ea01dc16780430a5a24c47eb88bd04320d3447a8073003a01a40208079077e047c490891d0b5233cc64e908f065e33ba490c8ab0dba1614490491d859e0efc45583f51276010c29689311fae22f410c801d00ea01a408f8077069a23d41ca8073008201e48a3908f1e260dac48e4f139f763c4c1978fac8f8721543e151498d36425a8a3c5f90bb60b6483251459f8a3b8c18f9014859f238416785a9126623540348077109a01d402088f5069a08cc6848c7f063e33ba8a0c17b195d1f9e0208c8519ea0c7c69e42cf91c224ec021852d00d2007c03b8243227e45043f382cf228701d47d7c07303f91f9e39e807500ee0d34034801f048601041e488d5122223d449983b304661f9a167c07500ee0d34034801f0486010449888d511ea24cc1dc8233059e1f9e7ea8ec7063e3eba167c8f511aa24cc11983070c661cf40348077003e090c35a8041079e0b3c45e82191f611f263ce8156859f0ee4369865b0e26) (ReplayFast.packedGroup 6 0x21d6317829110ea14da967d2cb07014b360b192cb0705439e35390e6a59718bc148829303f14b2607590f0a58f1d3488752c584da08aa961c5f90ce14b063c087a0a18b431429752bf8e4a4af68cd86e8a577101c8fa92b30a1a177c5f98269005e090a95cc1410249206640c8872a56f01ec08f50e78a7e114c87352b5898e140a959c4070dc6140a858c71121614ac62ae9058a55f1ff444590d8a55b112483150718d8641c2955c16324414aa63a68736a54f1dd405052a5a1b2185c1ae5219a4324362951c26f04551db6183876ca54310cc1f8529f84fa0d721f7c3ef0a594a76224845107e14a6e34d8380a53312fc2935297906a219294ad05b21b14a4e34c870ea5231ad41c58726a51f058c82b528d889a45da945c3ef09c51bf607e80ff0dfa1bd43545289863e086a943c123250b03fc07e86a8a4b7111c92d528387ee1e164068784a5030a2c12082e28b7316e43ad447f81ea042a23bc47f0c4611da93fc31505220e0293ec7f10f1d49ee2e68236a4f3192c2e2527781b200e4099810d0f1a1ddc88b800501451efe2e6823707fa20343df45b98f221eb40898235033a0b0c062446f8b7211bc1f8527581b200e402480f50eca49ce3c48216a4e3061c05443e78cc218c210bc187021101965f38803014a0f9c14b85af0455018607b817302110056401878900ca0184084810d002a085c1f2526f901a1e6a936c7670faa0bc2935c0810a4d49a604280830699499e03d8526a4cb044c0098234a4c705140fe5179889245e2930c14724b2497e03f81fca4bb0f143a3525b8ca247a292cc1470a4d495e07d8bf2a4ab02040fe525388321c42928c6230c5e0ae2927c13701ea13c408b44d189a2135c354476f908e1dba926c1010d51492e07a8108a49304249028856a48f1aa4922c209044d490e2de8226a483098c121406380c6017c032821b0f6a1e3c3bc923f820e48f600680a0a473018c02f800f002648e291dc4fd024548e60509201021148de07b817b021148d620592338dc6141a918c08b0166028c917cbe70ef948b65de8b8b0a9e2f3a915c107240a0452914c07b0971489e04580b4a44b03e40ac81150f2a1e7a341d05b210e1a0a342c7190d0220ec3fc88890d051a06340868524474364836d06d06b94886226853ea10345848708503023a420290fc26b044d486e136822493df15242a689eea1d3010c874521796062a241c38b5ea2f70f2406183caa20b131c28350b590621baa3bdc4af0c861dec33a8703069d40ee81d85971f11325e30790d88ef712bc2238499092a325c321866b04e2039c907877b0c620a1490b90b50e82176c90d477b895e1dea254c08f0165128e251805f0951325e22384af0b52169c64b870304ea18342168494992f12bc3218675088e45ec64b8498a11f10846c84c978d2e16a422380e7220930866bf8d1b0b9a3662416c0e705ba325c487477b8ef6423a2f8c767105a17c260dcc210bc6306a90ec07d243943868b0850690ab1b3c87b90e110a9487603d8354a437111c3a09105a20a377c23c520b81060d526efc4271bbd44161388055088e482c1ff80870282441290cc831110d485e31882d507924294181521599260c846805213871a2702908d211070e0e244d8521194f20e4c4ea520f85ba039c181520d872e26c2905c04308f1482631d872a86ff0a1c1bf5207827e0492902c7890f25480e3568728a4031ddc3c651ff851a0e0a233c44108cd47f68b1837aa3f7193c1cd8736a3f318e439551f781f604828fac6e3080e17628f9c2190d6e16d28f8c307211947be1c5885ca3db1b2484651eb85060af28f4c2830c61479e10c8322a3cb0f043a451e386de1aa28f0d0fb0c611fb63e887ed0695477e8b18380a3bb1b8c35451d78d6a18ec8eb51a38d6a468a8edc2330599476637185daa3af0e5439651d58b4a1b5c84651d385260dfa8e8c3970d6a1ca28e7c127220203f41be5119a23207aa8e6c7110efd472e1eb84e0a3931ab48ba51c78c5e0af28e2c30f06bd470e0a18124a383099c12451bf80fa02040fa51bd8bc217128ddc4bf09bd46e60a7835ea36f0dac0b651b58dc21d228d9c13f023d12b6143837a894f12b425351b18c661acc39251af812603328d6d0510c46431a8d5c6df0e8546a62a1815120a91f2e3e58726a34f082411151a584d2090a8d1c3970e59181e32386bf0e69170e30385c2a3430a3417551838c8e460a8cfc0910189467635c914908721c328cdc75d10c943b621e90eca33303ec8cbc141023d465635785e30dd5464e138834ca3231d9c3de8234a31f0b9c174828b048d4636146837aa3170244066518987de136a8c3c117230b1e443ad51838d7e41f28c0c091018d45fe3118734a2fb03ec0b4517b888e12528bcc55722ef130429b505583ce41528bac54f22e718e439251718c921b0c1f7907ca2d70a041c8872d06c344741b0515d8c9a157439a515b81da07d2876c71305020e4487651498d721c2a892c031023d445607d811ea1931d9c3ea82f4a12b18e42a790f8a113141428184cb023d42162638536a0d318cc396505f8a221ba27e3c6d90e85379e07380ca9bbf0f5c206435186a2210a691c5e30dd132b601c8d22921f013c8b542f785ee456a441c5a722911a1e220868683f31c7c0fc45c38b4e170a43bc0e1224921c602a908890df))) (q (q (ReplayFast.packedGroup 6 0xfc01e8cf8a677108c20f8d70984b08046125339a67206240bb8c78a67332140b98cb8a66f03640708c449423136c50853358e221d943ba923f8f1248fa999c03b007e3222992d325187a061c642532583124c92997c27106a94cb66c8859f1b314cae8548246a64b06346165323a61233842c98cdca613165c2ca8d88a5f31e5c08a459981b202342cc52f790761fe41b1520b827e366e0e681f29b1b045448085129a87034488b4599814211663b981ec86170d044e5423188b2193c18585990462350c6c68ce926624c0457d4d97882a1d926c6c6e50b4e16a42d6914325ee07f40418081044e18349898afa9a87166418585a70b52350c5dd42318b3216a45dd84590c9e08c418586e5141e33a42cc85a71a87178c5dc4a0f8b4e16a413a920b0c1924a62d385ad2611136e2d385a9141e178c506445988b2166418585a70b52278c5dc8bbb0bc6363497c44598b320c2c372839b070a1a5c31385a70b52193c2f08d9b1252183421b843309b61ccc33b82f908f211643a283a917722bec5dd8b57170a4c8c56144598b4e16a45dc8afb17762d5c5e08b851586194c1d9845889b71a8c34784da9253366c494864f04e602143998d970ced24a61398275049a366c18585990d1e193c14b87350cd224a44968afb1a86351e1a08b2c9a87351c6a18d25027610848554d9b8c9e18a499885a90b4e0c2c37284392649166e65b8cb3063e31e22ccc30b0dca18a42d385a90c9e16646cd84350b364cc4992c60d04e60aea98fc49108154bf62d88cd88b374bf42cd8faf0d1e193c39a86270d461d3429b89e10aca27b298cc12d02294bf66cd859b0c9e0c2c37287330ce60ac417f8ceb25fa4c5e0a48356a5fb169c6a78c951a064c7c626831f030e270a855c0df2191366e2cc8d9b085e4ca26cdc6a30d1e4ca4855855d09bd365e351868f0cd24c9c2704d8d8e6636922cdc64f0b324c5418586e50d46169c2d4868f046243c40fe8083010218342cd873309bd31d634b86a30a0d166618586e50b4e16a432785990462450c97b90f103fa020c040860d12fe1ccc2cd497f8d46167634784de8b3736946cd86e71a9d166618586e50c9e16642cd85a70b5219c433b82ff087218322cdc7330b3a166a471c0bd0931225e2d485ad048d16762cb85911b19166e672858f19b9166699087330b3633942cc8ce08b37166c2cf859d1b2d166e6c6859b1b110c2e327830b262e1ccc97e9325112e4c644bf864f25fa4c5c3999325112e0e6c471889d0ab24caa471d3170e664c9c98c92fd264a1a5c347932d0e1a238c305889f18e9238e98b873325fa1a5c3279325112e4c64993932d2662325499988e3265e4c02471c8e31302021a999d2fd0c164c62998c5a70b5a09bc113532f830e169c2d6860b044e340c18f8c3aa65b1c1c994c6a30d1e138298cc64f25fa4c5c39986970d1e1c2c98c9328a657244400e801b02e224940a98caf18f2061c6185329a5fa4c5c39986970d1e3052992d3170e66193c03992f7264a33aa993d15d21554c9618593170e66193c98a85971b254c56039807d01de220a4bfc97f08724c82936c2c724d9225e8a193149127224c44b8086a5fb4bf44f453238cae1162990cd9b1b26167c675531f8b4e16ac33886731b4a0ac468185b11af24c76236931b885e0fc297ec30b262e1ccc97e531985fe09d433952fd8d2e4bf498c874317a14c6631386a30aca14fc5d952fd926e24e497e8bd126364c640fb531b926e24e467581e7149e4c66986856517654c5e1cd868f0c9e1cd43a8874d13d20e1459786270d4616a45e48bd116ba0ebc87b88850fea47140a681530a7a2eca2ccc59919b94c4e6808c93063e352a979c8850fea0d7a185cbbd25e61d44185519da33a062c0c78c2c9f5f3ebc672919d9892061c6484faf9f5e30cc0c58c2c9f5f063c0ca8c7a846308c40a28fae86171a5c8ce830aa5ff061c649430b8c9e4bfc497830aa5ff24ac03e830111050c2e98992ff061624ac31485a90b5a193c98d931126321a5c8a4830b25fe09a498b53118292021c1389310a6371a5c2d485ad0d1e455438682752633091498bc5a917762b0c59683b30466343a98ac6970d1e08c4878870ca6270c2c32782f90c52169c15d90b905c54c4613682baa33b020c042834d233925fe34b868f086e25fa987c58114b14c360b0815d21bd4c2e2c38be4a6071a5c31386a300a2013c02a850d093a25942c089548617169c2d6930306164c26136822686170c2c327862905750c2e1cd830aa60f04cc12a9274a60b1adc2d883229ab71cf46d38d5a86171cf418553038c9e431c89f88bea603334c666831f18f54bfe1cd8b5686170be41e4427f83aa1272118d2f724c5085617c8672840709fc11882150616080a97ec6970e854bee13a834ca5f3367c0c58c92a5ef01f40758882a5eb01f40fe52f397822ef434b92f18e961d0a977c74d0e854bb61d48748a5d72e1c28952e9841a0c62325c64b20f948ee0a1923aa5cf113424c52e584ce091a971c20504454576360915c9f970b2c7e545dd84ca09cc2ee4e099c120cc46ea52e1862a0a441bd51a58bbe46942ec52df8b9209bc83e4f4b9e9638040bd8ebea5bb155c353869307d2138a96dc6f30df61aa296cc0ed08f14b5e32192d5896e11ea969c0e5233d4b46028804f03c54b360b190e72599) (ReplayFast.packedGroup 6 0x38ac7dd818b031e370aa30c5e104261712a2fced51eaa05ec70d440580aa101401a545d80a2013c0f0545ba596439c1c152df8b924b7c111545985f2434aa2bc28d077e0e0aa2ac6450ced514e05e849aa59f058c967545185f2191433982b90bc2084ca27c6330d6616d2a26c5390a76133c2298034a89713342288536a89300d402a942ca5ef0a0432b871925ed511e31a85a3043209ec1c9884b0f8241aaa22c5e30fe5510e14182f90c8a0b8c85c82b8a84b21cc30b9424a27744ec4905441850650fe3228630a87b10b4204543b8c8a11348525439805600bc0b55437813e0e4c70052918f8a21fa3e5c7cb21b147be948911d23dd50d6184838923714a7e1848387253d50ce1a086cd0dd54e7e099939ea3bf1c848ef51fd8e4247f2939c13324e54dbe099936e90eb0a4c43a534b8c3e4d2a001c04d000549de0c392768f7f10643df51638e42458a82ac55120a9459e02a9166a55f1b4c9575415884a50529b8c59126e14e560479394a79704b49e5459982ea166293ac12d24e91a0630a86809107187c441542f861e50baa0ec1312839503609a940c92ef01444bb42ab826a0aaa9cbc0d7272d0fe620f83f8a6ff04c49bf538f81ae4e3a101c5a30405085e0998216a46303449185431826211fa93dc25524f54a2612c9288a4270e1c90949ef8a8a27ba906c395241946563649194a7ab09bc9ea541784de505a237c43708dd490e1379242a75f051c9d7539d88664e729e9c26927a54c5630f9314a687187c9a1534f82ea4d3a913c0d1244d21a6367886890af04ac42b485384ca214a420c71910814ac636f87488c9b19349585159885245621fac62107e942ee21390baa15b010485652af875e4abc440542f84fa0ebc1ae542d8dbe4692a15c1871d9d50a617c91eaa84f1ff443f8728a7e71b649f95425a10e0d72a11c60f0c26488aa10c44921092d261388b48a83f09ac11145c78d86171a9eac43327a9507627880f9022d46060e89180a6e71aec2e2516981ce03249b99168a83719d4a0cc6230931505e2df8226a82b0984a09c13d0e2150463228674a737039c8cf481581a2022c243859727362054252540f8c5e127291ec109052e48f291cd23900c5503618f810c8ee71dcc0f8540b83424daaa04c6dd0a19501e07690f0a80b03a4064507584e641d2a01c099012e18c2a00c6c327c543be8778246a7ff03bc25c5241840a49029fec0e909714fee22393f98c8618c29fbc1f927eb059401a44638c7211042a4846292ef04fc4bb47e5861e0ce43f2835ca7e71d3c3a153f1a702039c48753ef887a118a9f6c42908154fae604879101660034089526780fe499a9f4d0df0d7a0f5c354831500694f9e0729180a7cb0e241af496f92de308a99fc0f5267d4ece20d83d309064eca925c12b2495145e88b88210a2d4f8e31f85c4a49b176c206410382064932838c08b27c519263249070a5eb020497a53e381a2028a9f0c58f0a5616229efc03f0836445a22cc45901454f762158086a72f023c9cb53db81ca4eaa9ecd1170f5607b29ebc48b09514f2e0b9819f03d90b060bd808d01ba354c9e542b7856e1894160526fa4de0fea9eac5bf0c194f4e2eb8246a7a305ec9e453cf8872149a325c2230c96089a9e6c107216607aa9e5c0dd08be028a9e4c08d01454dc609981ab26e14f1e13a8086a78b051c9bbc0e503f54cfe0959377267d4f0e133834ca783034422f8487246147de0e291f6a77f022c06880b2a77b180431f8672a7770524851439f8e9e0e7a9dcc42b08114ede3d381f0a6e303d49b853b581f6048a9d9c4f707ed4ec62608538a75f10d429353ad809a494a9d5c01d004a021a9d4c20906314e9e00d8023010d48fe5f3923ea4fb49f408653a5886a03b425c43d987b20fc29d1c6dd0db610329d0c2750c194c660d5931880c304cc030539f807607c43d387a90f121c440038108a73b16fc1f8539b890e06bc0595399859602c2971c26325c54e5e24280b2a72b06cc16380b0a72706cc254535380764d4a1fcc3d30b9a0fe29c8c1d5233d4e3e045845f01491ce63608738a71b050c8fb538b897e14329c4c48f0c610f8e20983d307ee0f8c4018806a70f0f1412153858d5a1c9a13fc27f0e8d4e0e2498630a7030b5c318537f89e20452155c0f7063e041a151c2a30c260aaa9bec42d0bae455a600c1ed1802144a2dec5bd217144ae09b81092256144a9bdc7330ea54de625f851d0d7a1382924c12b01ea06dc0bf9248a6ef481408440039012445c00183f6a6eb190c23e537381260b5c064537183164dbe0f690b3021141d60779074a6db00fc20e9116a6d7023c058485f90be36dc0bb8dc0a6d313c4655527181b249c2424c27110914d9e2ca8d98a6cb024486f5363a6b6270250cca1916c22ccc1d68a52943328641d783b514654d865ab935f875e2cb29aec3b514594d6e6428cf31a7a0c8464153598d461a3c1f084e0a6af04ac99fc0f502254cee99d8d77083636426b6d33f1ada34029aac13b0266323a9a9d1170f1a04229a8c041057d4d2e31485a70b5a4d2a9a7c0d9269b0234050521f8b4e16b490f534b844e0ae29a4c629057d4d1e041925ea68b15741f842318c9e08c49a1d3430c52169c2d6921f057d4d0e31482bca6830f143a44c85a682321418d8c7ca6830c7418f8cf4a67f096c12a8ceea67b)) (q (ReplayFast.packedGroup 6 0xc3c1a0821c8d0308dc846864f20b21564340485b8aca278a340c6810d62543a340c8850fea0ebc187868110b615944f193e515f5216e443883113c22be45d78bad286617bc42d4681a11a541c2b289e30d022beaa83c9e10d022be2846d08d25e60e2c1c889c0a86b0a14121497592ea2ed2846c8850fea541c443883117e20ebc366830f160627ac1a086b1043b50cc19a833304aa08726c6c3d707e1085632282148c37130491046118ca20af2275c61109761c94439853f20b6421c86c814d21190c960988d8c843b221c41886ed110a1fd43ed8389286a488c191861b064a0874275879910ad4f960a993e4aa430814a0b54db8b52536aa8fc39125e5546e1c792f290df1ac4a19485b910a1fd4a7b888710622fc43ed83af0d9a0c3c1a086b10712546c192943506660cd491183230a22215c10e87988c2b0ebc187871906ca21bc29b87f70c2a216aa8ec51120cd46f60a692208d03191c1d786cd061e0d0435883890d021f6c4188323237a50caa8dc3af0d9a0c3c1a086b107121bb44188680a3d31c6c8f4551989221412a89c6af0c6a16d211bc23706b20e8210ec2010439544614182f905c502ee05d84b8a5e71b3435688808f6b15643034237aa261ed411b86b10d9a5444979551781860b92a8ac5592761544e11b86b115f5208e2ac928c846f0e141d7830f0d9a1a044188bf10fb6488c39e86e506b2186c25d86c12a260d04a1983250646208c1a786ed066a0ccc12a80f502560804288850f09be1504987839d07960a5c0ce82370229544e57d92f30f6a2bec36695118c820e1418792230e362a7c5378231050644442b78af4aa1f2bec979c56515f11ed614b8359073908de3cc821d8f7a1ed411b91950439208e1c286cd075e0c3c30d868110622fc43ed9223068250cc19283230dda0cd4199825501ea04ac21284eb0402144c895882310361ef43c88237022a194c979546582a6152ca32461982a61862a86c4070a1945fe29c853b0d2245fa440c30f075e508c39388812a05542e14182e48567188c33942ad855a0acc3185509830237ea3b7c5a50ede1fcaa83c3af29ee4a7c4e45505850e0c0aa81d4230f9522064398617210e22028eec5a923b951ae0a98a62992f1134a3587428e5b1914339468986ba44743964611992e184430a86890e49521e36f9486aa030a14a0b54ff8fb60c8aa7ec40107bd53ee18b816506f911f6021847ca9f30ee460f51dd898e4772a7bc38d285d4abe13e92aea9eb08cc3fb8bf1066553be26394ef20e553ce94281269a1b210468687f2a9cf18fca7354f1a1220b8a41dc71904fa20ea2adc4490ab6421241dc43d107542fe371840723ea177c334822d217e126aa77c6e3080e4acc92b850ca11b185c1b24c978e262164846888510f2325a911c3b30cb60a0491154eda80605a2979c14f076a4bcc86c54eb84fa2a0aa74c1af1cf5539e2f98672a9cb030c0f054e397ee0462a70c63f20f9537e32282ba992f325c39248698bc621a252fc57714bd42fe05580c315860ecc32d8281217e43621b0c3610e5153761408362a84f0e2ca1352f78b4a4bdaa6dc28322215366317845108a64d4401a54d782c63e92a6ac6e10d51534e83d80b2a9a319043a68734a99f1a6c3a450e38c9e438c33585c48f8f169432b82330f8d1ebe320873a8eab101c8fa866909350c4e06182e886230c4c18887550f5e086aa65c58517f14c3e80d873320314c2e11985d2a52b12bc33a461b8e2a186a60fc65b21b1306e60d8c1e97d72fac2c2930e97d74c2c52f4a598cb6532a344d29510e51a063fb86808c37186c344908d0ffa1a0644392a48c37186c340457d94b215f42c3857f17d515f6609857d17e953360f081dd01220322a65c65915a9509ea13885ca99339fc0d78f8e94b3299c531857b14b1132628385050992102aa63c265060553161848aea8e8b1b843a254c39f523bbc0c38e36a98339fc0df8f2ca95352a41c1546d8786058ca3654bf86e218c2a5ec5f30ce952ee37090fea90b190c2579484a21312bc88454b9895e111c23c4bdd8c722f728dec2130d7e46f2a46d403291952de0c98ddaa34b10148d254b5873612b2a59c14703f552c61e0918c8edb1b343b651e98c9e08c48f4481390264fbaa4ad495022952be3709340a95b010c02085c8a3db16948f654ab8c4e1aa228bc4250a2d52a614383a6a5271a4494954a788461c42a52c17b1bed176636d85d8a9471a4c34d870ea1db18e432e90eca943014c02a85dea93f18bc15d47bb846a1eec3cb549d810a0912a4dc2050489344668881ec88b3023406c817508b1526607b8106a9171694a455135806200cc89a5497889a441aa4ac7590f2d524e04f8e24a923131c354548f839207caa46c10302e1186629786192119522e36a908ca9131b7c2ed5487845a176aa42c44708f5520e3118674a13b190c84e51f18d9a47c2a40c1af1ef151fe04f863d054d51f6040807b060551ee76f8e25030e3e2a41dc63d107551e613883029cc73c240df8e62a8ef064c0ca8f8aa8eb39940df8f0aa8e751cc77f81bf1cb951ce0d581af1c9151c679e81b71dfd51be96590e7070151b61c1862f0e9251ae34c853ea3ff0f048ff54698dba141aa33cf551efe05d470d4dcf831206346e75465888214baa31c189031a36fa872c6db0bb53eee01690e49c57) (ReplayFast.packedGroup 6 0x13ae18b838288eb190c3a9867286bf37b40ca8eaa8547111c2578474815f27b41af8bd3054e2d84390894512821b941518bb70ab20d3ca63832707362a2c3208bc109d62e3c82b844906e2058c0b3816521be442c9fd80af173913ae04f85511c350c9e320905885472c142758bc706be2f4c366830706821ac4151864d22e219241c285e104261f6437542a397821a044f686e5069e0d04183835f17a613ac5e386470d820a9c5b086cd05462a2c8fd839b050e438c10985fb064e0af417c866b159249048ec8e070edb08cc5e643278d62064c15e83270cde1f8443686ed0b263b4a2fdc2130d620d0418386cd06461f8443686ed057a19bc233c59320190a8e5c786b106820c1c4f682a716c20e4c04f846704260c8c3ee87df10221f0c3d1908320d60a8c8d48b9d04f60bb452990d31591119e5c7863d13da027c358834106be2f4c2758bc70c8e1b0436690d50b9217841f08467216a203a275c71713da0d7c5e982a716c21b942d185af0d5e0d3ca638b05060e2f042a384eb15160e4c10c8b97064617842f187dd0fae2f34408876d097a2eac8ec91f5215a2e747df90830aba2e3a275cbc10b5e1b04390839b046219345c78bfb042642e42758bcd0ac22eac25f91d90dc617ec9234bfb850e0e6c32082be972f0e4c41e46818ac22eaa057ca5309022b241e780cd015e0edc73a435f86be27b233ed1d7072a0864a7f88788977513c5fd91b086bf1ab439182a716c21c8436686e5069e531c5828307072e0d7c1d3828717821d4c2a98d4f20521ca443d887910221f6c41883230dd6084c2f084bb171e157c31c943b173a2e5c1f093050b8e2f1a25dd0291a9e4fec2ab951e86bf2c141cb94c70dca0d3c39186e50ea64052153c21d178208744f6835f17a60e441ac86e50ea60a9c3218645171e2a2c1d18680854f0874a63821d13da0d7c5e983910d5a154c3948873210e1ebc5648879106221ec3e186e50ea60d6436686eb0bc219c433982ed05f203bc54583a30c7609f480a8839054e498c0ba8f8e86bf08745e089ed06be2a2c1c6827d097615642ae8bb7171e054c31e809f10721fe43fd88110f463d5225dc21d13da0d7c545838d178212ec3fc87fb10221e8c33e8b8f0c7a027c8418b9d1eaa4a345db4f558aa2054ca868597033519f65e09485173a158c8bc8bb6897708741af8a8b04fa27b41c68839029a054ca8a8bb686bf08745e089ed061e1b34a8d835f0fee1fec3ed883110523d542ac855d176e2e3c2b09465175612ec33e8563173a531c58286ed0dd60c8c28785e104264acc86a8bcd232a2f1a7aac35f0fee20c410e8bc10d821b34a638b050d621bb4287851109be12fc5d5435faa36193c118821d0e3627b418783590dca25d43d78a5315923d542ac855d176e054c1af83a9069e531ca20942909ca1ccc04a80c31eae457c0b84f55843a546c3d78ac9050627b44ba8a530c9e08c45e086c10e3625144a0830f0dca1cd41a794c7160a510484f8b8f0aa2496c5db911108a22e7425090210cd2409c7aa90d5230608841f6908b097203b4a334f5595921c6c118944113da193c52986e5069e2c1492d8bb708a225144a08bc70bc62f34a91835f1eaa0ea484582412a21548e0a69514a4b751041ac852902a64f947aa83a9280613940b880c322bd427e92d909f2a3f2e742b18bb6aa3708744f683891609119e2a584669aa7354c9a7551381ea4d4a885c7212215543e1e192cca13f1c7c84f5477830e51da888c71f2221427638f909ca72b03549ca54bd8c7e52f28eec71f23b952e632194b8a3e718dc8f945b9809616e29f4c05527d15436220854308c913ae2f184eb232920f631b91f3043220f2a83c5f322e11f663ec8864a9f318dc2f191f3252e4652a7bc27d14d553d618794f50f5d539e14090cb0f5d536e34592eea98f0d0458254ad886a12e2a28cddf29714fbe2578494a5e711345c8522b8416092a8dcc38b138144ce16c94c6a247191ca5650bf81ba129a846c76320d52ebe061849c902710f44094b9789424fba55ed11d0f5d25d618783ad237120668d8881928891ebe18791228c1f03d4915436585020d7211bc6e32a1908763d7860f06ca0ebc366821d29f243dc11b86c10c821cdc4ba8bad177615dc2bf8ba1217e29224bac5730aca15ac5238bb115822e7c06187548f5f183c10e83af0d9a436432c8615972615945ca460f86ca08dc36085590f5d0d961b2861512ea0d9430a860f06ca08dc39e86e51512155c4f58b8d0ea60e34340c09f1c511856979951b2265183e1b2860f12ea546c5d7460fa51a4232275d2972a250d961b28541075e087487b94e70d9a436430794f9061e53dc84685650c2a1c7c22684eb17962b1c32294da8c2f2fec3924365875e0874a7386cd21b2196430b94f9046e1cf4372875329ee159434083650c2b2784a8f8bb486cb0ebc18793b1029a0d9430a87f90c5e11346828b9b172e514455e4681843a53dc2b286e50e7a1d4c1d786cd29f243dc846928d0d0153de5df951f13c5539e35686b1160550be17c9410a11b0ebc366821d21b219645cd8af507164bca340cbb115820be4a73421d846e423444287f50d02087435587af0ab250bc4f194338aca2782a17d4f7175f2a042b28a82843b1a0444287f5175e26c410e8a6e975f484ca17421d910e20c45f883af0d9a)))) (q (q (q (ReplayFast.packedGroup 6 0x3334667803d009631ec6198137217d129e2d385ab07e2115c67f8d1b1b12338401e804b01c24d54253498b931610942118d889317423c6cc43eb87d614662d48bcc87d74b94ab386a30d1e30841f584df082e01343a986e512be4b94ab389291ada264430f89990cea263467d8083216e185c09d859f01c214644c58b8699f7010c2d385ab07e21dac22b88770c2d26662d385ab263926366c885cd1a2d25c60a290b68c2f333c2e68ce887d724a467d803d2ace360c21287530dca257c9728d6d1322010c35185a70b561a3c4b883eb07e2115c30b846d09bd185e30f86751afa1dac43b8cda87d726441f586170abe36024b8d2e51a2a012c4b8807f085e35f49318cdb0276167c0708bc292e31a8c2d385ab0d1e0fc42ab84de92bf264497295670d2e1a8c2d385a90b5601c4037805100aa26644c683f11a424bf4284911b12e215a44af4d219a423692aadc41f084a35ca97ec1490e0a0d52972c5a90b5a4b924c8c9910d461a3cabd92fd09c14ca6aad8bc0a5fb1c14abc8752932355ecabe95670b4e187c2d485ad0ce219cc934827101de54e412393290292264497e8bcd0b9a55fc4a093dcab03102c6b7557f9ade16c467d557ba652559c30f957b2afe10d4338557f829255f4ab3861f0b5216b42d5868f2af619c4339873704e203bc997824727564e9c034803527ba2664690cd210b9a3612abed5671b4a4ca4abdc705069d55e63999574aaef55c4a2b55758d461a3c27155739b4a35e42d88d0297b72f6c674557182b6057c86f556f815e2f42ab6c76d159147ee5b091fb17a51db63b68b32aad705049d59196aacf559c5e0556996c20eac5995567941e1c0c3838275069a4c8635185a70b561a3c04181452642137c270846d07e1555e38182750d2e1a3c49a9556aacb10e4ab05141a28231e60c3817518f1558e13a952eaac309cc86c4c1b8b4e16a460d55378b4e16b4a9b4461988211846b8555f8c4e169c30f85ab268a11ec1f8555d99a20a6c66a555b83ce294aaacc5a70b560214138847507e155562d385a904ea5552aabc61f0cea1c0c33b555588661832aa9cc3319a20a74666548ba91621e2aa8c82510f241ba6cac5a7178e36545e95141a28231eaaa7c2651099553603b80730605552e03f807d21b134fe359916a990f33dc69f831f190d16865e089ed14a6154c0f385a09b2b18a430f82b9160a365454555498b5216ac27e840ca5fb33bc2d88d12a25304fc0f94d95872a36525edd2fd1999185e30b85452251185e609854f17b516ce30b85b2aa8f0c241c58322aa8b086454555439a0634dc14e8c4caa83340c6a7831f192954fe134884caa7b1a5c35186a50d3a1a3c0e681c922c954ee2b08bb6aa73169c2d682b12a6f09ac11255358d461a3ca99c43109bd354e66c8c41197603640998d52aa63003410b40cb8902032a9b2c0fb26c954be21b90d8a6eb155c2249374aa5b1894339552b81b204cc0c381eaaa5354a475c818f1ba154a60c5952896fb10d45be5529832a37eaa54d4a906f93d9e6268c95030e33aa702c0411d8238140c38f66aa4f22a41c988f2aa4b0e541cc8892898b12fc26255238a3a1c22304c6090c16021a825ca79013e2752745ce8b0916412aa8fc6e1098e540aa8dc44d09395456036807127e6149c37084bf2a05446e02a804f088e446a691c6c91a452ebe88390cf175d5136a25908b289917662fc85d8aa1b10ac91d84fd00621022a81c05100aa1432a67c4c70dba52aa7c8c5931f2151b6a67946ca9df11842439230a7bb01549ee447d8c5e189423e473b8c9e1cea8afc4c7089a457ca7753e586124f92a45c4bd29150b3632b82cca9ff196c39f54f58a9245caa63c1871c3d433e214840c8dab1b5486754ab8e3e52ac29f54918dae53d22efc5a90dc6101c11b86a90bbe4a1497454678b4618cc8758c9ca1db21cc395484f909e0d8a86cc5a90b4e1832836d0ed10e51cfe39f90d90cfe41b286cd0d90cf61cfa952c6d3254950f62ef85db07b650f27d5c14d10710b361d587af04663eac166544f84de0892a12c31505220e0a9ffce7b1f0a069c79453ef9e5a069c73f50cf8caa433a1efc45107bd4f9e2aa863923454f3638f9490a08f508ca8194250e4d12c625888e297c7369c5f147578b2e411a1b2d11d06c9016e3c5875700b6041a9e3c44727dd4ef61e391b4a15342a412452f183ce2782932c55522d5417e365905ea4b71914a145247840e0a528fdc39113d946a633893ff0ce5460e0e393e6815f02bc599517d8ae22fba8afc407046e074424e5137876644da434c87b10f2211c41888690656465289bc3b9163543b682d90fc95730aa406d82a4955b2ab41d78ab8a1c718bc24982eaa19b44dc7e150b58aaa43b2856c1332799220636988808f931f243c3509f8c86442a35dc6bd0e19170e35d86d90b85420e048917ca0d71254813c42b0819408604881689f7f1b7438745c38c7e18049de914f0b8619c4866870a9eab10dc9e34ed3889a2eba703c6d925e120f6183883c984b1b0c2e24bfb8a8a46c2436c20f0631203e0a38087085610d424d416f897e05ba3f0c02b005e05c23efc6750cf219043a942d384ca082c16982428fbb093c61247d98f2a1ee493247d7811602c2340c6a9020614c40b8464d824a047c36e92848c8f1ae439a45fb8862010c02780e71691) (ReplayFast.packedGroup 6 0x8d619d86970d1e487c11a832f19420d2420887ad0f9a35dcab0870d0cda55246b884151add0d266bc834919b2487c11a832b1aca322467c831f026a4ccc129804b0b4e16a454f8afd15fe0b7463280d3222e1fbc1a5866b0fd7178c6bb47cd8f5a19ac6bb47ad8822556c20c85e9aa9235ba1a4d21f046a0cac6b2832f194208ee075920a846b322409a825319f2080418f82350f5a1fac1a2400184760cbc129804b0692000467c933d040208d43d687bd0f9a17a43b3c0d9188117a637285a70b521d9c20889431aee17a42f68b46928755841798d2884770cbc3f587910f5a146400981ab0225000619782530096169c2d68349243e08a49988d29052e35dc06f82ef0fa21ee428c823b000217a4388475f8cd635e22e9d5392a6e355c14b818d014116868b38d6e8a33094c1978234896f0ebc558448987d616a42d5840b1ade122c55283af15650fae2d485ad05860b2c1258d1287ab24c48f988bc84070fac2e9893f04060ea428c8489159212dc1ea84f52ade36541c2861f0cea127c34b868f0e1e143c2d38bd3178e327443e875f0b41174e10183a90a32122456483d5166618a435282e314a60eb45b08ced06f5122628c820307522b2424484b78c5216a4848921f05c512261ea84891666080c31485a70c3e16a42d689430656174c67a8d0b265612da2e9c5d307aa0e824a1c3d50912174c1f583a11a79174e28c8ac912821db228ccb3304060ea431486a507560edc5298b61128a2504ab8838287ab16b411885a70452080c59985d307d61a5c347956f096e1c2c2f08cf31a020cac27a8cee867f16a45a685a716960fac34b868f0bc2178c5a787510e15080e599820315920f5428c8ced067d24fe2d485ad11070994123476d8eda014c31483bf13261db21eac3d516091db635295768b37187c33943d58a320cfc3b683d51106166c0a686970d461a943478a5313da0544a558bb691070f540a68519067e18a4352838307410f56314876d0a320cfc1f585a907aa166c1719091190d166e1df83a087ab1db428c833f0b4e16b42cd83d50102089c4a1459b87d618a42d482e705ca424449f43d58c521db48a88519067e0fac1ea895f11050f562d4811f0b36010484890df01220f522cdcc870b360dac81048838c52169c2d485ad003a00a4063807d048e089c44182e30b360dac1d2495f8eda18a42d480bf128642441718519067e07d41d0836b186245044f649438a320cfc1f58c87127f166c41ac36b07411f9e13e86888edb080c5644617a1320bc228cc5ad0462169c1148519096e33da28cc5190c3e1a3c39a85d38ea255ba28cc5ad0462169c114833f0406187c399851906d62b2425b89ed077e32cc5298151218e2eda28cc33f04620e7227ac5a90b5a09a4123433f8406146427a833f1aa912de5829545178d0cfe1f58d3d096e18a4352833f07022c143f395710ba6335499489ec8ba71a94314838107d634f425b8b050fce55c40fb453d8f4a07aa19fcb0507d616a419f8d0b21224d6a19fc3eb1a7a0d0419f85a70b5a0cbc64f85d30a7a02041138c848ba70fac69e86970b4e16a42d685ab0d1e03ec6428cb92662089c6ae80850b9a3564205840d2a920474839870f14d2305c0aa8b7e8a7b047c0ce81d3039a075c65c8cd518c2034c9b58c090f4a4ce40f544b780a2014c25b44f5891208c45828a8b072627b2244cb0517a60e5c4f643d5996a32641978cb6840716a42d682c30496080c1e4956d1a1d080e16186290d4a12241c183cf07aa16a42d6824b0eda32d44f684f5199e03ac0e78c5b011e080ca3e81fc89eb05cc63f44898b5216b4161824b128a25043b69571079e343a1eac2c30b5255b424442038b522f3436b8657127e250c2d38bc70b5a0b0c1258cb51a1e0f3c0ce8c2707d63424118853d17a62c1443d887910fe1acc1838203067e211c5f8833923aa174c07c84f507aa5252244c5a9179a1b5c32b956f0b4e2f1c2d682c30496343c1e7861706d60e1461383eb0d2e1a3c41a8489046214f45e98b0510f621e43598307108e2fc419c91d50fe6174c27a85e11756147438744898b522f3436b86572ade169c5e382c30b5a092c61386a30c3e2a2c13d875117a63274a33887b2182211c16887f30ba617842448675173a48842578bb708822e3a41ad56f0b522f342d38bc707d61a5c347870b0bc21fcc42188350eba14f454591f3160914f62d38bc70c4e1a8c1188bd313da2c1431991a30a82153429e8bb68c2f18a435285ad0b560e040af815b128a250401a44b7993e0cbc68543eb93220fac25b85a70b56109c1f893450b52521485d44b793224b94ab385a9096e185c2178431179a129c610859f1781185e4c883eb0b4e16ac9a293270d461a3c26f87052add12de1f5899125ca559c35185a70b561a3c25b9327268a146423a926300fa4bf426f44b787d62644ab386970d1e020c042843106aa1d4438444a7931a35f223ac61719b50fae5e995670c3e0fac23a86710e0a1d4a23ac5a70b5626441f5843107e2257c02195670c3e12dc5a486730e0a11d21f5c9912ace0fac6d2915518365564990835487d7257c9729567125235b44c880430b4e187c2d485ab0ea61b941f5842721760fc42408457095e19d43b5898b094e2e1c67e8d17188a3374646804b01b2061c09d9277143608646564b8790ee)) (q (ReplayFast.packedGroup 6 0x4d42d385ad034e07ac0d88d6500c60c7c67c8041044e009c11490b900fa0a5c6898c4105de0284044808b21be319407d939119420b0c00042ef8eea1de43ea82f0846b098412e8d770cda34a2031c07f1a8204d40d381eb036235940ce85a90b5a0d243ba87d105de018c4298d13046a0b0c9cd81af18c9018e03f8cf91a8204d46948489188200ec14e80a1247e22e400780630ec91226314861f05750bbe2d385ad243e34a411490b9052e4c5468982ef05860b1c8cf8c64869301fc6a081350f1604320d3c07f1a821ea43d587d3034e33e4178c07f1a82487c694825d026a00ec2d385a90b5a16ac99882292172089c6bb82971a2602149d682ef1ade0b1c205849118c9069e3d38789281901fe34786a300fe138a056c2bb073901fe0d38d2900fe336406f8349026602b4314861f18820bc491f892919f20aec1908d57074e1ccc6bc446184be4eb21aac08b014101fe85e807e8693061c620433f80ea074408f424f85ba4e420d3c07f014b19bc6bc407f814a01fc9728d13049e34a4128804b034e00ec62082f11aa502961278d2925ca344c01d804b015a032c128807f19b204cc0d380a51aca0cfc1638c65009e0b0c3c485ad0b564e440488073006a31040798216867f069c89640a584a2012c162912c80ff498c1278d2925ca344c1a48d65058a18a417180ad01962f9c34b86270c3e01fc039806b01ca4b646208c6505e2022c05280a108c205ec6ba8cbb06aa071498695711942157c552874909320cc4244833f1aed0d566328d710c4e12640e1848714490d261a4807300d60394a9e81f6869305149728d13049e34a412880cb0096069c01d948f03e632ec0e681cf1942319409591cd27290bce0a2948e85e3169c2d68297053a486c67c424f849e25c466c424f85e23194620808b015a4b9468980cb0096069c6b88be7007604cc2e9818719f241c412787110f521dfc1a481ad05e635921a4c0b3094207b2179c19d13220684650919919750bc601d92e51a2602b4065892919f2093c0d3804b12e2336409987110f521e245f38c41030e48f467c824f01ce09c4181920f058635941a4833119420504997839f04060eec7c041a788220d52056d2e50f2600ec689804b05e232840958a6905e61d9405680cb956635c2056c1a71a260bc4650812b14d200ec025879305e61d9406780f50b420b0c0678793100e10d421484371ae635bc6bb937f09e217340ce80ad07fa032c63241a7834e31022d0cd1305e232840958a690076012c3c982f30eca03d434b86a50d3a16a434785a11ae631d48b38d6f249e4dfc198819d1aca264469480df1319168668982f1194204ac534803b00961e4c17987651326052407a812b10ae045c0ce83311aca264457f8d2885e732842d485ab08220d54179851f1aee10646b7840b081a12442738c65037e215a28fc2750e0e54ba179c4110d2e1a9434e85a90d1e147c6b941a79a260bc4650812b14d2012c01d81a705e5147e20b8c750b41069e3be807f019e1d941aa80e901da319466c81a70fad0d562d385a90f9a35c2179c2f1194204ac07a879305e606740d5898c85e7264c08a42f18efa05041798d6515fa0bc469483551882147c63281d705ba0314014811e8a3f1df41798d6515fa0bc46948b2f082205049978d13009600ec06887d7033a049428f8d73026e2b42597c35504e255ac0ce81cd03ae33646328c410ece1f5a1aac5a90b5601fc07380ef18ca35c4620922709021214ac042f185e635940a08d13009600ec31485a90b560bb4128835505ca075c59782f100fe02fc07280e9081633646b88d6f0266365a178c14105e6359431482ed06aa0b940eb8b2f1a26094457e804b0f9e00ec2d385a9169a3364099876508221eb41788b4a969b05041798d650c520bb41aa82e503ae07ea597c0cf15ff037c0fd8cd886ab0d5406d8c4086ab344c1288afd05e635940a0804b0f9e00ec1aa8b2f05e22bfc3b242f185da050402884110f5a35dc13a8703010e0104aa182f0965f0bcc6b28d13009600ec2d385a9165e1d9420887ad16974e846bb4b2f82822bfe0998d9b19b10d560a0807d06aa344c1798d65028200ec57f8d770f5a257c099813719b235cc0e68705024a443c1e74aff8e0635e257ec2f31aca0504689804b0076169c2d482c3109234a412882c718ca075c08f8029018a01fc06780e501d233646b881330eca1f36210933b1ae61c1c9d042f38282344c17982c5232634a2179cd130f9e1f34694825115fa35c407182f295fb35e468987cd1a5209440a0804b007619a46bb87ad15fa1d9406780df01aa336463281cb03f52bf609990bd19b11f363e68d7895a329a43b247cd84e2344c025803b0cd61f346bb92fd04aa35cc09b8765156619bc6b84ab381ba3102552cd650d2e35e468986270d4618a42d385a90e0619a49d0866b1ae210b421c8d2905c635bc24a85031ae60b14276848315a129a612882551a521d7c6bb499389ce16a42d584ef09ee35cc8138d6e932306740df8c6501ce0b749c88cbb033e26368498cd892bf012c12a87649287322449f8d130b5208d490f823319f20c7c4e243eb846a03ac4a1832f194204fc1f581f29287257c3af8d770dce250a1f5c1cd039635941f58c6492bf1d7c19d86970d1e2cbc964870e92874b246b94349809633e499e82012321) (ReplayFast.packedGroup 6 0x2e60959512816b03542178043186202d461793930efe1e2c44140b59862023c12f80d5083203b402380ab00a225dc09f809b01e630b49a981351876428c1368c37186a0b1c10080b524f61ef43c1405d885e02ac02188011862023c0dc80b900ba02cc3bf878b110630bc028876b187604d461640b99332312407680b90586553c61b82cb187e482c61881b9011e30bc29584f7244920061f986970c4e1a8c40081c5185e143424e84f713e502e60558043186206e404780b90efe1e2c4418c2f00a2026c079810918590cfe19f80d101aa31143368c38867f169c2d5843307e2115c19f87750efe41c4622899901da19b461c8895016e225e0ce87ee912b0b0c163953f186d0cfe2d385ab08660fc422b833f033a48c462286691899220e9258c2c867f0cfc0458c451003266407687ee867f0cfc2d385ab08660fc422b86970b5202d43be8be7014631140768669212607ec04089810c191fbe2f481f4867f10cc02182c32a7e1fbc68b82c7067e34b23f7c2c32a7e19b43f78039186e0b1c61c47ef900203b4161953f008e341c4268d0904ba1fbca598d1a909b03b4849480181da011c163866d1002424c692480184a61fbca598d2e8fdf105ca0947eb8b4e16ac66e842f07e230cc22b80390116034405192310eea1dc40ce8c09016a0b0c3f5953f199e0b1c3368cd08fd71e2c400804719d2106463d924b19361fac669813504c21c423f5d2e519d210641f9847507fa139c95c47d389e227f23e6d34707e11ec624489f28ecf0d1c3b347798d46169c2d5868f2a660fc23b3c62707e602ac24f849713b90d1e1a387670ef11eb6055878e8ef345046194767868e0004055875f0f5a1de43e686271332125c3b387b08fa301b40fe47678002266426987d102f6311c3b38c448fa300044cc84d3191a323c3b3c4850ecd1f363d684d30d2e1a8c28147b1988605ec64547ad93321e3e31385a90ba51de6000875f133232fc0558cbd090a32f431380011332125c2698cc30d2e1a8c281876789da2e423afc5e924be189c2d3861f0b560fc423d850981da14222f4c14712fd174e24c90ba8a1343c44bf42ef8b52120485d82ee868f0d1c00086270d46169c30f85ab0d1e1424a9a83f109be501c23d45b384061a5c35185a9217614346d385a192fa356a284c0ab0002189c2d48999093242ec17784f58002134c2d490bb0d461a5c28183eb09122e42278c6b30c6616ca244c48909da13bc65144899afe13dc65343eb827e47da1a3c0ab00021a5c31386a30b5231ec1a4849919ba42ec2438cdb068e134c67093230a0613b45f24347868e31ea1a4c999068f33940ca8c32867f1a5c34782732ac219ac49a806d223d0bc60e281f485df121c2458d7c85b748bc050424ba582056211ac6970d46014402a8508843f25e44c28545132d086e19888d2820f0aec1d340cb93de032c2a3854b17bd032e4f789ea814b15442a98bd880ff2fe4500855317f900060008c8880c716a42d590ce804f2a4c04f8bd48027072c9bb40019882004c000817b030e32ec66c8027039207da013c07f00260004013817b1976061c66c80631a2634a46a086291aca0b8c162832b1545018e31485a90b5a225c8df81c9038e0b9c12540278026000403f8d410b5216b4620818719b20fac4418d12802701fc6a0825d04b234a490f8cf8800331040098ca101ea00046b8807f1a8204d430f80dd004e041c18f8cf9243e4cc433a402781ea01246b8807f1a8204d401d85a90b561e1c3c68791222e104499d84151ade10342738117065e13d46894013800235c403f8d41026a00ec2d48027014a1fbc3c68ab300c6319402387650f62032c67c831f020e004c10d821f18820a7469489c512860d1c3af87ea819700046b88ab3004e018c632807f243e34a40238d41026a00ec2d385ad217208a4689829724d9018e0008d71156602943c6802700a201fc6a081350076169c2d680cb1a5208d467c804126ca32ec85c93310452344c6bb829712be31045f38062846b02943c680cb1a5200046b88ab3004e01fc6a0813500760c7c083800700261d943d88c41053a086a065c05100fe350409a921f19f20c7c1558107197603cc19f9364814b000406580a4834f099416d884c814b00ec0008d71004e01fc6a08135222e012c689807f1a82169c85c8cf9063e2252013c411084210542f48d728003000465d80f700fe350409a8027020e1e243d381a719b2029469480df034a07aa0d3c07f1a82069c1f5893f1a25069e0d38cf9000232ec07b807f1a8204d401381070f1a1ddc6948c41053a018a0d3c0ed000232ec07b807f1a8204d401381070f1e1fc42d385ad243e089c85c8d290102344c850832f065632846cd8d6480c7023406d80a0804f000465d807f1a8208d409a803b0d2e1a8c352869d0b4e16a42d685ab0d1e0c7c67c8041243e089c9988027045242e469480851aee0a5c6898c4101b6012c9a687750e224eb43d68d6f263e4592000c07f1a82169c2d6800119b203b4031831f19f24954113406380fe018c6a081a7128626fa0d3ccf9188218a430f8d2905760a744d6406380023364620806300fe350411a81350076169c2d485ad266208a485c8d77052e344c91f804b0eca27142f289c280c701fc6a080db01a234a463283eb038e344c16d92d280031d9c03f8d41046a))) (q (q (ReplayFast.packedGroup 6 0x142462582250a1230ec11285090d2e1a3c3878c4712fe00044cc805d0dce2ef42cf8c448b7303dc9a942258c52169c30f85a90b5a09342dc825f04c2096c12a8d2519e634241129539265516e612685a90b5a352c12982471a3d142627a805d01b200044bf8999131614242d9939f192516ce97f805c8a13017428485b3030e320a2d9c4f50d2e1a3c3878a108a1313d434b868f0e1e14242ce8c8e8a1313d402e86970d1e1c3c0c38a1089eb0174000897f13324c22253c421094a332c2894349a1b21b9443b42ef81be036461c40b5809a012c68a40a79b324da46c1405d814e017405a82ee867f32ac20c8ca285df17a410fc0e503f902d6053805d016a087c000869709a61a3c07292630e1e169c2d59347268a1d4c0fb81cf0e910176000805d014e02d4177805d0002029c3af899918d2314431385a9185605ec62a849909ea42ec2418c6685df1d7c4cc8c5100860d2463181f7033a0bbc09f814518a6317c196933e85df187c25340b58002017410f80a7016a0cfc219866b18ba0bbc62f85a70b56178402186a30c521a3c26f8541268a0d2463182e72a7e316c162832b155e13c4555434983ee07340e4953d0ece1f4219fc4330cd631741778c5f0b56169c1f886290b52134c380925918a21e0c636860d27aa139c1348c5905ca0c7c3f7833f039a0724629924918a90cfe62d8c5f18c60b141958a9c816b000421985a70b560fc4313861f016a0d2400080a7016a10cc2d385ab07e21a5c31386a30d1e137c2ab8509237e073c0e58749067d14262d38001043e029c05a85ab08660fc4351868f09be155c072804f0086189c86c80870e9e04fc19fc78f092a16ca05ac669043d029e10f805d00021a8c3478c57014e19ac17780b513320cfc26f42ef8e06555205ac001043e017462b8c7b19a6029c21985e10d461a3c05a90d90e021d4426f82ef0a8214249988ccc8a1318a42d3861f04260c7c15d8a7309e229c205accd319ba31ec09a85ab0b4e10cc1f886270c3e09a41378ccf199a4c0405a8ce10693134c23d40b5809633440718c7b0076108417787dc814f02d4337842f01d226642848ccd0d461a3caa98c7b09be0d24053459d8dce2ef205acce919ba108c63d8c3301ba02d42ce8135026e334c2fd8ce08b3b142466681a7199e08040258ce904b600f402187650f12167491b8cae8b3b069c66780e7009e16b42d5809126ca00d464d80f30b720cc41278cd68a1333a430f8509243e19d2284c9290b4e16b428482970451142666982610b521c3466d8419009a169c2d5842f07e2115c6198c7b243e0d2409a8cd101b632b210fc05d043e33aa053cc7b0b4e16ac1f884571866010c284878d0eee1ecc05480a701b6003c66892890bf6334a284cc7b009e18a430f85a92496503464d8cd32a92050c98890a308ea26d219fc42f0cda0bbc6198cd101b6169c2d583f108ae147c63d8cd3069204d405487750f160434998930085df169c2d68297289e554a10fc00100861a5c347821f067e167417784330a11167600086a3043e167419fc0430d2e189c351862909a61de43c185e70fde013c0e581c7067e14dc3a185b3089e437a3c1c6270c3e4b522f3cc5118da0654615421f8002087c0a38c290bcd1c3624890ba8bcf134c3bc86270c3e11ea19fc6a30d4a072c0e38104843f000410f85e70d461a3c3c185a70b5610cc1f880430d2e1a3c19f870d2aae446c45045e78bce0bba3c7c0e50d2e1a8c2d48ddf0a0e072c89445e78bce00023c1c99909bd087e3c1821f0bcf1a8c2cec9990b39087e3c180ed13321fbc3c180430b52120485d842f13324c9c076821f0a3e051c0ce878f0c120144027805318a6314462f85e718b51e3e3c185a9090242ec34b86a3275e1e3c639421f828e03b434b86270d46187c34786730a6e087c5a4870b275e1eb4639421f8b52013c0298c6718e231b462d85cd043d1eb634b86a303f61e3e0e5850c8f07189c30f878309a611ec3bc478380861a5c347934705de142619f870d028a555c03581fc867f187cab0867685df187c338405d8002017419f80010a120bba3b3c6970d461a9434e868f00d64592284c00113321422307c3af0405179e197933e8ba704ac3074347890215bc2be433f8b52120485d848b19b501761a3800100ba0cfc66d87ad0b4e16ac66d842707e2115c351868f133230cc91881bf1936552426f433f8002169c2d5833f085e266407683f108ae174c62188972461174e2d385ab085e0fc4290c5a9092f12bc85d433f8156000431385a90ba602ac31385a7092e27e431380ab092e169c000833f08661a8c2d485e70c1a1d9c09f81470a421ec23b3c0010866169c45085ab07e2178431390e925ae557c2a087d28bcf02ac314827304d234ac68a82e5058e26f2253d0b70ce90cfe055878f1916360c2d385ab0f9a310c01d833f0846189c055849701ae011c2d3861f0b52115c23d907109a627ec4fc87751afe179c09b8710867f02ac31385a90ba635f202ec34700021d9c3f5833f00ba189c1f980ab092e18a42d487831ace02d449f84a71a2e0bac1658ad68f07189c05584970b5216b405a8853094e27ea05ac61f0ce9017635185a70b561a3c217899901da0fc422b805d24620674a5984de80bb011c625841900ba30e406a825f016a1e0c178c13f01da0bc23c1cc2f185a) (ReplayFast.packedGroup 6 0x134c8ce804505de02a409981e9044a4edc02e8001014e134c8ce804505de02a4099877908ae1e2419f810d18760c7c9988c34844b017400080a709a6467402282ef015204cc3bc845718960cfc9db41e980ba000405384d303d2467402282ef015204cc3bc845708621a5c35181490a3e312c112850907e6332419f87a703da06746d2870523321434293433f97ce1e24a9880a2844b02a400080a709a610c402e8d9f1b0655243b241e98c3e000405384d30ef2189c23d40a9808a000405384d30ef2115c218805d0b52324464080df015242ecaa4848118ee16440d5812d095e32340f78769094502a600080a70c3e134c3bc8627191611ec02e80450002029c64080df09a61de422b85a70b5a467461681e91926147c641813909b607c43d38be701520a5c14e944f18f907a600080a7185a00e402e84d3233a01340228c8101be1de422b86290b52097c20c833f19064b941128c7f01d217341728c5120e20b1c3ba877115c21c4460481e90fad0cfe20c80450002029c640825f185a00e402e84d3233a013406f8c91027216448584225808a00040538c81185a0174269919d0862010c314861f0b5205248518c7f0b9a0894628804f16fa4c441368c7d053a26d2112c001014e10c40a48043214631fc2e68c2d00ba134c8ce804519021de422b86290b5202ac83882c705ca1dd446e87b9010e49ec136820118f9011600080a709a61de421880430c4e187c23d80ef0cda0cfc649849719160114130825519064eec63f404580ba0cfc00080a7008a320c09c8c2d01b200e430f84d30ef2189c23d866d192613d4112804d083242c2022c05d0002029c19f8c2d01b200e4218861f09a61de4313847b0cda324c077822508ae010c2fd8b4918a20144022805520e231dc6458775025a494a19fc4f50002029c30f84d30ef2189c23d866d00ba16a419f80d901a6312c615870d034e17ec6218c37243e30ec2e68c35063e2c5a19fc05d0266000405384310c3e134c3bc862708f619b4077822500860cfc3ba878b021a492c90f8521262632ac0288b488a430004053833f0eea125c02e8133243e134c3bc803b0c3e189c23d866f1b0a340c12d93ac892f0004053861f09a61de4313852108f50cfe30f8001014e134c3bc862708f616a43b3875f067e125c621433f8ece1d7c2f4805d026616cc00080a70862187c26987790c4e11ec336822508ae010c284907101460224002800d26a64dc419f80512a92437c07d8cbc867f16a419f870d18a51d9e2d98001014e187c26987790c4e11ec336822508ae01740218c4b0a1241c46648c71009e4d943b2d37119551d7e026805d026600ec30f8001014e134c3bc862708f603bc11284570862010c20c85e901721d949a98789001a028c617921f00a230d45a4940d187517a630f8001014e134c3bc862708f603bc218804304c2096c12a85e918764eec61b45e98002029c30f84d30ef2189c23d866d044a115c02e907124e20a5ca9b8d6d034e31622d9c001014e187c26987790c4e11ec336822508ae01746488c491b3e17a409980d91b02013420c85b320e2028c9388c6d001a0a5c0d393532a6e35b22d9c001014e134c02e8c4901b2324409984f5044a1dca27ac001014e134c3bc845700ba136c2788c4901b217a46c085b309ea331a2f4c001014e134c624861f0ef2189c23d822508ae10c42d490bb0e1a55242408c6d195206fc91845b380ba000405384d309e2312406c861f0ef2189c23d866d1b3e136c099803b044a115c20c85b318da41c43ba8be7275a257c1308d1d25ca35222d9c001014e134c30f87790c4e11ec33684f11b3e312426d805d0086013c0d393651a3a4c1c654450981b213d603092010bcd13c62c8805c89b7000405384d300ba164464844a58832445a1a4c10d0f124eda112c001014e134c8ce805c814f017400085a70b5625fc4cc80a708660fc422b84a504e608941278349191e061c62344a580ba00044bf89990b4e16ac0538433268a17842a084a5191e311c0c39309141a13c450944a5800225fc4cc80a7086601742d385ab07e2115c9a286290c3e0894992824f069209bc083424f988a061c646422592fe029c2f08541044a13c402e800112fe26642d393091419089602e800112fe26642d385ab014e10cc9a29309142502d64948cf0814f029c112892901690486073824e816b4b946b640a7814e311c053805d000225fc4cc898b26aa323c6c480e1044a048405a803b0eca1e246cc8d7f275a1ea427a818724ea085c0f68ca701e606748cb412189ea0174000897f1332029c6c480e11316169c2d485ab2176109c24083f108ae4d5464784a5188e16cc0c38817114e1c42053c4f5044a00044bf89991316048405a80a700ba04ec28485b325d6136c2768c8a89b702d409d85b317864bac26d818709da310a2f3c175279116ce01d8039185902d697280b48a1300044cc933700b90486000897f133201742d385a90b5642ec2138ddf09020fc4273845709ea4cdc09d8513094e1ffc6228c8d0072061c4538066814f017409d800112fe26642d385a90b56364499680e1014e42ec2138ddf09020fc42738457094d029e02e813b000225fc4cc932d189616cc6c880e11316360c02680390e221ea40f6819d0eca1e2411292eb1926139c0538217028203cc0904225844a)) (q (ReplayFast.packedGroup 6 0x1784357809d23ea232c4848219072a0c361a083070645027603b807506a6472443c88310d5e007403c85270246027445d951d118502762f785ed0082086404e86e70682380c04f8898813b08648e488791062153c3578037008219f46ff8ebd0dda3c44183830d013a04ac2888049230d11ee3238075008201dc4798fd7119a22a41a984a308f5136e3238937059e24ac02d807300f212e47eb801b00ea010403b86eb09b623344ae821909420d4c2518fbc89b7006c8e4887b10f234143ed856f0e1a0e542db88f909b60c1c98246eb8ade239a167c92b0a52006c3238fd7059e15bc4a888c10bd225742a784bb0432239a167c529126e191c16788c511fe23ac8f9929710dd13c68af9072859f17a416785410e4a13044958647126e1abc27888cd11e6549c48684a3107913c600d86c7239213c443c84d510624acc82f86eb11fa0d0447447258c8e24dc00d86c70a5224ac392876521ee1d943b391c9119a128ca7c88f28ecf21ec4348d05117647cc46f4765932a232c478875f843212ea392c6af110e1d7c418905f0eca23144b084bf0e491d963af84c10bd21c94466475f8d5e010c443888510621d7437491b10a1e150426e4529803614a41ad807500f2191c49b87650ebe149c28786350d5e006c36387670dd221ac68285b51fae231c10c88ec8ecf17842f191f513051d7e357801b008613742a0857b12a61d7c8b9857710e6258c82d84bf2566260c87b886912051d7e00d80430aee261c3af89628ecb159400d475f8d823b92392c889110e341441886af008647cc374850f09c21b04479470d9fae2302323c6bf126113c636380430d5a472443c88310dd2417c28784e1098212fc23ec56512c1016e00d873d0e1a1d4c23e85e100821924278805b1262010402195730c8e249202dc05b003513c602194b888fb006c021807700f23f5ca5c847d12b215ec4bd864721b2369223ec0410c921c3402194b90ebe13c435686c708fa1ba4287876488fb1ab402194b910ca1d7439285410eb211f4347909d06b51d9602184dd0aae0d6a3afc9870ade2572386c075008601e4360855d0e191d6603a804300f21c3626e929909c51afe02080430d86172631f85c88c8f155c23e909c8bd3130402186c10c8d0b3e03a804300f2137483b85268037250400d8699059d07d628886cb0dd9006e0fa85e9003601d402180790d7e13820fac01b0d1607d235fc527295e22aa323c55909c517a636c82cf803607d69a088aa8037007400d819d03ea05a41e0839f003600740ce81f50bd205a20fac07500e606740fa86470e461afc1e0889d1222053c1c882cf1fae0e8a35fc39f125601d40218079236a149c35f84c109c21a2c3a446bf80ea01e42938073033a07d435f81e70ace25ec4b085110daf3acc6fa817b1e891afe2b388a48c8f24ac03a8073033a07d400e801b1276227436081e70c8e15642ae892502d624640a88ddb013e3f5c45e4647913a01d403981f5003a006c02184e3098224940b585470a41183e0db8e448bf71a2c34c84e28bd301d4021807923ca1a2c34c86e10a4e13822d9c6a709c1148675a94a51e8d147e6e08ead02ea3a7227ac6e1220913c6319863b1191136e47c89590682239a251c90d11e60d044cd44978c761f9a23dc219013e37fa230c5a310961f048a643f987f225342b5895287f315bc2c0896286b7016c4b9856f12a10bae3a8864680b715942bd895280b31afc891405780a6013c31782ea8017109c6c6400980ae002c0048007000a0164190819300b64a9a19fc0c9005a00ac0498095215e527420542ef82b60c5ca2b42258072011c6a14201959207a61da8ab0834f1c6c39083a0821b1b5c3b740a7814e0002054c54d1819029e1f0957480bf4d64000401980be036406982ef266e30ac33681a7189630dc0868c430b9a00646178001021a310c1e98c2d035613dc93788568033036417793370cda312c0698c2b034e30dc0868c430b9a029c02793650031029e00085a70b5201044c785b11869006606c8c3105de034c61581a7186e4cdc3368c4b021a310c2e680cf00021a5c31486a50b4e16a40549539186a16c400c80a7187e0e0c5ad87490c1e2d1a00cc0d905de034c61581a7186e30d41008001266e19b46258c2d01ee05cc0868c430b9a0f4c02c805f007e00a404481e9187e068c00c8759101a1e841fc83fb0aea05620f4c0010cda312c61a85b1185a169c0eb91971876069418f8a2e815330c46168173034e30dc3368c4b0c521a9461e838103d200a40548c3f03ae465c90f935b034a267a054c5a906b6068c5ad89a10b9a03040548c4283d3069c61b866d1896013c2d480a7187e0d6c0d1889b16b6268486f85cd023a018c621410d892202a62d485ab27d9029e0eb82dd018901761e983f6808b1eec089400180ba0114177805d015204cc00080a709a607a48ce81eb021a000405384d300ba1de422b80a9189214246638043044a32a40289365035e31b2112c1ab00b902d612f826104b602d4692410d89e204320f4c05d0002029c26987a7233a000405380a900ba134c3bc8457067e043400080a709a601742c88c48821b017405481330076011400080a709a61de422b82ef233a043424b81e90f4e1ea419f8c3908c2310a0f4c05d0002029c269919d008a0bbc054813303e1043602e8001014e) (q (ReplayFast.packedGroup 6 0x15402884c7281117be00d829127e9085684885f9042a4b8a0fdc0fb256e467a063d21d03f5024e8a980c70972024c9fc45ed89020d1c2be856314c917a600d8f548bcf48344e045d18f022024059801107ed0d1609a831f06890f961e9841307c9171e0d781ec8b7300e4068875a8b6f12fc36e8c4e8b6b030c1df91a08b471af426f44db81b2179a23dc03b007236e222dc83117e21b341a0886f06661784a43444385920b1c7f343879cde39ac1628e8086530ca4611855114390ca62a7855514290a9636e86bd2a4508661c3827d0612086435b863710f621e44398d050f861f6c84385b7054a2ae4154954706520d8c20f825d02f604d42dc443f9dc6061c714402d805a00c40b843d580361a6c353950329fa00d21adca67146e0ebc51f435382620452190c01b010e2d24139870a848b006c077907516921c2a05cc63f0c024dca03cc13709de06fc289890110ad01de00d8051227101d60bd82aa80d30cb49ab40598f5e010e88e9060808309ec1c6947f0ec61eba01bc3ab23dd007e73a82c71fa9006e4708037128201dc03a806906ae016432389370036178403b80790b5e183400f8911008619ac32f8041117a55441ea404180822472021c01b0bc20c8447a8c9d233621ba00fc6df06b5006e0218931087e006c00f8077048a02e449942458036235400f80770b9609141a9443f8036235400f80770dbe0914499835391ea0d041a9435b8c66006c46a92ed23dd010e02080430b8d016602c893a8173090c2ed406980b224ec0348059006e250448c874f017101a635e803708f6250403b801b003e090c4908713008614b402c874f0db201a460a86450bc224c449988bd07aa168c10c865704f60d6a1a9c233119d0166470845b00b201d40208077087e136c2218fc5063e0d4c80a4443887e116c03a80770885136e21f845b00b201d403b84431dc510fe02c82ea864310fc190447d9ff2384c1508fb888b71d3422d44698e6a193c1ce405988b6016436f92ee80b311f403b8469070a116c02c80790c1a19043a6867305da006c46a8933122223d4166c281059911f622d874d073611a402c847d126e24c4499889d11c223d445e86b10bc60c1c1a08b9688fb46ac22d4469a7e6116a230c6b723cd116e01b8940862308cc36a422f8c8219ca04ec38d0432423494f407382f63d3a01bc09d127608bc01b8075008201dc039838505360a7c1758dbb11c20d5c18e8dfe80e70164498803706221d44470821908b601047008ebf00ea01cc44e81fd030e3d9222dc7330e621d62188c8e100b224c401b8219113a450c702422f806e0c441c2822f00b20bac4708297003601d402080772a9a24c41ab82191f660c7475d4443887e0d4c190443f80820c6c18e8ec0864301047e083211dad0fe618492228623027449d847b006e09ec32d87150c82016414b801b0082010caa688e1126218dc10c84611f6a3ee46fe8fb708761ccc22d861c806f027401b893b0c820c442f788bc862311ec18888e1126e0c24363922307122272188c037013a24ec175c6410d7211f201bc09d006e24ea117c09d127500de45e803707360e1411742af8a6605c2117c91111c211ec18492230d8e24da01bc8bd0736244403c871b0c8222f4175875108d201641c28041055e0aeca9685e10aba010c1fc80370da21b3c9bc8968806f11ec1d9865b05021a143418837006e307c91188890cfe0c2442388e5111a23bc4788443087e16d42e8822f06210abe23d8281076601e438d864105d61d44234823100b20e1432d8043055e136ca5c863107f210ec34244db88f60a041d9864105d6016432d855d07f21a1426d92230612239421e88e689b71b3c49943f9803e01dc00d824508f6136c18492230d9e0fe431a894a89b7239431a88ee88d317e483285d925860abc857848d08d246a223ec7510e6d11761d984da86b70e5431c8837107e209442587c510f20aa422e91d6813b1afc2f4835b0036027446888b511b6086400d88b511a21c8c0208891074e50da04ec5e908fa232445b809d193a21cc82d90fd117511f62f6847d20de21cc82d90fd120d17b603a807300ee01e4a92827b0cb60d6c38a807500e601dc03c8c9d28ce21ec68285ed013e116c2db88928bdb3274439905b21fa21ec3e1835b04f618e4154821911bd17a61ad86390bd211ec2f691ef11c117b632285ed070a17be9a88287122117b62f6847b0cb617a41ad86390f961b1c36886d311fa242c02193788bdb1acc35a847c8bd3006c46a83b911e9136e14094fe86b7246402194b909b60d6a294c38f0e7d136e021937488fb1afc477447b803623521fcc0430a5a24844c740b98c8601a202dc1531d39008632082ea803b012405c401b80b6010c9bc80210db616a400d847d0086016c9bc8075003a048c23d804300b64de400d83f90186450c0f0447b8086016c9bc801b003a007c1df847b0632219a010c01b004201e4206847b07f23b4c23ec47d12c615cc458447d8ad61614459447b88f611f44b144a389824aaa23dc56b0aee25ca04ec397111d016e04e805b12310276294809d0bd22492167c4e10982157a04ec2cf0bc2191c49b85e309b624ac03a80730082010c03b807908f63f5c04e88b711e247d4449852711d2027c2888e2f0b62380a04ec9371256191c167801b0d8e472443c87db0bc6) (ReplayFast.packedGroup 6 0x72c0b788ed1152071c66081cb039e35a438f871d0c56441c1dc890b12be2cfc0a989d292bf1c741d58ac892170ee4652871f0e3a1a7c3908b2312160cc419682371a3247046a243b98e3e1c842b2895f163a0ee455a495f875e0ecc55348a991da1c7c3158721093225840e281cd198235a44af88a90aca2cdc1d78b6691531c7c38e872117de22a45b549638ac615bc5db49618c5612640b7c16f12bf158c2b7871d0e3e2eda0b7c71f02de15945c9416f8e3a2fb434a816f2add23b638f871d0d3e1a5431588ed12c2141c652814726ee12646358347037e257a4b0c13f023e03ec66093770e3e1c74315849918d60d1c0dc895f8bda296a160c41b0581257630f862708f11e162c98ce28eeb12149cb878500b9128606e875b0e2230243ba93bf0942028a128c95d12be097c1288fdc92bf25747e482551fe12576129826104ba3f3a4acc261294d254e8e9803490bf147c0c6885e830305f40c08db88a3f443428f400d858e00324a8c17502e637424a6c1a50c1d1afe24586be8c1f25340dc860e929b394c0df8ef0929728b457d81e71381252620a84830d7d1eb624384831d0d11f623e916d0f5901ce0398e129287277c2b089e092831594500493f93b6150c4f043df87ae3dca021c04306c505c60b883df0069170e3a785c2848b1b6c122493ba1fe1a5c87945e9828a03b42f4452984fa14a249bd08720b60c3c1d792a4843341bc496887b1a0a08648f9451b897e146c270401b809e006a49ac4bf0fde083c3544933840e088a498c03b266924ae09d8c008a13115c284492981ea4c62492ce9f1e82061c6f0420d841a091a48ec3ab13a523fe39e891511fd05460a88a7a91ff23fc54b4919940615dc5044915922a15942b58a90922b2a642b08a94922315648bf49078612241a486c3ab07662cd2485cb6f0ac22dd20aac17b02ea3aba0a8ca77075629b20a7c14f135251ac51f414f829e27640a88b70829f053c0aa8a0891ab23b446a8a67180e15e460945bf8b7e4a8a484c20f052a00a418c4907860e2c7a481c0c3231d24060a0864c8413082411448ff8aee2a4a47ed379001616da47cc8f90aca15ac58348f9961a15dc58448f596322c4c2b08b0a91ab2354a658a6291ab15fc52f48cd919a37c47c281931d5d233646a818911991d8e1dc89ba875b1d8c41c435b86b60ed41d648f3854223c62d88a8491df1b740b743ad875a2d12476c8ed0ae615b42b38bfe91db23b4532856114c123b62b5856514b90eb61d68b7a91d723ac5bd8b4507562b92475c8eb156e0ee458f48eb87660ebc55448e98ae215b45f448e791ca296c533856914c123965f585730ade15ac52a45a19b4e1682471c03100660c621a3c3470aca15cc52b48e1a74e4eac0b845a18b422f8c60945f18b62107c2f848df85be454c31848dd8d6a0e2c44043f987120fe246dc53302d52356a638ed891a7083c3184845898e1dca2e7c07b069913a63658845106247b42e784e90dd1234618b815b06f9233e32b930a919b3abc0c68dc291973b64767832b1d8923261a086cd0dd9231e0c98dec918b090c13382690e15230e00b8238918315ac2b28bfc917b14745de431b85360c6c53748bb850650d245cc03901b6445a3ecc049283a105c8c244b7865a07bc5fb811283670e0493f86a5062e223a022d137096e2a8a007c0f903660562006c2510fb21dfc058800d001e011245bc0d11a221d9245ac42909224ff2122c6b90bf2419496194a122921c2421a8149048922ce9f98bbc9163054c2a6836091571104a7a85492189098e131949a9153054c4ff48a58966238a08cc119114341ec9df489d8d8213822eac5d52121226e0a6861a85534a4415440a581960294608401b80362df23b6c01b0ed9226600d9570912f006ca9e46098036182244ac01b27b9224e00d945a9123006ca2645c38036170a407c01b101d223e00d91e0911b006c8d24887803651ba441c01b211521de00d950e880b006c202487580364b32435c01b289121a600d92ce90a7006c4bb484b80364fda41fc01b27d120f600d8874906f006c9654825803641d240bc01b2619200600d90e68fdf006c84047ed8036477a3f5c01b21c11f9e00d91fc8fbb006c8b047d78036458a3e9c01b22c9026e00d809a8f9b006c4a4476b80361daa3e5c01b20a51f1600d90fa8987006c26147bf8036437a0fcc01b03f11eee00d90a2806b006c01a40878036021a3dcc7210e3e05b23d9d09105c91ec609787ed05e91eb6714829d1f891e3e55683b907662c823c1c09908a91de635990688ee71c74a6a46a180361a8418b8315050e478233ec6a30d321a7c34894f2822704bc0894079884201e210ac2152481031e0a280c6813b09f404e45ef8d6a19f204bc0970bdd07a61de81e88ee31ad4aa340a58a8e02921a3c73d068d12c622384b08edf0eaca48405d88260172004c2a1001108be3a6822e8ed3034ca054767878651b23b2c0d10fad1d660e392d28e7f1b8c95d47358d6a509a392c62329b11c3635891f08dd709543df46e7803610e413989488d7f06fc09580f509ee174497c40798b2601e235bc6b71f2e070c73346b7836206bc74146858d0a294c2b88b9c8d0b15cc2b78a428bcf179c1cc839714dd0d861c883608d0741b48b9467f872225d2323c4bf0a3a168a31bc21d122918d62aa91728c3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ad40bb8ea4830b2b840c28e9895572df4586818915552df65be8ead15c23b7a5becb0d1f1605cc7af45219b8e063c77541798a4205e45be8ddb032a3a625bec18302fe36e25b8ce411b6a05ec72c4b2f965e3d240db8f0e965f06945974b6fa262485a59acb3520912dae35e870a8a932b042a48ac696cf130429f4b4d835e06ac7284b19a28e3dd23d6c7ad1d15064658c81911d712c660c58b189697035c0718e70969303640514b47aa52530a45cc41911712d0678781bf1ccd2c2646f890e92f7036c06e9002887f10fc7c74951a18625445848ea688d311a436083a088d311a41d040df81be25ea59dc18d0312374259bc147223d2cd62458e88965f06ac77c4a95952a05d40b98dbe95734a1c0ed4a6194c23a8455c8f4294c3298455c81751b9129865308eb0964709c498b4b21a7de3e3a58ec9330c61170649985c10c6106460c88ee29633065c7c745438a862e3258bc1871c252c4e0af8315862a00d2586c19715c205fc79f4b0b8416090a583c17303123d824b9c12b026a3c9a430cb07201105e6430852102f2063c6db40df81be25ca0bec17b02fa38a2584c1871bd12c1e7e885cd200122ee45d924105752bfe9748319041e0b9257ec2dd1bcd032e05280ca956b01c4036852690bf1a6c082432181ce0c82160cf7f1ee20974160452190be1482221c5ff010d0e1e2218387156a3fea576ceed1c6605ec7b14ae1831606440bc8e9c93f350e47d8816b0f8a27e2568cae115a236f40c68eca95c33dac6f581931d512b5ea258fba954b04bc5524ad1830e06247074a9383a64e324c5ca9313152ae60b981871bc5297652e8e4092a727842a289e291a34b844688952956b0b2c7e64ab38e3a040ca4683c302d52abe1428890955b0a140fc4aab82fa3d1a553d251057212641419390954b0cbc0064a9d93aa26ec4e0873513d52a662d48cd319b6326c667847509ee0cbc59d4a97809a012478342b5856a44f2160ceb51bee3dfc7cf8f471f323e6c09a804d0581217e4308ea502ea373228fc8350e91060642f851f030252dc74c4a959bba061c74d4a939b9e389c0c38ee0952302149354a77a28230cc63c8c2d02e630c2185c9e906162702539cdd9030e3a5a221c443070d29c61c4839716bd17d60c3818b1c61032e06589e0814b02942a985f494db187c9a44a698c46471a532ca6d14ca29a46dc81991d6929b6536818d031206446e64a6da8f6062c0c78dc094d3065ca3b8df694cb37bca3b8eac94c70f0c0f0498b9f1a3adc0c98df8930326044c5440f8856103a530c17b1be5297e95894f094bb061c0c58db494af4ed40f0401f803e3fb252ac6c324f1150e2a18bb4946f3c7c80583311fa508665a08b1f14ee08645a14a2f8c46527a512c701279d284e85980609423050c9da4a0d95de2ba45818b01153e016457942b1a43e09ac15891a70d51280601d803f007237124c9c64b248a264a4c1c9831401262e4c58e8f025e3aaa501c04d00923cd2128c24d049209424c1c0df130528064c180e301b637ca4fecf6d03823bf24fdc001056e30e46938d3311e633c24fcc091093127ce4f990171e5e0cbc7f249f393e63c8c1958f1693e70cb41988fd893df0cb41988fda93b3023c29e49bf8b5644d20dac1b51e7d263e024898e937b06bc72149a18932267e24d844b0819266e958918e932f06947794981826626020f5c12d29c607aa4cac2090452264e2d686a893231734576498f8096011c723498d80a60994043498b826a04cc0958efe930f34ec69b86a88eef1e343bb93d0930b014c0434983930603640708e10930737ac06e8f6e92f725ec72d80d11bd5260609c812d1d2125f61e281e0869304cc1a4497b81b2034c6d74463a1ba118a2facb850a922eb2219c43307ae002c2fa840a92f30734286434b84ba0d2a435c71d280621aa021ca7914fa29ac5438281008525c60998970869704d493e834a92ef1b8c8484975826607aa14ec29d150923c614e88f092e7035406d8daa85b70b6c9df44e381ea045a1eec3dd09c525c609b812b1e1114f60598c090a7925a6096813b1d29129602684a492bf035406d8db0800b2f9c00280a092170b141648e3a91f3074c8804785808a2b22151c6430545188632782ba843f134c23c416f82de087c66f858f19ce18843c248f58ad61584505421f8b2e087c2ca8d8b0c431c7c38d84d30abe18ac310847891db23e447a469f8a4e139c34ac857240a492a346c42b09fa0f8e0a18526843f165c2c88d8e82df4d1c1f1816f043e1a5438f871d0d3e18ac310868d0e361d4c33a85f90b4212546ef84e08d2b1c7434a862b0d1a1c6c3a9866b0e1e1dac027849917d9087e1f1871f0e3a18ac10f85a082df05bc1f1871f0e3a18ac2c985a11b3a087e24c8147043d0f8e0b7871f0e36242c476895f0abe115c27385931b3a13f42698d871af6120c1f148ed915242dc38d871d0ea623b4454869f0d2a540c38f862b0c421a344b889690cea140c2fc86092176102c96c855f224125c631086750d3e1a5421c842d0a0525a638e86210e361d4c380867492171a5434f85070e3a188438d890b0ea61c044b0d2c90ce9242e34f86950a0e05bc4af890b21e1257e2c78da292171c7c31586210e36157c26992d891db18ac24c80e503fa22a634f8695027e051c28343b98ace45f20b7c8ed1152) (ReplayFast.packedGroup 6 0x468c58a4b079f1e2c1c7714b6996da2da45bd4a5794ae077a552d45d0982267c38f928703b9267e3528817295519e696492610cf207240e78147280e4fcc4cf8919189d087e96b8643043d24665f68a25290523fe06590068cf3501c33c47ad9232027c47f471581aa2a92031c063093919e696490f101ca499c4cf87150cf217e420787ac8e2b4b2487880e524ce267c9f98147144a2fd417385a129064fcc26091790a6e134c29694110e2a2f02627cb670b413126315849896d316045b4417182c2057444884d302e10a7614e8ff4988f3d6476c817b1c3d3116360873698873854767817b1ea13106475903287bb409c6ef83dc987f3cfc0db8f00987727647a081c11de130e6320882c986f25a44b88eb29863094c12e8fd093331a3c351899909c1257600083e112b930be01d80391b81308612e825f202530561368222980f2ea45a9838b15ed2f7634786970e1d0a768668fc3053a387a301c6050c06021a333d1530cce4fc24cfc99f17ba506a4cfc499283617e44cf4b0ba5c62c2a0f4c1e9008a294a555d0a715552fd6312867493b306dc0dd8f02834306844ec400f801e4b049c94aad8e3e1134556943e973b30545d585691739044e196811295570a54923803315550b6e04582da87b30f646104bdd885a126a533c8e5180e299c2c18bf4947f18cc5ee435b86b62dec51f83bb163d30b635a8309109d30ae18e90ac984f002ca5e8dde9843002c24e4c1f83223ea40c48eee98331be437786a8961724cc172453d81a614f24bfc26716150c9e4bf832697fb1b443698b388b472ff460c4327864e168a60dd211242629ba606c56116a92ffe1d789ca97ef2ffc5fb4ad7977e278c557c39715f52a3611080b893671c7c2268aaf287d230654685551365168e2d188c1107b2e845e08581251a2e523e5d1791709168e4608ad70f9605940b185a30e3e2fdc60c883d181a2e0a5fcc5e713d62a241c98b0295af168c56b8b6f17f1306660c85950b2e413260ccfa30b263e7a608c08324512b5e4608c110f96058c56b816702ca00d49708c178c8a50a41e74c118b4630445fc45f184b617c2608cc11118222441428c0123f630562b7856b1721304e1428034982323048bb8c0d889a1a12605c25f222d168e4608bff0ea613042d14c018e3e444a5fec58d0b22163c7ce4bf79f52165482748ed977e2a0c1cc89e29183255c5fb8bf9118223d41cb88ec93b3034c4ec4bf796ca24565fb8bfc91832304605856112292ffe2c685911f4d2ff65da854713d52fe681f85951f152fde2a9854513c12d965b289e296eb2dd45de4b79977e2d5c1c58afa959f2b3c5bc4bef81d252b25f6c6230ced25e64bc874896eb2cb41538b56967f2cfc1538b7497c31ab48b54bd78abe134ca5c4a7394e63c2a5b2cbad0a9a2efa52eca5d1cc92d165bd82a716892b3e5eb8c2295372f8404f8a9a8eef1ddc16282c91b591dde3bb8db29217242c76382c71c7d2436567890d16c902a664e80a8812703a40494b838cc618c22a1c5430a8a153c5c14beb96b62d7c5ae8b1b156220645ac4be58c762f925f4d19b11912f9613e884e97c7178c25d4bdf96b62c6c57786c920cd2c9e593834115e92f661a0876e97af08745a14bd58c4e205c83148b1809e015424d436d862e0db444742fd85f60bf40434301850222c217fc2ff0602021a5e6c3c30e8929662a991d08e2b1c5452c8b8513c62e545618afb15062ee421e9446978f520c24a4bc383c20dac0ed4b978c864a525c3c8a50c463c4a5a6c14d109d285650a8ed696834d845e04a2b94624d745154321809e0c8258bc40100691eb63d68b9485ab0b5431843b9877251d2589c1b91cc1026e028811d03ae026a56ad543136128e65698ad4946b41ec3b2407380e63b323c2c0452ad21e121eac8d307a928560c38e1c937b2c5c766494d8b2e07b2307c94d0c1e06ac4de4a0b925228263c887a52a5527fe51a856f1471269e5a68b40934b15f44d345ed934a27fc2b989f68afb15f450a857f141115f62b3857314150d1e2f6857d068e296a350c6a50d41171e06985c6912f073c44b49ab82b62c4a4a6c14d129923a62b988e8855f026415742458c8209122dcc0470b710d1612c834488ff04ac23f44e38256138a4b4c13312d107ee0e881fa911b1b8c446483f8e4220fa4d4d475036206ac79849a7934e26ac2b289a8877306ac0d78e4e876306940d78e58840315f41a383b883d308040f483b116c12b365e08b950af62eb213bd2e904ed2b2e5658acd0a962b72565c5510a8e2b2a49fc93f13c52dc62c889e295db2bb42438b708c2f035430b80b69143228442b4b7f9ffa3c741968ff296fb1c848f14aff9ba606547474ad98e422b6256fcaff07912b661b788990d51258e6d581951c7118564b1861495a72b642b7856515a52b6656f856315b12d3e20c911895cf2b9c5a789ff0aca27d25a7c5630ade282a586c9ed13ba15bc4f146158c2a2e72573ca1513ee15ec504400f811e003a570c32d06563c623bbc2c71c15037606e8776922b230460c45fba7460f5c2fd48ff91fe245454d478f8d864a2a2fac78f0bea2dfc1d58b4e8beb1e3c57345218bea1482555d24d281e08422fbc00b0bee377a4a0c5ab0b52189c835491997c22f5c2bb8bd491eb246450a88f5140d246648c88f5128106165be8aab030a)) (q (ReplayFast.packedGroup 6 0x2b0c13c925d1706525a05dc15105de1b645de82770d5a1c4c5ab8bbb17422e541fa8b2d22f2169432a83c5061e2e141549061177221ec05d883b05f22a0a177c15121fe0bbc0a888b30d5a1d249a083a916ae2eb41808ac288b71b0ca7042ef82a21d9c9a082ef11650fd65ab8bbb172a2b0c8bc85a5216a2e12177c27705fa043213bcbbf02a21b7c87f827685330c1c22d427782a21b7c17e93f3177a1ab414c874926820ea413b87290196541c05442998d5a054436f934125620ea413b87270e5218ec2a0928d22ee45e4a1e8a3f118249042f98a5484ef21e4439908705320bbc13b8af085df241c22d4299963e0a64554415193c62f040a888bf02c6186c1fa8ba080af1db417783bf2216509402b452f82c650ec351922080af114c2288057006914860b192d110e913a682084ef1e5909de14c8aa082a32d5c274815104ed13a60a88bbd043a2cb2204c4bd28c905460a886410ea2431c4ab43ed8c8651449e342998f5e2174575415196ae0a646118c05133a0fb42608acf177a1af45a18c23075e262404e8b7902a2307487b88850fea47140a6861b12dd0fb65a1830f18461b4457182fd24450a6614c8bc082a31c7c49085d90bf21b6c120870f137e0544934840881771954361863f10f621e442384e90daa1784116917129c219d417483ed01750aa63568c9d0bc613a443c41519da6100c0a8429997fa0e445a082991102531482342998d6a2bea13bcb45177905464419220813b278c3bc8151013a08661e18154813b05443bc8679013a1d344a84171952a09da086cb5715f62cb45dd8bd91585027604e81510d821de438e9267177a053432094d10e9a31142a085590aba0e143f0802d02e20ea41e281d525de46ac34b9403021a0a54318843b16ae2cb45418b8517762b0c187863d25ed04363a691ab204e4bbc34b83850c82053438e8219093a10ec08682ed16ae246448884bd0a5e20ac3fe93e515f5043611785e116ae2e8438c8bad15f62cb45dd8ac3097a1ac4184810c843352b43c182b50ced05c63bc815102ab1d343a3415182e205540a8867917ae05e20b8c21902ab05443bc86790ece0e840c041518ef202740a68151156a21dc5de815517ae52145d68ba1177e1cec5c24155813a2ad43bc815110ee08620a8c779013a499c548867902a21f840168155078a2a4c9c38299285a05c49dc83a317ae299214ccba1005a409c10c93c70abe032c53984f70a423e6a10ccba1175a15d45ca41718c8a00b43f0871d0b5246ac36f942d2912500c55993b90cd219ac92183a1154d055604e8a91262e28443bc8151005a1f8417e92670cf24ac43a48247204e1a2c0aa83a314ca233411184d30b9205c470488cb146e061c1968f0082e308645754155aa2253349e3855f1449054604e8bbd02a21b2c3668b3882a31de404e8bbd02a20f145df8b570d5a0ea48bc814d170a2b0c31c926482a329ec1d1877905fa1d245df868b0ef24ac404e8a911422499c8bc8ab5102e13040a68bbd0cf2143c0a894e5081e05c414582990a82055214cc6ad0e8e4ac438e920310f220c437485e11776178c14c8a5f2122199481b85330c610a6634593e3177105468bc871d299a0c0c946844d0a82134c4cf88cd15a2184c0a886f504fa0a641544a7b977e1de433c809d177a2ad440b864505fa053438e8a7b22ee18c42a08279133d29ee2998a25874229924cfd20310e6421c5ab88391659249632282f90506297c15d491996722b6c1668c0292232b7459e82cd181d1de64f1877912ad22ae2d089508ef319e404e87791156168448848ab8ea6254241ec6ad257a480a3d6c28d2a091de653d809d16e91cee35684bd11551bd631f8b1d0b91182e17c94548b4305e439981808b030e6c39d42fd977e0b761c88b5682ab2a0c5c28555292502769f9809d12ad039e49281551be205cc6e1409d813a19e429680e705fa278a073d1790a46149430d8b670c46039c37886f52351039e5b384530c4e186c35e871f154a2ae407382dd019114b63a891ac85fb20f40b1814d013a45e429285230a82134c296892f177e2d5c5dc82fd147e1acc56188eb22d50ace3518697133d09de7558ded02f63cf204ec679013a255c35e85250e3e186c5b391790c4e24645f781db250e1bc437a82b2813b278c29185250cf202743a882eb235a09dc3058581170e1824470836b28b916065d08bc107eb16045ca42778c821d44339409d84ee0fd44768779013a28942d087ac813b1de41fa867914ca134c296917902c62f045c28a8316ae2ee457d935f01391de655b83f592ae2d8c1fa8a6922ed0fd63bc917902c609dc1fa814d0a82134c299852d28822efc5dc8b4115862d5c51f8d3e8b433eb42d042778cf22db41d3827716291eb606587ad1c492c565328a2597ae168213bc6790e0a1bc45b683a711da14945128a650ef2219c260917902ba058c38f814d0d7a148c292854109a614cc2968305132a2c544528277010e2254027849c962b2da44b78b1510e6421ca75836296db19e45b18b7716da29925bdc645050e0af25b6c525144a2db42af4b7796c619e4532877902c61c7c5b186790a6651041e488eb11992db65cb85a096c7255c0b183a0956f0e8c53dc16312ad06460c88c1f20851de61019303102d0aa65bb8ab714f62d8c3bc827b013e0aa258aca3f0ef2) (ReplayFast.packedGroup 6 0x2e4a0fac1f515ee04342b4804315ea07d602181f51722043412282f78ac62e7a122c1f51752010c0868363174e0e5c2a9920310f220c443d88110d6a05543b383a116a62ca41a788c906820bec8bc9015157e2e042c98595078a18e4122900d1eee4ac453f866318220bdc0fe4363a7e605520fac1f5066b15a408641f580862e6c021810d02aa296443c88310d6a4fcc5cc8b2703e9091613e809f185a11940a6843b16cd05560218b9d0219010e086804302aa2bdc411836282ab0914297804302aa2e9c19a8abf07231d3492e433596520bec10c8b5285f70d041c487af07561dbc3fb829917490556122852f00860bec0aa824500861ac408685110d9614bc1a783a910460e4418383411192219443187e3066a1d346a88d4d09e621621c8c56116550bee08688230aed05461e190ff0d3652d2021c10d00860bec0a88af685f71504946839282a30914086852f00860e441d38bf916022c0c5748a6f05f6480c36586ad04a218ec5778699061e09f40a8884f237a2be21c8c71d16022c0c57486cb0d5a094434b845d15de0e44187920302a221cc57c9087089a1ebca208a9e88bb1d9c1b1c56115f1094657490ff26822bbc54f80df87221ebc88e92028087037c297810d17f2010c5d38a7f17522ca4358855323a20c1c1a088790bde1f6c4188ba3064621bc31f82130bc23092021c0df17f20e9c2978245021a0bec22e8245021a14bc06f8bf9074e0bec22684c1244221448bc88a5029a150425e83632562094402180c3292e19bc481808103fa295a021c043179e2cc45638bd91795010e18486b517ca010a1b1c44d0e26205c0b0871d078a1d040ea951b25ce10a45c1866912122aaa17dc245021a0f0c3b392b10eda0d8c1f6855e81bf14bc122810d05f60e8453880df174e2ea45948b530aa647441a0887910e61f6c41890870ee221bc3d782130bc22afc52a83c52885037e17d8a71074214bc122810d01be11763b683630abe442422e92b107d911763b683a90ac211721b1c34f2022158434340df889a29c41d0834f052e1c74251861b029a05740b09343097a3004a20871304f20a144d983a50632037c958825106120d8c3fb87fd106221fc8e88bcf166214441b0c6b1119109465ae8b5f0a221ac45ef919b23a1037e13c8161029a1c741d4874103aa07240e986812a364b9c35586c309b2100c337866917d628044c0922b01be2b444c5825106c2263c8648bcb0bca2f1225ec747039210fa17dc2450a5e0d3c086871d07861d9c87f893b050e4ac43b6869b0d2e157c17d84ad287e0e1425e8ba717522ca455f8ba5068220641198ba31fb6435c12444bd8eda15dc28885610d622ed45958be9097915de2b08bb28a5f4fcc122445d96aa2ed439a8ac08727154c2a38b10848b043412283932ade1b3c37a439390460e4a1fcd21118362bba1c9c44d114a1c4c38f8393048a0e9c5fc87530b6a35848bc861b029a10fc87881c509d211745d54393872604343bc88230726091408687530a5e3eb417c870d0ad62e9c1fc8af68a5f0914086875320f20e4c297876d0abe1bd42bb8511209e43c45a3452f8e3e1134297861b0e26053440b856b08b915de2bb8bb287f31b1c1fc4245848a0e4c08691790ef315ac37a476d8aa6151c5da470d895e257487942458726043436782450deb15945cf46cf821a15ac1c946b994e22bbc1c88b02848b1c7c22687130ad61db435c86410ea20bac57b82b30c6209145d286cf0e1a113438f86f528820fe65a983f9157d1db62b5844d0e261c7c30d814d02c6205c22ecba915ee2e045a98c070d6a18e4184845d109e2afc13e944114fd1c361ce8163106d1bd6143816325560e6c353838089471504946439387261bd40864393821a128c4118a8b160a0e4c4a283a717a617642a98b6123ae0c2413e8873210e226c1b144a3821a128c5d588232a75128e251870c8e7739f479590111fee1c547f04713809e015424e470d821a2eaca9d8b61160a0c244a28bd323f6080c38f844d180226cca20828915922ab40a694dd0ffa21fc9f38557171d19e633c8bd28947043425186f5aa762eaa374ca6f150e0d0453a435f86be3b547bf81871c350d7e1af818b031e36fa36dce1528563dda36ac17906d638aa368c03308191a1e57c8b2b06822eca2dac52f074e176217dc3bf28b2434c2da83a705f641748c64679872e2c1232ac6bd0e1d186635a8b008c2718e453e45ffa412480c8fc8a8e8bb3058c4008868897b480c8e88b0e87eb09f4a3f87c1104e421c34343ad9c6e410c0c98eee847b1b6c2ff823d0bb50e9644181f886031a64270423f847e17fc87242fd84fa0eb4a3f42ef82824a1a154c2bb074909dea88824101750546439882710f21c4c25e854d0c3104364f1809d82a2027410c809d02a21d343208e070e8646ac92e8bbd0d161cdc1c2810c81770be4a889441212228ba054c74d235902765df815105de1a6c04e838505fa0f0c25688ec813b2e8404e82ef0d161a640a886d9177a1ab405d8767015221e413b87670e262cb45d68bbb097a16943868afa8177054417786d9177a1ab434c868b04ee027405d8713165a2d5c5d68bbb174202a4187948a81531ca42a080cb231202a205dc15105de1b645de86ad0d3202ec42885410e5221cc84386992442053422686970e3a2d5c59688411072))) (q (q (ReplayFast.packedGroup 6 0x1b8c30a400d869e139445d83870d963b5473b8f251fde257c7ed812b13de00322a3c2090ea20d3c05e805b06260d7a15dc17f0412190438d80bd00b6010c0e481d503a641643988bc3073a0f24118950b050652344bb82ba82ff08243a880bd00b60d3c189817e89b316442c78f7a89871a1c2a382ae88bb1ae45bd8bf887bf28e45698add0af62b92123c6912375063e0c7818b1b51091628386910d4e1fb2104c0bd00b6010c323875281e3046c0fe40bd81e215640788043017a14cc104871317aa058438f82450dba1af4477851d126a07443188b83283108260788559017a03c40ae81630086091436e861d17aa13641048866848b016c3a940f1817a016c02180f10ea21ccc39784bf0c12091c0ad815f07b207d40e492e1006a1f1412243d9869e0d8c189c6872ade1594157cbbd1a8e2bea123c043017a03c4399872f0c1212fc3a8871b00b606743f085df07b24bd40e481c5048e0c4c0e3834f055e0f7c78f8ecf1fd639cc51b812b01aa11721efc5c10816064c16242af869e1a1cab78045055e15941c443d9869e0d8c343956f0aca2dd21eac45f094d03c6078855e86c71b6ca3183d4817b02f42ac83628367131c28281b30a0d0d8e05e804300b61e0c028811d20e61d4c35e94cf09b22004104d2e9124106ce3718870817b02f432f866901e2016c021860911621de497a93470abe1c6c3a887330412126c24c84070c5e29a430681b307b20fe40e684fd043e130a104c6c1008612fc07281cf018603048788363113a0f7c10443d9808612fc11b87330ea21c6c36086691162197c2f0805b03c6126c24c83a907b20fcc31785c90366134c1fc821f0ee355bc42a8bba8c13016c27a45c98b924b7c58587708b831e1470b43d9a68629a430440bd81e2016c02187790abe190427a83d9017a19d40e590f12a310f668fa86410e361b0425f934725ea506ca0388531332227428281e307b245649f186090b811de607885a10abd1ce62cf8f848c1347a485283c8858b3a4476183311da103c602187790cd20b143e08051023607440e280f122de182439c47778eee38321eac3d51eed0b163bc805b00860b142ae87530bf21e0c0e5916f09b10b163bc866912ba190c02d80430b42060416283a7074211ac85247c18086016c2ae878391de1d4a3bccb9700861ce43bc86430ce91de623693788ee349fc1e447398086016c39c87528e7717f4621420987f2082239cc55b09e90b169bc875284a30b1412842afa0160abc7fa42c79fbe3fd41638e7a89bf137c81d4735a46a141237ac721297d173e4b485ce8beb26ac3f3454b8bea011459f854b12190416265831702091b3e4588b17093516d628280550fd5100620080c127060a142da43df86fa0f7c46846918d161a442834183890e12a20bfd45f0d9e060c0bf8dbe8d9f37740ca8e9a870f0d3c365838715c22a8a365cffb1d02406479887151fcd17f62fe86868d57046c1a64615897e2b622f2c5e5166917f6279857b2add179624184871d09173e4b88c3702623a3a0bac5cf1b9605d475145cf830e05cc6f245b58fba1fbc42f803487270e4c780457781920a549c14443888643920c2c1851f1113d630a8acc888717f4221438995f60e245ab44c39682311a205cae907122c6a10fc21f0b2605ee7ae8e2302f63b721eac8c71d550e4e74981871ba90abe73d8f290e2a3f7a128c2c91cd1087e7ad8edb02f63882104c785188d061676e81871c45016e02186e129761d343a483a100b606147d281c914c90616021874d00b608240c28043295e52ec9f986b900b645e45064209aa3e2f5437087490e3a41cc22681d303aa05740b0849909ea198c26a84d307a90616021874d00b645e4a8f8bd5098e52ec35c83a10dc21d24a57871d030a06040e9815d271613d421584d5108a26fc974840b0bb6197c157418580861b8426393f3069e06749a381c9039e07344bc82f710e2418c27a86230c5e4b24621867507260af4a5e937d25463d2c18f8e931c7a1c54762405b80b6010ca5d86b927e61b843a494af030a010c25f834f074229940ce92f5039e07348b78507046e029496482490e75061602186e10e9206140e48a24830b0e840c2820915ea2be42b18afa841329c402184bf07421b843a481cf039a141ca03834f09861a1c2798aed0ac62d9202dc04327e61b842a0805b16060944580405b80861b842af94bb07421d24538805b22de073c0ea818080b7190c02184bf297652bc370871d00b6074c016938b0a0e10ac26a82af0815016e0c080430dc212fca8193f3069e52ec38e9347039e07344bc8507280e4b2487884d5043e310c3e9915714d21a1ca8382091e9615dc18f805a87ab0f5442242af8b52500c0818681111a0abc469457796ba0d0458d452f97160d0459244f3964e2e6226fc5950b263e1a26cd379217616da261d0111ea205fc76744bd8982137a251cfcb1cd911a61a78f7688cf137c23584e088cb3b5c7ab817b1c390cd619a8f6088bb39cc78f800d1fa510ee03e85ce87273b2c707817b1e990d8e15e82b7040e130ca0b84e0866b05f477142fb88ce403a17bcc111851091645281c721e2472c24e41f580d61f4202bc16300ad05562ac84690e71010e04e804302aa2e440fa82450e9a190486382f6848b010c5ce4155866a0434021824502aa02a40fa42458ac2) (ReplayFast.packedGroup 6 0x212a124c38d07e9091e32092a8832738e40c98daa843f01c403790d884130a2c18141e3949e29242888a44837b481423f41b5809a01245018a970b3e3cda0d9c76d16c906b65168a4f068228ca0d3d325186633540c98c7a83471c843d686650c6106660c78e2b035a06f457f89a8831f29740c78962832f065c0cc81b51e01067e015802300520a2444741998352068c77a41979f0a3ca40cf8f5880b7016c583418d8d160c020afc2b72a020af208dc8ef054a16dc216807680870944251401f8d8e4864376400d8086003400f80a511de046c1524155a6f210cc2db411b82364bea052c34f003f0034021913f031a003402180a5221e120400f84e7033a057c0e281c7032e0abc189802d02a9057e021800d221e057a0c6c00d008644fc0068043221e007c8d6818c82ef0dac1ce40a5801a010c89f800d008602940cc81c7038a007c273819d22ba46b417b81771dae3c9c73c8e1d2046215c243808b01ae534a0ccc00d003e46b40bb8464814b007c0068043227e46b40bb80a4832f3b5c70e8f27114239e20c6c313014905fe01d803f1dd105de34382af0ac613ca02dc05b2a123d2202dc177031a37a2022c52f15e5007e021800d227e016c00f8043001a0e845e68045023642dc0bf80a480b7010c006913f0086003400f8045023642dc0cc8bcd032e2b5c016805a83331ae40cbc00d087d06568a2847e82ff0abc016d56f005a15940b18686808b010c006913f00860034887801f032a4b249a3804507420e9c0af8163048e14142af870d097e087c91a415f801a010c0168464808b06540fa801f25924bd40758043008a1eb40af817e808b0654021800d221e139c0ce86b91dc64054796804510ae07240e38797206639fc3c0956f226e1d9471441958086003488780a504920e841d38951168e058c2fe870d0abd06261d681890332065c6e841899c520654771417b979e2c0c1a08b3082bf07240af92e106f61a6c2da40a5942a3e0a02dcf8303123b5a00fc043003e003489f4045808600b6157956f0aca15bc343907309e5007e0068043221e01140d383a1074e0a1c0bd81f525ea007c0e281c9038e058c44c84e500b62e1c407802d287e1234282405b8bfa3fcc80d805b1cf1007e0bd81f5008a0e9c32283a1050e010c0d3800d221e007c2908383284a1a941b68208803f05ec9a380450742003402181cd003e131c95692ab0a1606cc9d28bec803f01141d083bf02f6073c0e683a7001a067413b870d005a1cb42af80a503c6007a13bc043001a443c104c5fd08c905ee02283a70742010c006910f02f6058c27a870d0abe2d1a0bdc00d12a10116021800d09ce06741248277038a07240e3804517f208248194045849209dc0e381c925ea4d2c2728645008600348878a6902f64294022427788ba003419a4249801a091621f8b3b1bf6064c75c4221897e10a421785030d16146a10fc4bf0d22472c2824209a02a39fc7968e291dc60344045832d10ae1e643cb87f10f020d149cc8fc525c63f8a05ec0bd200505d60ba86d683c709a433088ba83173b347ba818b200d05ee7738e2d032640ca0adc38d05f903c63208c44817b40047388fff0eea3d3a02dc2c907bd00b6a0c8676803f3cec7f49029200e1c54746400d8086016c006802d003d02b63828b22805b09c4355834f0ea21e0a00fc00d008602b400f92c9038a091c021800d0cd6007c96480ad038a1a447df85050392071c07586650cde016c9bd934725ea07f43a988a9017a156401640bd80aa056c0af889925c21eb4367840522ae18c2016c00d0cde1994056801f038a010c9648505268e03ac0fe88a90cd61a447df805b0ea64dec0e487e1005a12fc02f889d0a0e4d1437190d521de42eca0f82ad21c602f4157838911d6402a05ec0bd05f6102c16289f30326164c70c40bdaade1594343401f8086016c00f80bd0a3a0d7cab782af0aca15bc343907709e502f6021805b015a007c532800d098a1994335866f0ea620d41d083a70dba4a4c5ee945d02c6056c0af90a50a0620fc28383db08ee046c22a83ff05fd007e006866b00b6010c05e8751003d02f602d87530e6615641ec40ad801a02f4075804301e2010c00680ad017a4b2412340ad8086003405e80eb25924bd40fa9347010e046c02d87830e6605fc3378665115214141f98751036619ac0bd81e3015a0c0c1fc80c30e7502b69a18401015905fe3d6929b048905ee1d483c905f20b641fc91d91886087c0bd859d0ee102f6006866b00b6010c2d0801e808b0114ab740ada4b64d0c8b4401f8ea61b7428e8654801b02f402d8043041219043a8800d0ab641dc8428fa529ae18bc0ae801f03ea4bd49a382f7112241643ef8731073a18849d4822123ba183200fc01f008602f40068209210a189ca6b87510c821c6c02d945d11224164715839d2ade09dc022401f801a010c05e8fa5210a18bca6b82090c82016c0ea83c905ca45444488205015a4162006c2090ea20d3c32080bd00b6010c0bf82bb0a8e4bd40e390590e620034261801f06e20b9c27a948515960e1c3aa8248870f1ddc0ca890b1d91007e261834f073a139445d84f5290a2b2c2a5801e801b19040e29059038e4bd41a784e7033a00341ce8387261e3b5473b8f251fde386c42b82c914690e1e0e38641038a41641b882e725ea07d40ce83870492)) (q (ReplayFast.packedGroup 6 0x2b2000c001033d068e00081a288eb000437a4465800215da177c00105dd02ee00080ba88bb000461c44558002199a227c001183110ce0008b82885b0004600440b80024b6a202c00129d90b5600082d48803000458442b580020ad21ffc001250d0fd60008ab287cf000443543df8002237a1edc001213d024e000809287b300043b943ad80024f321c6c0010c990e260008680870f000444743838002442a1b6c00128050d2e0009110868b000484e433580025102190c00128750c6e0009168862700049fd430180024e2217ec0012701040e000810285f7000494242e780021bf216dc00107cd0b1600084d08583000441642bd8002243a15cc00110cd0ace00090da855b000485242a9800218c2153c0010d510a8600087210d7a44fc48088ee853f0edc599429b8ec6272a145c1c11dfd09460e083928327064c466424f93d208c64ea82a7139508a631f86748443398c0d781ab1c9900b60168fc2843f30fc0d281ab1de9026e04d8c3b03563bda0c9c1b10386064c72f4203836230ea0d4c1a9037606c40e18e52835306a45898f40835306940d78e56834f268c1dd89ca823720041d04107800214c45be410595be0b9a05aca51072e28b2056c11b227d029e1c58c2c801304b400440a5886a088204dc1a513b1018e06882da80bf1914350405394020b0201fc047094100b601e85f0803304c43ec4009835212da002c63b0a510006053800503ea0002002c00100c6087c02a805300a21a5c35185a70b52540c55a848912da25944b3896b0bc64d9c23a400180020014964805e800b00042d38019000a08c4004822913f60bf414d82310059001600c80010c52169c30f82bd000a08a44fd82fd053600b61148063020e02940fb4005849e0014334895d00021a3c2af805f056652ca002c61f00c6000400286768033000403186970012166c9bd828b03ed00261628000800b4bd4a974001800a002400081a7003208c4a9b802d26b6018c2d385a9138627144e389ad053e178c180402d8c3e1a3c39b80ad00bd006600081a7000a00242a080630b4e16a400c921f26b629b44e189c5138e26b44e4829f0bc60a8425d400180020e9c39986970e861a8c347839d1ece00b41288ad9134900b634b86a30c521a9434794ab07062b9c4d288f5089e026c08287be80030014a9c801900020f842d38009005a19bc7b395732a82270a016c23100c61a5c31386a30c3e2574338855f0ea6147c29f4019800a018c591805e8013018cab2805e800b000401f86290b4e187c154802d057a069c00c822905f627ec17e829b150a002420f80b50b6230d463e82f502661f3c00290aa80130a6c6808c931896485412b8009026648e449841078b4e2a1403185a9135a26dc4da85e3242900b60318697005a1ccc3a98749020e084c2a0883514ee080a083c10700590aa615485a70c52187c2d682bd034e513c1569362855300b439980630cd2189c351895d0abe14fc02f82510872436413782a8849f018caa5402d8c3e093c01686730c3e1a3c03186970d4618a435295632a5e09bc15c8d03130e358418d8d4e805b166c12780632a5e09bc01682311ece2b52016c24f00c654bc13780812ac61a5c3a183a119d655046a7805f12962bec01693ce86033404150c2a118950b1603182c485f718a430f82b900020f842d383128453169c2d68228858b4d1c97a90d8855318a430f82a8855b018c507420380c6169c2d489e713d627945f189e880c7018c156806b21e2080a11ac38f092d018e156823500aa014403182fa855b080c162805f055a080c30f8960855b017c101861f0e021b9c33b429f800233d42d88d5c84070c0410182ad00c6487c9b14203853e00041f0937900c61d3c10189df057715ac4f1429f8576166a14dc29b053e30d215dc05f0e0e4cc419a42ad814e0c8402f82ad0e9e147439980630d2e189c35186a50d1e080c47a94ab22f20d1438982ba868b1a9434786a30d2e52aca5688e500d6205a083c7330c52187c08343218d2e1a3c180870b26620c04031954113810ab618083210d2e1a3c156870b00be1ccc03183a70a46149444f82fe8643187c33a82ad80be10e438082ad00be1a5c347852506420d12156c05f06021c0419a861f05590d160008ceb1b2631cc626841b08be205219ac0630dca1a5c35186a50d1e261c64a8d4f2a820d2a180c5a90b56017c28e90270e0e1c14180806300020f842d392e51a4255cc50b4313999a2f6caae8a84860300041f086970d461a742d3868f04da264a17ec0010b4e30f467a88f11ab9006600c8cd101b630ca17dc4891145018e03182f7801a07da162d40700bd093e30f867680c7069c053805f0a3a018c3998fc7001a187c86388d480c729dc02f851d00c600348db839f11a9018e02f851d049e189c34782c50566013c03580630aae52b2162ca770b5216ac02f851d204e189c17b82c504050bde34b851e858b239424e804f057709441d0424f80be147415d82c500be00041f086270c3e16a42d5868f204e02740d38faf08f20bdc38287330abe0acc02880531532165c12742f780be250415d809d1f8e2e7215dc05f0a3a017c4a082bb11ca1d3c10142bb80be3f1c15d8202858b003402f87011f8e080c28e82bb92822392156d21f0ced0a2e44b874884ef15ac2b7894e84a3189c2d685ab02ce) (ReplayFast.packedGroup 6 0x3dd4802813b017a16542e387a91abe028421081188143003c7ba80bd200a04ec2ca85c70f52357c3d38be70f4a30240c5854101a6067469c8d351c26022c05180a1116e4efc31e827b0cba204c20e81198a26033e273810c817b003c025403f829a003c7ba80d3033a3b3458c803f0f1201e63d38974807f3b340078f750266053458c81a1001e3dd4766814d1632034c0ce89751d9a003c7ba8133029a2c64a4c80ab007e0ea40ef403f801e053458c819d011e3b3407b87a50f3a0564222803f02ae0a043d38be70cba3dd469c8d351c26136c9a7863d21964a7a03ac19d12e901ce14b934f1c2500fe0078f750ed230243d2814d01a606747668b1912e9003e0e28f1d007a067401f9005028e003c738804f01ca006c44a80872006400421884f71ffe4ecc406879b0231003e03a8f4f007e40140a381c51e3a00f403c84e709ee400444a80cf021a15842b48073001d01e60558075007e40140ce8079086a10c421580bc80f3071478e80751e9e00fc8028147007a067403c8087280e033c801848709521dfc3ca811990ae3b3203cc075038a3c747a780f9033a01540359001091601e43cb811924c63fca03cc781277e384a03acecd038e39c403a9003090e2d2c0e48ffd007e40140a381c51e3a00f40ce80f51292400444a8e13277e1dfc3ca811308763fca03ac1c91ffa071c738803f200a051c0e28f1d007a03b421a8985010e3f4417482cb043500fe0e28f1d033a13bc03a8f4f038e39c401f8ecd10ae01e43c9879720062f9c3c08e13033a022c06893bf0902304422b800d014500fe03a803f1e9d01d60e28f1d09de06740e28f1d01f20d4c3c98789029a01cc9258ecc807f07247fe81c71ce2071478e84ef0a1e00f476680f500f2400c07683d3010e26142818fd105d20b2c46c403d80fa02040fe803f1e9e04bc7ba818b007a3b3401d9005027a01d4126819d0b2a24b40f581d11ce2034c0f787a90f561c44a0a936d084240247ff900307ae11b430292a083d704bc8028f750b2a07ac01e833b16fe2cb20f5cecd007a04bc802813d007e3d3c0ce81c903a607547ba8f1d1ce213bc2ca80d3027324a43c887a5137a07b2097c08100fa07f47ba812f1e3a00f47668139033a384c4de83471f0104be01f8f4f00ea03ec91d40858b2e400a01fc03f08ae053401e819d1c264bd47ba8b190272136c5f387a71f0100fe03a803d00fa02140ce81eb1ce24bd47ba803f0972120470993bf025e1df201fcf7502720534126900304da3dd47098b19007d09b6211841b084240247ff90050bee002c27c84d30c0e14e447f41eb810201f40f581fd1ee907ae03a88b5200600f4040807d00de06742cb814d228e04e445a8e1312f600e4801845903da229c22f87a912b23ffc8048603001504be76680f724e501d603a92f51ee904660e28f1d025e067427b811480eb093401e900102323d3c709914703d6036401c804d04da40241378fb90a7a036401c8139222e1e3403a8ecc84db00f409c804d049a06745a741eba00e384c06c80390232451c01e813920020134126819d223210641394119a00200f419d84291e3a04bc0f5857b1e3a06740e381c91c2639c45bf848b09ee04620f5c4292002384c0f58f7504da14f620b8413200a134c7ff41eb9c26036478e819d09ee07ac0ea8e7109164efc3bf879512523b320f5c03d1e3a0cec0ce8b7f001a07aa214d001007a06740e281d11eea39c409c848b1c26022c4de853c84db00f40e28f1d025e0cec126819d038e07247388b7f01a216e424593ea807b4bd401e804b937a3dd201ecff325ea3dd470980d904da3ee401e807d010a02043dd8fd1009609d4804824d033a10a4802859d083e3ffc97a8f7509a6062a2cec19d049a3fcc03e808501021eec7e8804b04da3ee401e92f51eea384c06c91191eea04cc7664429827610942ca93d887a73b342088435085e10a48028fff200204dc1e9848b09da0fdc403859b8f12003408441c5802639c409f81f703fa3b340e28f4f033a033c0768e1300e6400c24394ef278212a48038fff0efe134c3c59005026e48da009c13f002515ee0c58f748497092c05945778f520d0c40f455b863a07b2252c2610949152e07b912a8a8f03ec0e291b284e709cc80443478f4e1e2492541e5871627520c5c18b16e2401a0c5c1e503150c7618e81ab1e390c760ce81af034a06c47388f4f1ffa26f407d919701223b347f9816906d63fe418e89c083072d2c0c1427384e609d47f9813904de3ee40f2854103163b34a0687890f4e384c06c859103e1080610083468a5f165c2ca901e8a5337ec2ca8e348a4b00344e04523a9b6091a28fc00d13d9146e85c950a876746e44f540478766247201fc08b008e036401c803f27b1118617d8bf2837b06f442b4395872a1182281c051229513d68cb94a289a312fc36083d889931b741d644c5a9760432261c00d13c50a9638c94e6819b46bc15280cc8977508c49b90ec896f1b7435e84bf054d128e31d8726881b4ac48da840c85130a24609448581ae12142e844a18d5a4afa24ec63b0c25125e0c089a284a3094459742039f2e06ac799409b8406026a246c6450559122632d800488ff2cac56087f3176111e6305833522a6139223bd08908524fb489284c8854b02541544251a33e269a0cfc251119902b6152913f04ea)))) (q (q (q (ReplayFast.packedGroup 6 0x13040158172825f020c3a483a9010207bc08c81530d5a04b41878723093a0524050812e810702040f7811902a61ab4096830f0e4612740a486990dc205cc1d5802b96de00aa040d341295e0f1492e80c301021b7c33789a101064d1c52b4153819e046439193f317162a1c916838f04fa17fc43d87c328fe27a2096d3f3177a046424e86ad025a52bc086412d83de0c3c5618a830756078208cc723029229e49f98b5d16a2033c0f7871d16ae472443d90c102322d4c8da94af07522ac413d812d16b6195c8ed412da36a05245b7822a82332d448e4887b0f861c8c2b08b55089a29e45a883a316de27548258e2928fe383c13c86650551033e38e82ed27e604b40a480cf236a1d24958868b0d321b140a9849d02322d745ab8b5303422d6c28884a10bc2178c2b08b5916aa020431f85c5089a14fc1548161248d04660a980cf0e921a648da812d27e607bc08c8a87174e48b45de838f04fa15842ff8bb310e6113429f90871f5504660f7830f02a6127406782ed0d5a020408c821b03d62b0a10dc1ef061e054c24e80cf0e921a648da814902e604640f5c3ab005505ce24e912f14d604bc13e844d169a14fa040d1b50186266c040821a819f04b40a48b6f019d0466096814916dd033e1e283a9025a05249f981ef019e2b1c5628ab1157629ac24e86ad061e09f43448541251a1522067c3a902924fcc0678153093a0464226861b22ee05344f18541177a2f845ab4153825a00344f54119819e04b49f981ef02321ebc3fe887f02a629f48e48a8682a707bc3d787fd10fe1fe4423830f089a0f141d493f303d6186c8bb81d50a82546c11a815307e619ec4674119829205ca067c12d02924fcc0f78223019e150c08c85ff10e6421c11c40cf819e088e096814903de088c5df88b3045e21cc84387af16ad08be24e938484470ea4096814927e607bc2a182230dbe08ac2ff8a8916be2f3c5d4827b097e1b3487a84070a1a08b408787e484570f141d4814927e607bc43c8873210e1ebc5ae82991419088e2a18b7304462d7c5a88b5d16b629e45aa849d088247242d2865704f643aa111c7af0ffa21fc0a9876f0f5e1ff443f817b093a1caa0a9cbcb24062f22096c2ed03de1d342918641045e46ac3a3910f24ba19dc1c285e107860434111822b025a2afc5d28b9f16a6054c686412d825a0954421856108fd09563fa82398f5e3032115c9bb13ce26c44ea89e113b6169432b863d08820a92111c747078610dc92e910f23561c742268c9702c20b6c13f86d10529086e97a8a56840b443c1f641ffa95e00344dd41ef801a272a0f5d2b123561b7c38e844d0c3607540ae84992a3619a433184330806176c10583e683cb2af439441e1871e00aa0e2c651050a0aa2050d1ef014200aa0d0c14916be15042a98545251a275a0c5c14916bd05ce00689d48293131400694bb0ece250a09ccaf716520d045d3412f957e04b62b08ac0823315845da40bd8d72028e05189ea81571a2c26440a38d720794050c6b91381021620c85cd11860fea03ccf83034a3d5a03ac475080901ce2bf8bc080d31b04a68403f8e9a00fc157834f0a461d1c0fb836b02e1012e23084ff238500fe01e816d029e07dc157834f152a3cf201ec9e303ee1564157834f06bd00ae1b28726803b0a8446a4009803a3dd400481f6803b26f418e80091345006e94184a8801f16545244009833a003c7ba801d1ce200fc78e8009200a384c06c802b2006062c2ca84ef007a22d42368fff083a006a01ec009200a00fc78e84ef001e3dd42ca8e1301b206748008505082e0274495402b80124014210800f1eea167c70980d9007e3c740ce84ef0037012c4954009801e3dd40048085001e3dd401f8f1d003a39c401e819d003605247668ff300563ff403487910f4a54ac709402b9d9a0074738800f1eea06740ea8f4f163200ac45a84571c26036426d8be700f100ae00e8e7101d200fc78e800f1eea00f40ce8d3b200213dc42b85d30f321e4c18f87bd17ce3ee403992e30456088c4998fd1186200ac0ff832f0472146443082c30b760c040644009807e3c7400e8e71007a067469d80a12006006c0a48ecd1fe6002403493571ffa0cbc7e882e100ea215c27b900080eb03a445a84910c860cfa004cecd1fe6003c7ba87910f4a01d401f8f1d01ea0074738800f1eea00249e58ffd03aa3d3a050c00f1eea00fc78e812d033a03847668139007e3c74766800f1eea038409684e7013a0d1c2ad403f9d9a003c7ba803f00eb0364709403f807e007473881d11e9e003c7ba817300e900fe0078f75003a39c40e88a131e9d00760078f75033a034c01f8f4f017a3b3400e8f1d03a625d44f187a51812384c9df84810ad22c343a289de803b02ac0078f750142062c76680bd01a600f40ce80f50146052408c869f0dfe1c1c80484d31ffe107c00e825b04aa3ee47e882050c950466208842b0d7e4002055c11909ce003c7ba803f1e9e3b3405e80d3015606740978f1d03c2215c3c98be702ee0a5c1aa8e12825f028408c84e7001e3dd40c58ecd017a034c0ce84fd09a640047ff848b082617443d589748233028401f8f4f0232284478e4119821e0434050800f017a02ac0ce8bc31c260464240848b0ad215bc8008a072356103a08cc063052e0e72051cff9017a003c7ba80d3033a30ac7f940a1801e) (ReplayFast.packedGroup 6 0x3fe48228fc501ba40d206dc5471ec100e680a8259007102167c7803b027642c480a8f8f027607c42bb8348807309547e240199c5200e4248903909ee01242408d6301f206dc08a87990f2e1f54404805d206a096c80a808508aa002400c80db206612940b38661208902162408491207213dc07c81b7022a1e5c404805d206a1e643de87d5039e030c819832d003219b48228261083202141fb83fd1fc60f442e58263049100661968e290072002406d825d094a0bd400c904508fa081c820425b8332021c822800904be22e212ad01504a609847f1952120890926a00931a827b105c20e903907ae40d206ec26b01ba40540a2834c81bb057c820813d01ba19b481e40dd9c523b8c2de8d6308be03747b085d50205037606e9236800b273c4e989af0ca6001204ec26b0139082e06993d681df0f5c23793d30bae082c8ac82a880ef10bc0778076847303844a6423784ca0272103c15f282e16fc01982070c224e7200dc48b003508be5248a470a8a2942115cdf10356375a114c1bf1ce9088e8df8833027e4f6c8d9422197820eec59641eb89864fcc4f181f703d60d3c157836283d7130c4f193f30dc21d240fb81eb05860f1c1b5834f055e05c210dcaaf177d07ae56181eb09861b844f191e5149222cc356821b0c6a08742a682dd240508763e58bac843721cc8438b2d0cfe2d5a0f5c4c3221e07ac5df42198dba453c47e4205859e13720ffcbff13a907f617c828329bd07e62b089de83eb15942bf8a4881bf0dcc06f41f38c0208a2011c6c1004507ae3a5803f13c5078e320845d02ce19da0f0c5611491008e2ac8022831f1b540e1818e838b14bc7be85931ef5059e07484008143101c05040998c4a03a415e40238e3e512c9d8917709820a9c04c8022817f415c0b392dd004501ae0358a408047008c05f41a180460a2208dc0230235066601185e88317008c2214175804617d20b9c0230bb105a6011832680bf008c02f40978046025a0afc0230dcd056e011889282a7008c44841518046170a0a5c023070d04be0118886825b008c39241198046220a087c0231049037e01187d6813b008c3e6408780461daa038c02303f100d6011803480df008c043406b8dca29248e4887910620d840f184bf00de29248e48879106221bc2f083410a9e292c8ca8a4d0dc601ac8ec406f9492472443c883110de17843ed830706821ac436193e304260c8c1cb89a280d708b4358806b0a1e0d84432875d22e62902035c3071492290436691c910f22fc419b810f0a0d01560ba859314c101462b08a46809f16543ab40258572157a011c1f5004a008c4978565124d008e02780510a8245dc44f8023009e01442aa85530892251a027c055009e546a028c071004a01ac037861d00a215bc457895b11f6058c31b405180aa01442828a49117a24140b1821d122d01be44f827700dd01c6012806b009e01441dc85330e2615cc2c38954804b00944a2406d83563982035c04f00a204bc038402580da01ac0fe8025115a227c01195150a060094037855327e6013c028897d14c624e448988f701be235a037c09d1491009602793f32a2a140c0288221127224bc2888922804724f4012812d004601bc0b4806b00da07cc027805100e3183c456406f80de1564037806b00aa013c0388119284241dc25c892f0296179448f414b913e154448d4119913e07d4010806f00da01c4293809d0b460464828412f80a2013c0ed406f809e01ac036806f025a01c4470805103ea076a096c89f001a04b4036806b03e604bc456889f009e01440cc8733032504be09791ad1f6104be036889f00d607cc455412d80da227c03581f3025a0bac3a8836b12a104b6037806d06ae227c03581f3009e0144096860f035a05c2096c6410e363ec41bb836b055214cc82c411980d601c422684490971033e363904681830f842319174817f040418a8168814751c40d58996814347d421c90f504d21b8ca5084bf046e050c04380a10936514c05f873e814312fc11b814323ea1b8ca50843921ea09a42598086810707bc9f9802b029200341a783a10082028c80a402b83de00ac9f9874d0a4605448d5925d070a00344dd804113aa1dbc4f3400180021d340414001a7e60d3c9e3911b22de00ac22382b30e3a071432280012972521421383d7081a0e940e781d707422f5c0a582ff02be2e5a020c9e906822702015c02b0e9a0102015c02b010746ac1024041808200ac1f686df0292003401591090e920ea4a42854115390106015916f01824f1c38e83130c86442425891b50dc252ec0eb8465041e12fc1ec850709ae1354151402b805601040c58041019e020c10c8b5081070e4441181ef043229e45aa8ab10e9a18f438b844104f646ac3a38b5b07521f1a020c02b019e07bc041844d00824d0434c853f029a208c5c68a8902b627aa020c0830056033c4118b8d03de2a24563804113d5020e04192c701060e4404180cf03de04640508a81158201044f0411995761d3429191ab070a0b345c440a183de1d3429191ab0e8e0e141d480a10ff620a408c84090ac2278a08ccba5059a2afa050c30f0f5e53dc1ae40838056033c5448b8d176a09244f5402b893a04640a986ad01061d241d4802b03de0c3c3918149014207fa015c723023207bc187812d02a61ab404187490752020424e8149025e)) (q (ReplayFast.packedGroup 6 0x411481c846f0f22138c0778fe306620cbc819901502ce066459040118012000c274400980063cb477180f5025600c47b0800902fa0422004c011207a000c79680311ec206dc0268a490b2e3e3c0a38ee30f0e1e343c8885709ce13dc2b590390856149c00480151f8e28c2026c0031e5a00c47b081b7002240f477180f5025601347c78147001a042434a933f0f0e1e3427384f718121e4481c842b0a4e002480a8113065e40cc7f181cf046e060c73f40318062003477180031e5a004481e8031009a3e3c0e38e7f01ae252481c842b039240cc0a3819d01ea04ac084933f0d3e1e341968009202901360ce80f501c2165c006936e8063004481e80031e5a00c47c781ab0b2e2922018d3c5002240f40018e7f2982035c2438a490b2e163c7c79043296638a48df80eb01164efc3be84d317ce40d49c7841b08be019423e400980063cb4771812b007601240438707001241140718423181500560018f2d1dc604ac01d8049202a451404e800901c6097488b93df084640d41039044802300540084017833a000c7968d630eb20f7c0e090328023005c076801109ce3b8c0018f2d2966067434a40178022139c77180031e5a1a547c7800303563cb2008c01501e2004200ad40704890046a03801113c638a40018f2d1dc603d40958f8f002a005c0d590390ac215a4084878718124efc73f8491116a155c4fa40179f1e000c79681ab14163b8a00acf8f00063cb40d58ee301ea13dc50493188023000c7969043002240e427b89e3140a15142a7807f22f22e02008d04300222dc47c74011886a051c92c80ed00de1af42fd83dd047a062c11f88c4800f04345244003802e09144f180171f1e164482185952082165c81e84350006050c771813309a605fc1f186bd0036358c508812307fe3d8401882e70dee01849d19045202a1e3425290388007005c7c780152082165409d84e7000e40d420e8513103630240019039016238a406c83d5207a004424880e913ee460402d40118162005c73f94c9277d001e00b8f8f002a41042ca84e70162001c22b800b207a11b40c889e2801704ec07084a6800f000c81c8501002e3e3c00a9041027616542738d6300161b0c17d8011207a1084289881d1abe1e243d48421002e3e3c070813b0b2a38a47718245042e08e4003819d232e0212008c00320720f5c00586c3002e3e3c00a90410276165445a8e7f00221e9412285c68023005c7c7801520821654a648a491cfe034c00190390a02139c0588c090f6e12a405b858b1ec20b0c39e81d302ea3102001c0171f1e0054820813b0b2a139c05883f3082e144c40d881d100a2f9c02e83f7206a0044026903d00ce000c2db8bbc80cf3e3c22b846d1c5206445a44003809a40f427380152082105c05880171f1e04ec2ca8513103620141fb83d100ba40d41fe882100ce006c0014067849a17ac01c8077208a00249ce82571f89013627380b1002a410420b80171f1e04ec2ca85131042202c07084aa802b005c7c78015207a165c0334015802e3e3c026801b0029013600b8f8f02663b8a00ac0db09fa40e402684fb09fe139c05880171f1e358c05985912086134c26a8ee3048a40d40bf82a700ba201c40288030eb60f9412680150b5e49147e240b389fa40e42738017018e09140ce81430162005c7c780b303da410c3d284d3100a017481a40db89fa40e400b8f8f082640d4269824516e2410a063c0171f1e29240d292571ec102ce0ce80b1002e3e3c0f687a50f5630243db85890a563d840e981d1206639fc2e880b708320b24822810f1ff102c605880c7021a02cc063c0b1002e031c2b882451345031e00b8f8f149206948808f608163005c7c780b1018e41042ca8a490b0e443c5e040c7816212046b184fd2072120c245903d1cfe10d404940b1816202ce7718481002e3e3c2cb8595207a41040f88e291cfe07445f785091ec102c600b8067848a278a00dc0d91c51005e00b8ee302fa036a00bc01700ce139c820801b207a10842c98ee30a8e152c7b0401b85e23d8400b90411dc604dc07b817d0212278c3c5801a811b124481c401b85e23d8409f915b033a072c714801b1cfd019e90383eb1ec2005c0e58e7f1dc605f477180f7208204dc047819d02121e1c3ce80f88037023c3bf879f277e158c0ac4017827e02340338017023a456a00bc067086a214c2a38f61011a13fc27e84e7027e047c0e581cd1cfe40cc0f88ee31cfe023c0ce80ed086a40e400d80090592035405880170efe10643c59045033209bc80a800d05563f1200dd03904e2057c4c6809d0bba40548228fe3228a0cac4c84017807639fc047824d009a02cc00d877f002e1c4409a901504ea09c4133904500861bac7f140678a8e3d8404684fd2072139c81e84150906019c0ce81cb1cfe1dd42429035105e4f84269904280cf023427e9039207a120c20a8547009a13fc2738d6317e6012c07e8ee3007603cc11d800901c60b1481a805d101a0454063901501ba019a08ac03b1ac60b9c37f8c21202a019e09a806681e740e481e84831ec240cc3a2837d03760d6c07993c5093503ce4ff8a5b075e28f2046c13f0246470c1f58f611c520234771817d01e606740e58e7f01a204520f8c4810916543481c411593c6277c2b48561049503e60ac81f913c5037680a825304ba098412c80391fc6) (ReplayFast.packedGroup 6 0x7e1d5830f05021d843f482d121a20ccc19c80d504ba1ec200ec01f005600745de8bd100d627a2010c5670ae62eda00ec751007e01a4039801d00420034054c0390afe2eb2039c03f003a0084035c00d01b501a63da801c8043181c006802b0ab201aa00ec069004200fc006802b0ab20072034c03f05d60e74010800d005601a438d8073079a07f417c81e30a3501ce0fb80e70ab205b2034c71b075211e40f4403fa35a457401f851d043100fe4a189e28057381c054873d003e2ef45d989e9001a159c018401f80d200fc00f800d13be02a401589e10aea2772034d2c7003f00fc00689e300d2007ca1940698a3e00fa00fc03f001a007c263823125562c3200fc03f001a1b941278069007e00344ef85110dca27b435881631046156429d89dd0c46196418589cb00ae1d8c00f4069898600fe3728069007a00fc0348a4900e62eb201fc6e500d200fa057c579174101a6057873d006215b42b380af00d215649638b9e815f02bc06dc573007100fe01f89e2807720c43ed886f28c200ea06cc03903ce2eb206bc02f0052040c038409996de0262069c1c103623c3a068cf2103563de2063c1db20fe0c6a021c043058d030604d8038817f003418540b7835e3cf205ac1b9034a3972020c0410abd02ce1de829e81630db446d82a8814f197c15440a18e42454c074838305790276390814b052600d204cc3a30005025e0ff89ec80df0a6c4f6406b976e2f04028c567007300c403781f5148d00c6529806f006200e452840318062290c0378a470ac62922018c099148a12fc37091b5221e00c428380510e9e01ac52740518e9e00c452484af0ef645bc00981ad038900c6524806f148e00c40fa8a52806301bc01880398d821d3412389a303ee25448db8746806300c40288a44806300e4525803114a201bc523809d02a2293c356863f0d86127c0378a47221e12bc3348a41018241f201cc06f14a2143c5238bfb10f220c42b1856127e6290c5228a4f014200e4526403194a201bc52380a70bc200c452586b317f621e441880b1148a417c04b40b180de29440188a4b0c66029c2f0822f0a1e147452780b1094100c605385e100de08bc528850f02a217cc5278a4d0d9200c441e40a78e3a014452284bf0dc2029c52586c30c7e41f4612867509a60ac459b8a651345029e5288051148a1474527806f0a1e291c5fd8879106200e452691f5013b158c5214097812e293a028c06f00a1026603781e1148d025e524806f148e14742b08a4480df45e403793f3149e02a4528806b946601ac51640318062268a037c06f14a2208c053406f813a025c52786ad0e46294c363871f0c72029c2268a490ea6153c8e4809910f2291441884f120ee293484a89a303ee02cc037809f14420c8419a81e88167143c26984a10072178422d8a4a812f14b45288097014f290c529856f1491025e38f80b31482155c82b831305460fbc0a6827907d2292c04b86331476029c51640b389821c7c22b80b3148a147425b907328d203ec27a860111f902ce04c8a5281631b34519409da2f2290204cc56b149101fe16c913305a6490403f409383be06a4524408d9e02374c7828f0d11e63bea045c71d0551013e0278f911f2502161148f2080ff191415f406f8a522922033d17913c101064d880670bce27042a091d710f21f6c03789cb13821ad41838041072a0c8c109864913c901be0338541138201bc4e5830700fe05444f2407f8db21d7c2f785e106761d3c5b540778ace268a037c9ed13c615942ab89e080cf15744f54065875e0c3c36984ba80c34a3c05f82b880bb291c5958111173d00fe261803e8017167c005405b8daa2992026c1a5041500ee358830c80731abc6914031801a02d200dc62d013100660e89082802f0adc14e40158d2616ca008c11f024a132c07e83d880130bdc0bc40038022000c00d8f8e800700440018e7f01a238a2001c00900063cb477184e903ee06740e38f6102fa1a52008c0092082004400a85932079005600b8e7f0022002482080031e5a3b8c07a812b09d253042ca83531f1e1e4c3cb879b01da1e243ff8695037a38a400a8515044a0d0c00690932029005e00880092082358c2c9903d0072005c2088417011a024a00bc009208200442c9903d01d2163482185951f1e000c2748f2d1dc603d4095803b0092016c2408491207201341fb805d07a240d4217846d00624c6c00c875b0c7e3d843c8801706a50136004800309d241047968ee301ea04ac01d8049100e2014406878910361e6c084810b0a2a0d4c026901506861d6a02dcee300063cb48c18f6102fa06dc34a40398012410400184e91e5a3b8c07a812b033a0d4c2cd8792806310bc018401580063cb477180f5025600540844031849a00e40a2806e8023002400184e90022002482080031e5a3b8c07a801500620c94026c43f00063cb4a6081b7038203947b082f3206500c60088015001241040018f2d1dc604ac01d804925d64054004904100063cb4771812b0a26206c40e87910f12138c19e9430802b002482080031e5a3b8c07a812b084210742128417027a40f481a9045207209140cc9015002a045c3c98789032a4e742368188802b000c7968d63065e03bc7f140118022002482080031e5a3b8c07a812b1ac644ac0848695084210742128417027a1e1c0ce903d206a))) (q (q (ReplayFast.packedGroup 6 0x2eb410e842d0c6a1554541887d013e1e8c0cd81b1045501760018031165a044436f8bbb033a07dc4f1805d0dc21d041e08ac3046601ac27682511e36426c79c406b91f22542016c6df00622eec596819d00061b8434d94b106f6473c0168ac280d300c4034405d80ba000c2bc80310dbe2eec02e819d0db200c45de80030dc21b1434c871d00d62eb40348b2d10a21134910811113c615040b29101043a18e425083210bc62a0c0658bb9013e18fc03a8dd480d7017401880030b062e5202ec0310dc2001a018c0030e7a05242b68030807715b44d1402da4563c52001c0030dc22e82001c6e100ba1a6c0018abf004652c2001c02d0dc2017453f86d9174e1ab436f8ba516521a2c0018385094621ec43c8847288a2e8c31f803b15ed000e370805d005a000c3708b290dbe2e9411982c300ba29fc016869b0e820dec915806b029200e2035c3b700d63f7a001ca7f000601ae1cc89de80bb00b437086d9174e1b7c5d28b290d361a2c14380f3157e08cc322848d01ea01ac2568381007223e43a090a91e36159c2b892f300b903d61c28af713be29642a98879103200ec5d140f387822492016c6e1005903c601180ef818e000a076c70f001e1c22036c1bf00d9026604c89e280570f2c1ed83ce803b00740154041803a0102012c01d004903ae00e821a81cf007448a40e5803a0eca05ec01d0179038e00e817a81bf007408d40dd803a19e206dc01d0d71035e00e81b28197007447640c7803a2fe2060c01d019502e600e8a9c81630074a5440a9803a20d2043c01d065101fe00e91fa80e300743a94049803a26e2021c01d13a100d600e89ea8067007450e402d803a2ea2007c6f3005a003c0198367057100ce016800f0de61bec382815b020e12f2016c01d0742003a00bc01d0741003e3a78705002e003c934843b232609c40d18087028204bc228844d0a6614d439a8168801f007400b843b001e1c1438186e5282200b40b1919924c6173c4c1803317f2262c1c98ad1030a137c617825f009213bc28b4033803a278c5fc84de805b04bc00bc71f0de6005c37d8703001e1d3c01a84cf081600b4a4180d6805b007438f82fb020600bc05e92690cca021c15480dd089a031a00bc01d00e200b400b8035017a49a4007874f0e3e1c1401991930cca021c021814105520d2c299853502d248cc7ca4033a4b60d1400781f325020b8c9628267041a00ca021d269010e060404b804313c501c600b92690876003c3a7871f0de61c141e5949700e2199404382d500fe21244909157256a05a429980c680e31d3c1e5802d006a005c1a2800f0e06520ca0881f3258a00cc353810503aa14fa019c01d0e9e1bcc37d8705075a08449e18145004a05a2016c6f306320ae200bc01d006a02f4934800f0e9e1c7c37986fb0e0a1c0c37283c90f0a40b4818902f00e23fd407180170632102c1d684cd05de3ca40248131068a50440f983f1182a00b48154017a4d200cca08834503e60fc4962801680e300743a783c9017a1c143c2902f001e40b401a926908761c7c37291930cca021ca3c814105523b647c2842d1e52114c09680f50b3e032454693ff253a2924815800d224d00d621d800f0e062fd41388071006a0a141044071803a003c3818bf5232605040949269010e02f43a7871f0de61bec3828103099e102c03883c90f0a24240cb902d205e3d647c282970b3e166470f40718c5e189416a82d7032e07645248a19008740b439c902e806b09c421d871f0632102c26681a1006a0a3c181400f8e9e1c7c37986fb0e0a198c06082a9087602c4007804300e205740b0926302d221b41c440718982030429f40438cc60304007871f0552058c149829100e1003e00e86630182003c05e82ad17f1003e38280b10e9e21340b4871f0cc60304154804314320f2c8178f850172102c29880a9001d02e610780dc8087007438280b10e9e21340b485410df61bcc38f82ef0cc60304154866f06760ab41c182930522028460a83cf12fe02e4a7d8043006a1334205830506f2065c5118a27143e17bc51440b18876198c38f80c1055202c43a786f30df6132410780df01b6418c28588e30231037e00e80bd01be039206dc84d01b5039625c837920e5037e00e80bd05662fe206dc20f01ba037c18b8379232e036a06ec3190796040407e80db832e125a060c0b1089a112421d84b881631c1437d84b5085e007410240a9815202c40d881bb1e7d02c67c281a51eb102a60c0801d07662fe41bf89d48133067406d4073803a157a034c01d177d008e00e83a680131ee400440218132007603980210e9a00743a3852302ee00340fb8950804301cc006802100d2008c05440218046008401c403f81ee1f24084403d83ba030200ec03f0046007457c803d0ac22bda01fc0dd00e600fc349864f00461c6c072816d02020a1c058858081cb07dc0c092c7073607dc1e58a1901cd00fe268803e81c350e40b580fb0b6901ae1e184ac807f01cc00680230e3612dc01f8687035a15fcab7403f80d607dc01f839b182e12b201fc34f079600fc7bc40dd803a1492011c01d0a4a008a01ec01d15f5008e296803d0072208c342856d0ae22e44370802281b715c42f640d591d2299a01fc01d007d01ce00e89c0807f00fc515406b803a252a01fc03f00d30074582403f876a2bba015d1b50ea5) (ReplayFast.packedGroup 6 0xfe226812717e601a40008037825e00c60098022805f112401c8c1122b6183c08f8449182200e48ad860f0062049438f80a5097201f47d2802f01fa12dc03380370cd201c437084770002476400382428063112438f8c1100621af41c64031889230448ad81810062008a01bc039089230448ad860f024a443c04c401b8c5e46bc00d84948063004c000401d803a01ac72581af1e0500660fb80130e9e00e4143872100320dac01080310cde0ad401d8037062610b44fc80c101f626a2018c0190042004c3a78645050e1c84018843306da00ec01b842d11aa147436e80e0806f00e40c7809880630dbc32280130e420db424694110df21bbc22781030a6a05aa010c36b0c8a004c14387210142008415e939b231601f40f994df085a01b2010c2f903fa54440f990b88033006492d80208033004c3a780390032305c02c401980261d3c01c80370ae603744f64013808a0d3c00c8013001a0524018803f00321392018c06f006100fe0098149001a0064290803f00de030c573403f8026052400c834f008a00c6038901a802700641a780450072004c0fb803080270a1c022834f003200fc01c8013008606ec0d88f3d03f6001c0388f8280870a1c022834f003200fc00980391da23de470b81a50c8a061c7a980a124ae14bc4f1403f807200fc0218049290239d2024c1c303623972021c54709d646ca01fc08503860704724403181a206c4145401980ee006402183bf0092075c0e78053069e26040ce8045050e1c841ac8645006203a4180804d019210cc044803f1dad00c60a4834f008a278c03880312045014e1a78149008a01c47ab404d812a123ca024049808601dc00c834f008a05240ce835913c601c47ab8ed71cf203dc04781570f421e0402481cd12e600fa024ce791eae076c7c18595009a4094346901c808700641a78045007207dc02187210072006403b834f008a0a1c4f181f70ace01e403886450116001c0b382c1019a28bc226844b088e124c26c948325e201cc9ce8052803300640548077069e011414b8049033a05cc0a48ae700e2120473c80631c39012601c80a9069e01144f181f728e6495c0e28b7b0cde012203bc34f008a00340fb817101520d8a021c0b5016e395201bc0eb13c500661b58042802f00e473981af037e3ddc8d98f1e802345e454d4001806e07dc03b8017006e004400080db0072016400c819e80ef00dc03b83cb27e60d3a03bc001002e00dc1b183cb27e6011202ecaff14e5007603581b103863912008c05d0002005c0c04001800200dc0084001800a27544e08309000200d435a8077221e278c00e8017075201fc05c823524b626c203fc5410a9e50844ed407793aa270401b803507161ad40028309007227b44f483b5019d01760fb8037801a149405e89d500020174a5789bb006e272a02ec00d006a275429289ed11ba272a01bc0350d6a00dc0f286330c7215044f2805d13b5011603b830b055e01142b884f2808b0abc022856d0271011615780450ace1a1a022c4bf033a0204071807f244245e4226814d008a45d443e87a301064154374871d066a12349de408381b60c842f34081aade02fc0d68573055d01fe356861880ef02fc0d6407581ae039c4f1406da872089a035c1c100d901a68bc86dd0d7a0554076406789aa012a032c6dd0a3a1aec21d80ac80bb12fc3c7405980b23e140e18e5e80b306c4a7440499f0601e40d781211cf1011e2388166808704845bd403b8a6601cc100846b297100ce27e91c28063165c7c1402d81aa239a014c19d02da00a400187488053067401480710d6e02440b580fb01a6080a014c19d1f7650e40b680730f721af432188d504021b7447782fb013900869cd8b7a800300044ef401f87623d1c0dc8e648003000415d89ec8023278c03b89e08003000401d89e280030004041803513aa1c6400889dd1396276c31c843d24ba46ac4dd89e70502197418885a506a1004600889e28003278c000856913b900462b0806680031d3c4f4803513aa07bc04080011376276c0728058800b00844f1874f000a00444e9856f1399004601a89d5005a23744e04005802200d4010874f003e26ec04b89e313aa00a41fc8005006215044a9907713be00ec226907728962eba018c06513d900a600880210e9e007c4f180290cd205bc010874f003e00444dd828305f202ec1e59517212207f2014c9bb050610b417c8645052e025ca178b97127e01cc01483010f6607f2014c4811ad6368469883cb22f6097c0ce861718dd0046010874f003e26ec0088028805b00843a789ec805300843a7801f13762484120803513da0fe44ea89cb13c601942a089530ae6054c4d1401f806a00a414b86e513aa272c016838b00fe196c36990fd1116007c11682331242279a016c7af0ffa21fc4458c9d21fa286c1f789f1010e47e2014c09713aa0fe4014802d13a612244d7402d8f5e1ff444590fd13d900a601980490086196c957402180424fcc322829713aa00a44dd82810dca011c01a89cb13da1b4c87e865b11ba222444590c1003e44ec11989e680530084008c01724b5001e8f280038dc200c4003819d00621b8434d868b03ee01740018011024e440403d802923fe031404940038db200c402e802d070a000c0ce81f713c62ef403486ad01360dc40ce81f7013605342c18579172a)) (q (ReplayFast.packedGroup 5 0x5ac03d828d06964602007c0150122005c03886230c86197c007925701f6466488094a3252605ac36e80250a6d003e321863f002a006c00b8071003200e400f807311fa003c110822b004e1614008400f802a1ee401c801b002e01c4321801f00e6003c4c0863f11fa1af4298800b0cca260c32f801903ce11ec7b4802b0de2134c0118995011a0704466402b83ce27f402784e11f4202cc61381b52259008600a87b92736199417e401b802a0ddc1ba836b002e01c43dc801b0242299401d84330056029c01286f10dba06340168c27178d006e00a837706ea005c03887b9003600ec219802b093201cc01280ab0059006e1d4805a802f00543dc80170062005400b836b01dd005e01c8015002e008401140178072006c00a87b901e2005c256805f2316007434d8693002a425c88a4031802e0f3a00ac00d0029007e00f8e2a805f0dbc25b402180421ada00fc1b103820172002c03513c6007c2b589df005e27844f1801f006227a400286dd0d7a1474032806101da272c4e089db0bf2197c35a86390a9e1a0c4f390f91376015c0d34031803e1cf43728071003500be42d801f800227b44f18007128627b400389e113c652ec02840178c8a0a0c0fe82f90c1611e40b382e5079608540094009800207dc00980231eed001e00380030001001e3a493f300021d9c0048007002600e40fb80a902ca0d3c02280c708d2005c0d581fb1e3d006e000801301e100560008009801200dc00f8015009a012c01980b100620b7c00d40158012007c0fb801502f2278c88180490161005601b800900ce002400f803f005e01cc00a81f7007a01540218040802b11b40238015016100f601f81f713c60604011828700790136349804a8093168c5fb866302cd00fe0248036803f00dc004802f003e01cc033803f0082010c024c4bf0cf9010e00986bd0ca2119c156403f803e00e40fb81a9006e010c33e803f0079010e00f84bf007a00e40fb81a9007f0da40c0403d801200bc01b806700e600c4270846708e60aa2018c6930d7a00c41c0401f805e07dc01c8075003d002e33180a080131c74017820100161c7401780390afa12bc004400b8e3a18ac3908037005e05bc4f1814f1982235410084e70902312424a84fd198a088c658800b08ae00260398008806f0004017803903ee00dc46a93f3008a0d3c051403791de004c01180c7043d00be5b3803703ee00fc017844d0c461c7c01c803d0c1e2bf4066804301be00048ff8071290613042274043843e04bc8f583f8807f00fc01bc037000100fe5978038805f11348a9802e806f1c7c01f80ff0a7203f42268449006e12dc01280030059) (q (ReplayFast.packedGroup 2 0x240f380d903d602ba001c2f7001a4fcc005400180020bdc006800b0006001c39080150c8a004c1b6839f0d7a0fd2005c0010036005c03880150f7200e4005801d220200bc0c9400b8036005c03880150072003c008801f0052002c00a87b90a6214cc01082a90cea0de42274011802a024407d911503f6) (ReplayFast.packedGroup 0 0x28001018e000c17b800d0016001c01c834f008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30340 : (runProg 6 (evenMask 217) (s30340,get4 s30340 0) p30340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h70 h74 h78 h90 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30340 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7672 u64 64),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4868 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,(R Z5796 u112 112),Z1802,Z1802⟩,⟨(R u120 Z2703 120),(R Z6796 u70 70),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R (R Z5119 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R Z6122 u74 74),Z1977,Z1977⟩,⟨(R u57 Z2920 57),Z7005,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨Z3095,Z7192,Z3095,Z3095⟩⟩,⟨⟨Z660,(R Z4652 u112 112),Z660,Z660⟩,⟨Z1498,(R (R Z5589 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u47 Z2418 47),Z6638,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3386,Z7442,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3729,Z7719,(R u65 Z23 65)⟩,⟨Z897,(R (R Z4908 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1836 4),(R Z5851 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z6842 u70 70),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z249,(R Z4008 u78 78),Z249,Z249⟩,⟨Z1093,(R (R Z5201 u90 90) u112 112),Z1093,Z1093⟩,⟨Z2032,Z6202,Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z7062 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z541,(R (R Z4434 u32 32) u96 96),Z541,Z541⟩,⟨Z1305,(R Z5428 u91 91),Z1305,Z1305⟩,⟨Z2278,(R Z6446 u64 64),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7239,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z707,(R Z4737 u78 78),Z707,Z707⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R Z2480 u64 64),Z6696,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3446,Z7477,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R Z7762 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R (R Z4979 u32 32) u96 96),Z956,Z956⟩,⟨(R u53 Z1879 53),(R Z5998 u70 70),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6897 u74 74),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z322,Z4146,Z322,Z322⟩,⟨(R Z1128 u70 70),(R (R Z5239 u32 32) u96 96),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6272,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7094 u64 64) u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4466 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,(R (R Z5488 u91 91) u112 112),Z1398,Z1398⟩,⟨Z2348,Z6502,Z2348,Z2348⟩,⟨Z3244,Z7298,Z3244,Z3244⟩⟩,⟨⟨(R u47 Z724 47),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1594,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1594,Z1594⟩,⟨Z2605,(R (R Z6738 u70 70) u74 74),Z2605,Z2605⟩,⟨Z3527,(R Z7521 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),Z5028,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z6062,Z1939,Z1939⟩,⟨(R u120 Z2897 120),Z6937,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R Z5293 u112 112),Z1172,Z1172⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6330,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z3037 121),(R Z7135 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z640,Z4590,Z640,Z640⟩,⟨Z1471,(R (R Z5520 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u47 Z2402 47),(R Z6566 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3339,(R Z7361 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z756 u111 111),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1712,(R Z5692 u112 112),Z1712,Z1712⟩,⟨Z2666,(R Z6770 u70 70),Z2666,Z2666⟩,⟨Z3570,Z7593,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3645,(R Z7687 u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4876 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u120 Z2709 120),(R Z6808 u70 70),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u117 Z1059 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1990,(R Z6138 u74 74),Z1990,Z1990⟩,⟨(R u57 Z2929 57),Z7023,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4350 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),(R (R Z5383 u90 90) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨Z3099,Z7197,Z3099,Z3099⟩⟩,⟨⟨Z664,(R Z4668 u112 112),Z664,Z664⟩,⟨Z1506,(R (R Z5593 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u47 Z2423 47),Z6654,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3413,Z7448,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7729 u64 64),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z4935,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u68 Z1851 68),(R Z5950 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R Z6847 u64 64) u70 70),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z254,(R Z4042 u78 78),Z254,Z254⟩,⟨Z1101,(R (R Z5215 u91 91) u112 112),Z1101,Z1101⟩,⟨(R Z2054 u56 56),Z6218,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2945 121),(R Z7070 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R (R (R Z4441 u32 32) u96 96) u112 112),Z546,Z546⟩,⟨Z1313,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1313,Z1313⟩,⟨Z2295,Z6462,Z2295,Z2295⟩,⟨(R Z3181 u64 64),Z7248,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z711,(R (R Z4744 u78 78) u112 112),Z711,Z711⟩,⟨Z1553,(R (R Z5623 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6713 u70 70) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7485 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,Z7819,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1905 117),(R Z6014 u70 70),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z6906,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,⟨Z1137,(R (R Z5246 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z7107 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),(R Z5497 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2356,Z6518,Z2356,Z2356⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7306 u64 64),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z734,(R (R Z4797 u78 78) u90 90),Z734,Z734⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2611,(R (R Z6742 u70 70) u74 74),Z2611,Z2611⟩,⟨Z3540,Z7567,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3861,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),Z5055,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1952,Z6078,Z1952,Z1952⟩,⟨(R u120 Z2902 120),Z6961,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4278 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1180 u119 119),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2191,Z6342,Z2191,Z2191⟩,⟨(R Z3073 u64 64),(R (R Z7151 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4602,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1475,(R Z5535 u112 112),Z1475,Z1475⟩,⟨(R u47 Z2406 47),Z6580,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩,⟨⟨Z765,(R (R (R Z4835 u32 32) u78 78) u96 96),Z765,Z765⟩,⟨(R u106 Z1743 106),Z5724,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,(R (R Z6778 u64 64) u70 70),Z2674,Z2674⟩,⟨Z3579,(R Z7629 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,Z7693,(R u1 Z14 1)⟩,⟨Z859,(R (R Z4886 u78 78) u112 112),Z859,Z859⟩,⟨Z1818,(R Z5821 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2722 53),(R Z6823 u70 70),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z5157,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,(R Z6154 u74 74),Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R Z7042 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,(R (R Z4370 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1253 57),(R Z5395 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z6416,Z2248,Z2248⟩,⟨Z3105,Z7204,Z3105,Z3105⟩⟩,⟨⟨Z668,Z4690,Z668,Z668⟩,⟨Z1510,(R (R Z5599 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u47 Z2458 47),Z6666,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3422,Z7455,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7739,(R u65 Z32 65)⟩,⟨Z930,(R Z4951 u90 90),Z930,Z930⟩,⟨(R u68 Z1859 68),(R Z5966 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6865 u70 70),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z302,Z4086,Z302,Z302⟩,⟨Z1113,(R (R Z5222 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2060,Z6236,Z2060,Z2060⟩,⟨(R u57 Z2950 57),(R Z7076 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4446 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1358,Z1358⟩,⟨Z2328,Z6480,Z2328,Z2328⟩,⟨Z3197,Z7261,Z3197,Z3197⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1567,(R (R Z5627 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2576,(R Z6720 u70 70),Z2576,Z2576⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3808,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4989 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),(R Z6030 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),(R Z6916 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4190 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,Z5259,Z1155,Z1155⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z7119 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z603,Z4522,Z603,Z603⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5509 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2363,(R Z6531 u64 64),Z2363,Z2363⟩,⟨(R u120 Z3301 120),Z7343,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z742,(R (R Z4811 u78 78) u91 91),Z742,Z742⟩,⟨Z1659,(R (R Z5651 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2635,(R (R (R Z6747 u64 64) u70 70) u74 74),Z2635,Z2635⟩,⟨Z3547,(R Z7577 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z5082 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,Z6094,Z1964,Z1964⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6981 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R Z384 u70 70),(R Z4294 u90 90),(R Z384 u70 70),(R Z384 u70 70)⟩,⟨(R Z1205 u56 56),(R (R Z5333 u90 90) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3084,Z7173,Z3084,Z3084⟩⟩,⟨⟨(R Z650 u78 78),Z4620,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1481,(R Z5559 u112 112),Z1481,Z1481⟩,⟨(R u47 Z2410 47),Z6606,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3372,Z7430,Z3372,Z3372⟩⟩,⟨⟨(R Z784 u32 32),(R Z4848 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1761,(R Z5732 u112 112),Z1761,Z1761⟩,⟨(R Z2692 u56 56),(R Z6784 u70 70),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3586,Z7641,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,Z7701,(R u1 Z18 1)⟩,⟨Z882,(R Z4892 u78 78),Z882,Z882⟩,⟨(R u4 Z1828 4),Z5837,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z6834 u70 70),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3990 u78 78) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1077,Z5171,Z1077,Z1077⟩,⟨(R (R Z2027 u111 111) u119 119),Z6170,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u121 Z2937 121),(R Z7053 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z518,(R (R Z4422 u32 32) u96 96),Z518,Z518⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5402 u90 90) u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2268 u42 42),Z6428,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7223,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z672,Z4708,Z672,Z672⟩,⟨Z1520,(R (R Z5605 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2465,Z6682,Z2465,Z2465⟩,⟨Z3428,Z7464,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,(R Z7753 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,(R Z4965 u91 91),Z941,Z941⟩,⟨(R u68 Z1864 68),(R Z5982 u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6886 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z307,(R Z4127 u90 90),Z307,Z307⟩,⟨Z1124,Z5232,Z1124,Z1124⟩,⟨(R Z2078 u112 112),Z6254,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2973 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4460 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z5474 u91 91) u112 112),Z1367,Z1367⟩,⟨(R Z2344 u111 111),(R Z6491 u64 64),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3207,(R Z7277 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u47 Z720 47),(R Z4766 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1571,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨Z2598,(R (R Z6733 u70 70) u74 74),Z2598,Z2598⟩,⟨Z3501,(R Z7511 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z5005 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u53 Z2820 53),Z6928,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4220,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1160,Z5267,Z1160,Z1160⟩,⟨(R u106 Z2179 106),Z6318,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z3026 121),(R Z7128 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z621,Z4542,Z621,Z621⟩,⟨Z1447,(R (R Z5515 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u106 Z2380 106),Z6542,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3323,Z7353,Z3323,Z3323⟩⟩,⟨⟨Z752,(R (R Z4819 u78 78) u112 112),Z752,Z752⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u119 119),(R Z6760 u70 70),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1023,(R (R Z5102 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1973 u70 70),(R Z6106 u74 74),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z6991 u64 64),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4326 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨Z3089,(R Z7187 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z656,Z4632,Z656,Z656⟩,⟨Z1490,(R Z5570 u112 112),Z1490,Z1490⟩,⟨(R u47 Z2414 47),(R Z6626 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3378,Z7435,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4853 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1788,(R Z5789 u112 112),Z1788,Z1788⟩,⟨(R u120 Z2697 120),(R Z6791 u70 70),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3594,(R Z7651 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7677 u64 64),(R u1 Z7 1)⟩,⟨Z833,(R (R Z4869 u78 78) u112 112),Z833,Z833⟩,⟨Z1803,(R Z5797 u112 112),Z1803,Z1803⟩,⟨(R u120 Z2704 120),(R Z6801 u70 70),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1982 47),(R Z6126 u74 74),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2922 57),(R Z7008 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4342 u91 91) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2236 u111 111),(R Z6398 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3096,Z7193,Z3096,Z3096⟩⟩,⟨⟨Z661,(R Z4654 u112 112),Z661,Z661⟩,⟨Z1499,(R (R Z5590 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u47 Z2419 47),Z6646,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3388,(R Z7443 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3730,(R Z7722 u64 64),(R u65 Z24 65)⟩,⟨(R Z911 u90 90),(R Z4921 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1837 4),(R Z5852 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6843 u70 70),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,(R Z4016 u78 78),Z250,Z250⟩,⟨Z1097,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1097,Z1097⟩,⟨(R Z2051 u56 56),Z6206,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2942 121),(R Z7063 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4436 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1310,(R Z5430 u91 91),Z1310,Z1310⟩,⟨(R u106 Z2282 106),(R Z6448 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3158,Z7242,Z3158,Z3158⟩⟩,⟨⟨Z708,(R (R (R Z4738 u32 32) u78 78) u96 96),Z708,Z708⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5619 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6700 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,Z7479,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R Z7765 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4980 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1881 53),(R Z6002 u70 70),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6901,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z327,Z4154,Z327,Z327⟩,⟨Z1129,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6274,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7096 u74 74),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4467 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R (R Z5492 u91 91) u112 112),Z1409,Z1409⟩,⟨Z2350,Z6510,Z2350,Z2350⟩,⟨(R (R Z3258 u111 111) u119 119),Z7301,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4793 u78 78) u90 90),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1595,(R (R Z5638 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2607,(R (R Z6739 u70 70) u74 74),Z2607,Z2607⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z5029 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,Z6066,Z1945,Z1945⟩,⟨(R u120 Z2899 120),Z6941,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1177 u119 119),(R Z5296 u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6332,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z3039 121),(R (R Z7136 u64 64) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z641,(R Z4594 u112 112),Z641,Z641⟩,⟨Z1472,(R Z5525 u112 112),Z1472,Z1472⟩,⟨(R u47 Z2403 47),(R Z6568 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3341,Z7384,Z3341,Z3341⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1734 u42 42),Z5717,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R Z6773 u70 70),Z2668,Z2668⟩,⟨Z3572,(R Z7596 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7688,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R Z4882 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5816,Z1814,Z1814⟩,⟨(R u120 Z2710 120),(R Z6809 u70 70),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1995 47),(R Z6142 u74 74),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2930 121),(R Z7026 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4358 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),(R Z5389 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2240 u111 111),Z6410,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3100,Z7198,Z3100,Z3100⟩⟩,⟨⟨Z665,(R Z4669 u112 112),Z665,Z665⟩,⟨Z1507,(R (R Z5595 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u47 Z2426 47),Z6656,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3415,Z7449,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7733,(R u65 Z29 65)⟩,⟨(R Z916 u90 90),(R Z4938 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u68 Z1853 68),(R Z5954 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z6852 u70 70),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,(R (R Z4070 u32 32) u96 96),Z281,Z281⟩,⟨Z1102,(R Z5216 u91 91),Z1102,Z1102⟩,⟨(R Z2055 u56 56),Z6226,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2946,(R Z7071 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R u47 Z2299 47),Z6466,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3182 u64 64),Z7253,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4750 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1564,(R (R Z5624 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6716 u70 70),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z7490,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R Z7822 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4985 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R Z6022 u70 70),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),Z6908,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z332,Z4170,Z332,Z332⟩,⟨Z1146,Z5250,Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z6292 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z7108 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4494,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1420 u32 32),(R Z5498 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2357,Z6526,Z2357,Z2357⟩,⟨Z3291,Z7310,Z3291,Z3291⟩⟩,⟨⟨Z736,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z736,Z736⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5645 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2613,(R (R Z6743 u70 70) u74 74),Z2613,Z2613⟩,⟨Z3543,Z7568,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,Z6080,Z1955,Z1955⟩,⟨(R u120 Z2903 120),Z6967,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4282 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1181 u119 119),(R (R (R Z5320 u90 90) u91 91) u112 112),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2193,(R Z6346 u64 64),Z2193,Z2193⟩,⟨(R Z3074 u64 64),(R Z7154 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4604,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1476,Z5541,Z1476,Z1476⟩,⟨(R u47 Z2407 47),Z6588,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3355,Z7424,Z3355,Z3355⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u106 Z1749 106),(R Z5725 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2675,(R Z6781 u70 70),Z2675,Z2675⟩,⟨Z3581,Z7633,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7695,(R u1 Z15 1)⟩,⟨Z864,(R (R Z4887 u78 78) u112 112),Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5822 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R (R Z6828 u64 64) u70 70),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3986 u78 78) u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R Z5158 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R Z6162 u74 74),Z2016,Z2016⟩,⟨(R u121 Z2934 121),(R Z7043 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z514,(R (R Z4372 u32 32) u96 96),Z514,Z514⟩,⟨(R u57 Z1254 57),(R Z5396 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2264 u42 42),Z6418,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7205,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨Z1517,(R (R Z5600 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u47 Z2459 47),(R Z6670 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3424,Z7456,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7740 u64 64),(R u65 Z33 65)⟩,⟨Z935,(R (R (R Z4953 u32 32) u91 91) u96 96),Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z5970 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z6870 u70 70),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z303,(R Z4094 u112 112),Z303,Z303⟩,⟨Z1115,Z5224,Z1115,Z1115⟩,⟨(R u120 Z2066 120),Z6238,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2951 57),(R Z7077 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4450 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1363,Z1363⟩,⟨Z2330,Z6486,Z2330,Z2330⟩,⟨Z3200,(R Z7264 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z716,(R (R Z4761 u78 78) u112 112),Z716,Z716⟩,⟨Z1568,(R (R Z5629 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2581,(R Z6722 u70 70),Z2581,Z2581⟩,⟨Z3493,Z7501,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4990 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z6034,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6917,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4196 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1156,Z5260,Z1156,Z1156⟩,⟨(R u106 Z2173 106),Z6306,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3012 57),(R Z7122 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z609,(R Z4526 u112 112),Z609,Z609⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5512 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2364,(R Z6532 u64 64),Z2364,Z2364⟩,⟨(R (R Z3313 u96 96) u112 112),Z7344,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z743,(R (R Z4812 u78 78) u91 91),Z743,Z743⟩,⟨(R u1 Z1663 1),(R (R Z5652 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z6749 u70 70),Z2639,Z2639⟩,⟨Z3548,Z7578,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z5086 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1967,(R Z6098 u64 64),Z1967,Z1967⟩,⟨(R u120 (R Z2907 u119 119) 120),Z6982,(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨Z387,(R Z4306 u90 90),Z387,Z387⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u47 Z2202 47),Z6358,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3085,Z7177,Z3085,Z3085⟩⟩,⟨⟨Z653,(R Z4622 u112 112),Z653,Z653⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨(R u47 Z2411 47),Z6610,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3373,Z7432,Z3373,Z3373⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4850 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,(R Z5736 u112 112),Z1765,Z1765⟩,⟨(R u120 Z2693 120),(R Z6787 u70 70),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3589,(R Z7642 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,(R Z7704 u64 64),(R u65 Z20 65)⟩,⟨Z885,(R Z4893 u78 78),Z885,Z885⟩,⟨(R u4 Z1831 4),(R Z5842 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z6835 u70 70),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z225 u70 70),(R Z3994 u78 78),(R Z225 u70 70),(R Z225 u70 70)⟩,⟨Z1087,(R Z5177 u112 112),Z1087,Z1087⟩,⟨(R (R Z2028 u111 111) u119 119),Z6174,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u121 Z2938 121),(R Z7057 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z526,(R (R Z4424 u32 32) u96 96),Z526,Z526⟩,⟨Z1299,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨(R u106 Z2270 106),Z6430,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z676,Z4722,Z676,Z676⟩,⟨Z1535,(R (R Z5606 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2467,(R Z6686 u64 64),Z2467,Z2467⟩,⟨Z3430,Z7470,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,Z7754,(R u4 (R u1 Z37 1) 4)⟩,⟨Z942,(R (R Z4966 u32 32) u96 96),Z942,Z942⟩,⟨Z1871,(R Z5986 u70 70),Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z6888 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z315,(R Z4130 u91 91),Z315,Z315⟩,⟨(R Z1125 u70 70),(R (R Z5235 u32 32) u96 96),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u121 Z2974 121),(R Z7083 u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4462 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5476 u91 91),Z1394,Z1394⟩,⟨(R Z2345 u111 111),(R Z6492 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3209,(R Z7289 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1572,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1572,Z1572⟩,⟨Z2599,(R (R Z6734 u70 70) u74 74),Z2599,Z2599⟩,⟨Z3503,Z7512,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),Z5011,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,(R Z5278 u112 112),Z1161,Z1161⟩,⟨(R u106 Z2183 106),Z6322,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3027 121),(R Z7131 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z637,Z4544,Z637,Z637⟩,⟨Z1450,(R (R Z5516 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2382,Z6544,Z2382,Z2382⟩,⟨Z3327,Z7356,Z3327,Z3327⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1698 65),Z5686,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u119 119),(R Z6764 u70 70),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3566,Z7584,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z5108 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u70 70),(R Z6110 u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u57 Z2914 57),Z6992,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4328 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1215 120),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨Z3091,Z7188,Z3091,Z3091⟩⟩,⟨⟨Z657,Z4638,Z657,Z657⟩,⟨Z1495,(R Z5571 u112 112),Z1495,Z1495⟩,⟨(R u47 Z2415 47),(R Z6628 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4854 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,Z5790,Z1789,Z1789⟩,⟨(R u120 Z2699 120),(R (R Z6792 u64 64) u70 70),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3595,Z7656,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7681 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R Z4874 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5800 u112 112),Z1805,Z1805⟩,⟨(R u120 Z2705 120),(R (R Z6805 u64 64) u70 70),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,(R Z6130 u74 74),Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7018,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4344 u91 91) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1235,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1235,Z1235⟩,⟨(R Z2237 u111 111),(R Z6400 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3097,Z7194,Z3097,Z3097⟩⟩,⟨⟨Z662,(R Z4656 u112 112),Z662,Z662⟩,⟨Z1500,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨(R u47 Z2420 47),(R Z6650 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3390,Z7444,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R Z7726 u64 64),(R u65 Z25 65)⟩,⟨Z913,Z4926,Z913,Z913⟩,⟨(R u4 Z1838 4),Z5862,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6844 u70 70),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R Z4018 u78 78),Z251,Z251⟩,⟨Z1098,(R Z5211 u91 91),Z1098,Z1098⟩,⟨Z2052,Z6212,Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z7064 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4438 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1311,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1311,Z1311⟩,⟨(R u106 Z2284 106),Z6450,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3179 u64 64),Z7244,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4740 u78 78),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5620 u32 32) u96 96),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3787,(R Z7768 u64 64),Z88⟩,⟨Z966,(R (R Z4982 u32 32) u96 96),Z966,Z966⟩,⟨(R u53 Z1885 53),(R Z6006 u70 70),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6902,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z328,Z4158,Z328,Z328⟩,⟨Z1134,(R (R Z5244 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6276,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2999,(R Z7097 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4468 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),(R (R Z5493 u91 91) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨(R Z3259 u119 119),Z7302,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z732,(R (R Z4794 u78 78) u90 90),Z732,Z732⟩,⟨Z1599,(R (R Z5641 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2608,(R (R Z6740 u70 70) u74 74),Z2608,Z2608⟩,⟨Z3534,(R Z7530 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z5035,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,Z6070,Z1948,Z1948⟩,⟨(R u120 Z2900 120),Z6942,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4266 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1178 u119 119),(R Z5297 u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6334,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z3052,(R Z7141 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z644,(R Z4596 u112 112),Z644,Z644⟩,⟨Z1473,Z5531,Z1473,Z1473⟩,⟨(R u47 Z2404 47),Z6570,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3351,Z7401,Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R (R Z4832 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R Z1736 u42 42),(R Z5718 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2669,(R Z6774 u70 70),Z2669,Z2669⟩,⟨Z3574,Z7599,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7691,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4883 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5817 u112 112),Z1815,Z1815⟩,⟨Z2716,(R Z6818 u70 70),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z180 1),(R Z3911 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R Z5131 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,(R Z6146 u74 74),Z2004,Z2004⟩,⟨(R u121 Z2931 121),(R Z7033 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4362 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u57 Z1245 57),(R (R Z5390 u90 90) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2241 u111 111),Z6412,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3101,Z7200,Z3101,Z3101⟩⟩,⟨⟨Z666,(R Z4672 u112 112),Z666,Z666⟩,⟨Z1508,(R (R Z5596 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u47 Z2455 47),Z6658,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3417,Z7451,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7735,(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z4939 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R Z5958 u70 70) u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R (R Z6855 u64 64) u70 70),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z289,(R (R Z4072 u32 32) u96 96),Z289,Z289⟩,⟨Z1103,(R Z5219 u91 91),Z1103,Z1103⟩,⟨(R Z2056 u56 56),(R Z6232 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2947 57),(R Z7072 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1347,Z1347⟩,⟨(R u47 Z2306 47),Z6470,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3183,(R Z7256 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z713,(R (R Z4752 u78 78) u90 90),Z713,Z713⟩,⟨Z1565,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6718 u70 70),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3486,Z7491,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,Z7833,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z4986 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1911 117),(R (R Z6026 u64 64) u70 70),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),Z6912,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z333,Z4182,Z333,Z333⟩,⟨Z1151,(R Z5251 u112 112),Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),(R (R Z7117 u64 64) u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R Z5502 u91 91),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2358,(R Z6529 u64 64),Z2358,Z2358⟩,⟨(R u120 Z3292 120),Z7333,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z737,(R (R Z4802 u78 78) u91 91),Z737,Z737⟩,⟨(R Z1603 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,(R (R Z6744 u70 70) u74 74),Z2623,Z2623⟩,⟨Z3545,Z7574,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3864,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z5066 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,Z6086,Z1961,Z1961⟩,⟨(R u120 Z2904 120),Z6972,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4286 u90 90) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,(R (R Z5322 u90 90) u91 91),Z1182,Z1182⟩,⟨(R u47 Z2194 47),(R Z6348 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z3075 u64 64),(R Z7159 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z648 u78 78),Z4612,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1478,(R Z5552 u112 112),Z1478,Z1478⟩,⟨(R u47 Z2408 47),(R Z6600 u64 64),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3357,Z7425,Z3357,Z3357⟩⟩,⟨⟨Z780,(R (R (R Z4837 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨(R u106 Z1752 106),Z5730,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2680,(R Z6782 u70 70),Z2680,Z2680⟩,⟨Z3583,Z7634,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R Z7696 u64 64),(R u1 Z16 1)⟩,⟨Z873,(R (R Z4888 u78 78) u112 112),Z873,Z873⟩,⟨(R u4 Z1825 4),Z5826,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z6829 u70 70),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3987 u78 78) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1070,Z5164,Z1070,Z1070⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z6166 u64 64) u74 74),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u121 Z2935 121),(R Z7048 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,Z4380,Z515,Z515⟩,⟨(R u121 Z1279 121),(R (R Z5397 u90 90) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z6422,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7218,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z670,Z4702,Z670,Z670⟩,⟨Z1518,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨(R u47 Z2461 47),(R Z6672 u64 64),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3425,Z7457,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7747 u64 64),(R u65 Z34 65)⟩,⟨Z938,(R Z4955 u91 91),Z938,Z938⟩,⟨(R u68 Z1862 68),(R Z5974 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R (R Z6877 u64 64) u70 70),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z4122,Z304,Z304⟩,⟨Z1117,Z5227,Z1117,Z1117⟩,⟨(R u120 Z2068 120),Z6242,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2953 57),(R Z7078 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4452 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,(R Z5453 u91 91),Z1364,Z1364⟩,⟨Z2339,(R Z6489 u64 64),Z2339,Z2339⟩,⟨Z3205,Z7272,Z3205,Z3205⟩⟩,⟨⟨Z717,(R Z4763 u78 78),Z717,Z717⟩,⟨Z1569,(R (R Z5630 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2582,(R Z6727 u70 70),Z2582,Z2582⟩,⟨Z3495,Z7502,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z5003,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R u53 Z2818 53),Z6921,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4202 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1157,(R Z5261 u112 112),Z1157,Z1157⟩,⟨(R u106 Z2174 106),Z6310,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3013 57),(R Z7124 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z615,(R Z4528 u112 112),Z615,Z615⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2368,Z6534,Z2368,Z2368⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨Z745,(R (R (R Z4813 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨(R u1 Z1674 1),(R Z5673 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2648,(R Z6754 u70 70),Z2648,Z2648⟩,⟨Z3550,Z7579,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R Z6100 u64 64),Z1971,Z1971⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6983,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5341 u32 32) u90 90) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2204,Z6362,Z2204,Z2204⟩,⟨Z3086,Z7178,Z3086,Z3086⟩⟩,⟨⟨Z654,Z4626,Z654,Z654⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨(R u47 Z2412 47),Z6614,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3375,(R Z7433 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4851 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1782,(R Z5737 u112 112),Z1782,Z1782⟩,⟨Z2694,(R Z6788 u70 70),Z2694,Z2694⟩,⟨Z3591,Z7643,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7717 u64 64),(R u65 Z21 65)⟩,⟨Z887,(R Z4903 u78 78),Z887,Z887⟩,⟨(R u4 Z1833 4),(R Z5845 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R (R Z6838 u64 64) u70 70),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z244,(R (R (R Z3998 u32 32) u78 78) u96 96),Z244,Z244⟩,⟨Z1088,(R (R Z5193 u90 90) u91 91),Z1088,Z1088⟩,⟨(R (R Z2029 u111 111) u119 119),Z6178,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u121 Z2939 121),(R Z7058 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z532,(R (R Z4426 u32 32) u96 96),Z532,Z532⟩,⟨Z1300,(R Z5423 u91 91),Z1300,Z1300⟩,⟨(R u106 Z2271 106),Z6434,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z705,Z4732,Z705,Z705⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5607 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2469,(R Z6688 u64 64),Z2469,Z2469⟩,⟨Z3441,Z7474,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R Z7758 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,Z4968,Z947,Z947⟩,⟨(R u53 Z1874 53),(R Z5990 u70 70),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z6891 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z316,(R (R Z4138 u32 32) u96 96),Z316,Z316⟩,⟨(R Z1126 u70 70),(R (R Z5236 u32 32) u96 96),(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u57 Z2095 57),Z6266,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7084 u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4464 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z5481 u91 91) u112 112),Z1396,Z1396⟩,⟨Z2346,Z6494,Z2346,Z2346⟩,⟨Z3211,Z7296,Z3211,Z3211⟩⟩,⟨⟨Z722,(R Z4773 u78 78),Z722,Z722⟩,⟨Z1573,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1573,Z1573⟩,⟨Z2601,(R (R Z6736 u70 70) u74 74),Z2601,Z2601⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z5021,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1933,Z6054,Z1933,Z1933⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4236,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1163,(R Z5285 u112 112),Z1163,Z1163⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6326,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z3028 121),(R Z7132 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z638,Z4546,Z638,Z638⟩,⟨Z1469,(R (R Z5518 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u106 Z2391 106),Z6562,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3331,Z7357,Z3331,Z3331⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1700 65),(R Z5687 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z6768 u70 70),Z2663,Z2663⟩,⟨Z3568,Z7586,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u70 70),(R Z6114 u74 74),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u57 Z2917 57),Z6997,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4334 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1218 120),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨Z3092,Z7190,Z3092,Z3092⟩⟩,⟨⟨Z658,Z4644,Z658,Z658⟩,⟨Z1496,Z5575,Z1496,Z1496⟩,⟨(R u47 Z2416 47),Z6630,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3384,Z7439,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4857 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1790,Z5794,Z1790,Z1790⟩,⟨Z2700,(R Z6794 u70 70),Z2700,Z2700⟩,⟨Z3596,(R Z7659 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7684 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4875 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5801 u112 112),Z1808,Z1808⟩,⟨Z2706,(R Z6807 u70 70),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1986 47),(R Z6134 u74 74),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2928 57),(R Z7021 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z461,(R Z4346 u91 91),Z461,Z461⟩,⟨(R u57 Z1239 57),(R Z5382 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),Z6402,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3098,Z7195,Z3098,Z3098⟩⟩,⟨⟨Z663,(R Z4666 u112 112),Z663,Z663⟩,⟨Z1505,(R (R Z5592 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u47 Z2421 47),(R Z6652 u64 64),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3412,Z7447,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,Z7728,(R u65 Z26 65)⟩,⟨(R Z914 u90 90),Z4931,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1848 68),Z5903,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z6846 u70 70),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z253,(R (R Z4023 u78 78) u112 112),Z253,Z253⟩,⟨Z1100,(R Z5214 u91 91),Z1100,Z1100⟩,⟨(R Z2053 u56 56),Z6214,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2944 121),(R (R Z7067 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4440 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1312,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1312,Z1312⟩,⟨(R Z2293 u112 112),Z6454,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3180 u64 64),(R Z7247 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z710,(R Z4743 u78 78),Z710,Z710⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5622 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7482 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,Z7782,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4983 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),(R Z6010 u70 70),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z6904,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z329,(R Z4162 u112 112),Z329,Z329⟩,⟨Z1135,(R (R Z5245 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6278,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3000 57),(R Z7098 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4488 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,(R Z5494 u91 91),Z1418,Z1418⟩,⟨Z2352,Z6514,Z2352,Z2352⟩,⟨(R (R Z3261 u111 111) u119 119),Z7303,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z733,(R (R Z4796 u78 78) u90 90),Z733,Z733⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5642 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2610,(R (R Z6741 u70 70) u74 74),Z2610,Z2610⟩,⟨Z3538,(R Z7538 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z5041 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R u120 Z2901 120),(R Z6945 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4270 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1179 u119 119),Z5311,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2189,Z6336,Z2189,Z2189⟩,⟨Z3072,(R (R Z7144 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨Z645,Z4600,Z645,Z645⟩,⟨Z1474,Z5534,Z1474,Z1474⟩,⟨(R u47 Z2405 47),Z6578,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3352,(R Z7410 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z762,(R (R (R Z4833 u32 32) u78 78) u96 96),Z762,Z762⟩,⟨(R Z1738 u42 42),Z5723,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2670,(R Z6775 u70 70),Z2670,Z2670⟩,⟨Z3575,Z7601,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,Z7692,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4884 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z5818 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2721 53),(R Z6819 u70 70),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3978 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),Z5135,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,(R Z6150 u74 74),Z2007,Z2007⟩,⟨(R u121 Z2932 121),(R Z7038 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R Z4368 u91 91),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5394 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨Z3102,(R Z7201 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z667,Z4674,Z667,Z667⟩,⟨Z1509,(R (R Z5597 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u47 Z2456 47),Z6660,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3418,(R Z7452 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7736,(R u65 Z31 65)⟩,⟨Z924,(R Z4946 u90 90),Z924,Z924⟩,⟨(R u68 Z1857 68),(R Z5962 u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z6858 u70 70),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,Z4080,Z301,Z301⟩,⟨Z1104,(R Z5220 u91 91),Z1104,Z1104⟩,⟨(R u120 Z2059 120),Z6234,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),(R Z7073 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1349,Z1349⟩,⟨Z2320,Z6474,Z2320,Z2320⟩,⟨Z3196,Z7259,Z3196,Z3196⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4753 u78 78) u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1566,(R (R Z5626 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2560,(R Z6719 u70 70),Z2560,Z2560⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R Z7845 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4988 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R (R Z6028 u64 64) u70 70),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z6913,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z334,Z4186,Z334,Z334⟩,⟨Z1154,Z5257,Z1154,Z1154⟩,⟨(R u121 Z2128 121),Z6298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7118 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z602,Z4520,Z602,Z602⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R Z5507 u91 91),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2362,(R Z6530 u64 64),Z2362,Z2362⟩,⟨(R u120 Z3295 120),(R Z7342 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z739,(R (R Z4808 u78 78) u91 91),Z739,Z739⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2634,(R (R Z6746 u70 70) u74 74),Z2634,Z2634⟩,⟨Z3546,Z7576,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,Z6088,Z1962,Z1962⟩,⟨(R u120 Z2905 120),Z6978,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4290 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2196 47),Z6350,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3083,(R (R Z7169 u64 64) u74 74),Z3083,Z3083⟩⟩,⟨⟨(R Z649 u78 78),Z4616,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1479,Z5558,Z1479,Z1479⟩,⟨(R u47 Z2409 47),Z6602,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4842 u78 78) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u106 Z1755 106),Z5731,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,(R Z6783 u70 70),Z2681,Z2681⟩,⟨Z3585,Z7639,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7699,(R u1 Z17 1)⟩,⟨Z879,(R Z4889 u78 78),Z879,Z879⟩,⟨(R u4 Z1827 4),Z5836,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z6830 u70 70),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3988 u78 78) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1076,(R Z5165 u112 112),Z1076,Z1076⟩,⟨(R Z2026 u119 119),(R (R Z6168 u64 64) u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u121 Z2936 121),(R Z7049 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z517,(R Z4396 u112 112),Z517,Z517⟩,⟨(R u121 Z1280 121),(R (R Z5398 u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z6426,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7221,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1519,(R (R Z5602 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u47 Z2463 47),Z6674,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3427,(R Z7460 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7750,Z35⟩,⟨Z940,(R (R Z4959 u91 91) u112 112),Z940,Z940⟩,⟨(R u68 Z1863 68),(R Z5978 u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R (R Z6880 u64 64) u70 70),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z306,(R Z4126 u90 90),Z306,Z306⟩,⟨(R Z1123 u70 70),(R Z5228 u112 112),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u120 Z2072 120),Z6250,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2955 57),(R Z7080 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4458 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,(R Z5456 u91 91),Z1365,Z1365⟩,⟨(R Z2342 u111 111),(R Z6490 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3206,Z7273,Z3206,Z3206⟩⟩,⟨⟨(R u47 Z718 47),(R Z4765 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1570,(R (R Z5631 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2585,(R (R Z6732 u70 70) u74 74),Z2585,Z2585⟩,⟨Z3498,Z7504,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3833,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z982 4),Z5004,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6923,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4204 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1158,Z5263,Z1158,Z1158⟩,⟨(R u106 Z2176 106),Z6314,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3014 57),(R (R Z7127 u64 64) u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z620,Z4532,Z620,Z620⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u106 Z2379 106),Z6538,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3321,(R Z7352 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z748,(R Z4818 u78 78),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5680 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6755 u70 70),Z2649,Z2649⟩,⟨Z3563,Z7580,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1018,(R (R Z5095 u91 91) u112 112),Z1018,Z1018⟩,⟨(R Z1972 u70 70),(R Z6102 u74 74),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z6988,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1211,Z1211⟩,⟨(R u47 Z2207 47),Z6366,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3088,Z7179,Z3088,Z3088⟩⟩,⟨⟨Z655,Z4628,Z655,Z655⟩,⟨Z1487,(R Z5566 u112 112),Z1487,Z1487⟩,⟨(R u47 Z2413 47),Z6622,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3376,Z7434,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4852 u78 78) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1787,Z5752,Z1787,Z1787⟩,⟨Z2696,(R Z6789 u70 70),Z2696,Z2696⟩,⟨Z3593,Z7648,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7718,(R u65 Z22 65)⟩,⟨Z888,Z4904,Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z5846 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6839 u70 70),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z248,(R (R (R Z4000 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1090,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1090,Z1090⟩,⟨Z2030,Z6194,Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z7059 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4428 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1302,(R (R Z5424 u91 91) u112 112),Z1302,Z1302⟩,⟨Z2276,Z6442,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7238,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z706,(R (R Z4735 u78 78) u90 90),Z706,Z706⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2472,Z6694,Z2472,Z2472⟩,⟨Z3445,Z7475,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3783,Z7759,(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,(R Z4972 u112 112),Z950,Z950⟩,⟨(R u53 Z1877 53),(R Z5994 u70 70),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6892 u74 74),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z317,(R (R Z4140 u32 32) u96 96),Z317,Z317⟩,⟨(R Z1127 u70 70),(R (R Z5238 u32 32) u96 96),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6270,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2977 121),(R Z7085 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4465 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1397,(R Z5487 u91 91),Z1397,Z1397⟩,⟨(R Z2347 u111 111),Z6498,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3233 u64 64),Z7297,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1593,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1593,Z1593⟩,⟨Z2602,(R (R Z6737 u70 70) u74 74),Z2602,Z2602⟩,⟨Z3506,Z7518,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R Z5022 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R u120 Z2896 120),Z6936,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4254 u90 90) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1169,Z5291,Z1169,Z1169⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6328,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z3036 121),(R Z7133 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z639,Z4552,Z639,Z639⟩,⟨Z1470,(R (R Z5519 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2398 u78 78) u112 112),Z6564,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3337,Z7358,Z3337,Z3337⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1706,(R Z5691 u112 112),Z1706,Z1706⟩,⟨(R Z2665 u119 119),(R Z6769 u70 70),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3569,Z7588,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1036 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1976 u70 70),(R Z6118 u74 74),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u57 Z2918 57),(R Z7000 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4338 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1221 120),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2225,Z6382,Z2225,Z2225⟩,⟨Z3094,Z7191,Z3094,Z3094⟩⟩,⟨⟨Z659,(R Z4650 u112 112),Z659,Z659⟩,⟨Z1497,Z5585,Z1497,Z1497⟩,⟨(R u47 Z2417 47),Z6634,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z4858 u78 78),Z811,Z811⟩,⟨Z1796,Z5795,Z1796,Z1796⟩,⟨Z2701,(R Z6795 u70 70),Z2701,Z2701⟩,⟨Z3613,(R Z7666 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30340 ok30340)
